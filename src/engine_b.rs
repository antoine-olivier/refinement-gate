use crate::contract::{EngineKind, Polarity, RefinementResult, TrustLevel, Verdict, Witness};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::process::{Command, Stdio};

/// Declarative, decidable rule DSL compiled from a single TCB AST into BOTH:
/// 1. Direct deterministic evaluation (`eval_ast`) with total default semantics
///    (missing string -> `""`, missing int -> `0`), exact `i64` bounds.
/// 2. SMT-LIB 2.6 queries for Z3 with explicit `[i64::MIN, i64::MAX]` constraints
///    and strict Unicode range checking (`<= 0x2FFFF`) to prevent domain/escape split-brain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum RuleAst {
    True,
    False,
    StrEq { field: String, value: String },
    StrPrefix { field: String, prefix: String },
    IntLe { field: String, value: i64 },
    IntGe { field: String, value: i64 },
    Not { expr: Box<RuleAst> },
    And { exprs: Vec<RuleAst> },
    Or { exprs: Vec<RuleAst> },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PolicyRule {
    pub id: String,
    pub polarity: Polarity,
    pub ast: RuleAst,
    pub bounds_hash: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
pub struct RuleInput {
    pub strings: BTreeMap<String, String>,
    pub ints: BTreeMap<String, i64>,
}

/// Single-source deterministic evaluator matching Z3's constrained domain semantics.
/// Missing string fields default to `""`; missing int fields default to `0`.
pub fn eval_ast(ast: &RuleAst, input: &RuleInput) -> bool {
    match ast {
        RuleAst::True => true,
        RuleAst::False => false,
        RuleAst::StrEq { field, value } => {
            input.strings.get(field).map(String::as_str).unwrap_or("") == value
        }
        RuleAst::StrPrefix { field, prefix } => input
            .strings
            .get(field)
            .map(String::as_str)
            .unwrap_or("")
            .starts_with(prefix.as_str()),
        RuleAst::IntLe { field, value } => input.ints.get(field).copied().unwrap_or(0) <= *value,
        RuleAst::IntGe { field, value } => input.ints.get(field).copied().unwrap_or(0) >= *value,
        RuleAst::Not { expr } => !eval_ast(expr, input),
        RuleAst::And { exprs } => exprs.iter().all(|e| eval_ast(e, input)),
        RuleAst::Or { exprs } => exprs.iter().any(|e| eval_ast(e, input)),
    }
}

fn collect_fields(ast: &RuleAst, str_fields: &mut BTreeSet<String>, int_fields: &mut BTreeSet<String>) {
    match ast {
        RuleAst::True | RuleAst::False => {}
        RuleAst::StrEq { field, .. } | RuleAst::StrPrefix { field, .. } => {
            str_fields.insert(field.clone());
        }
        RuleAst::IntLe { field, .. } | RuleAst::IntGe { field, .. } => {
            int_fields.insert(field.clone());
        }
        RuleAst::Not { expr } => collect_fields(expr, str_fields, int_fields),
        RuleAst::And { exprs } | RuleAst::Or { exprs } => {
            for e in exprs {
                collect_fields(e, str_fields, int_fields);
            }
        }
    }
}

fn smt_sym(prefix: &str, name: &str) -> String {
    format!("{prefix}_{}", hex::encode(name.as_bytes()))
}

/// SMT-LIB 2.6 string escaping that rejects codepoints above `0x2FFFF` (fail-closed)
/// so literal `\u{30000}` can never collide with U+30000 inside Z3.
fn escape_smt_str(s: &str) -> Result<String, String> {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        let cp = ch as u32;
        if cp > 0x2FFFF {
            return Err(format!(
                "Unicode scalar U+{cp:X} exceeds SMT-LIB 2.6 String range (0x2FFFF) — fail-closed"
            ));
        }
        match ch {
            '"' => out.push_str("\"\""),
            '\\' => out.push_str(&format!("\\u{{{:x}}}", cp)),
            c if c.is_ascii_graphic() || c == ' ' => out.push(c),
            _ => out.push_str(&format!("\\u{{{:x}}}", cp)),
        }
    }
    Ok(out)
}

fn fmt_smt_int(value: i64) -> String {
    if value < 0 {
        format!("(- {})", value.unsigned_abs())
    } else {
        value.to_string()
    }
}

fn int_domain_assertions(int_fields: &BTreeSet<String>) -> String {
    let mut out = String::new();
    let min_i = fmt_smt_int(i64::MIN);
    let max_i = fmt_smt_int(i64::MAX);
    for f in int_fields {
        let sym = smt_sym("i", f);
        out.push_str(&format!(
            "(assert (and (>= {sym} {min_i}) (<= {sym} {max_i})))\n"
        ));
    }
    out
}

/// Compile a `RuleAst` into an SMT-LIB 2.6 boolean expression.
pub fn ast_to_smtlib(ast: &RuleAst) -> Result<String, String> {
    Ok(match ast {
        RuleAst::True => "true".to_string(),
        RuleAst::False => "false".to_string(),
        RuleAst::StrEq { field, value } => {
            format!("(= {} \"{}\")", smt_sym("s", field), escape_smt_str(value)?)
        }
        RuleAst::StrPrefix { field, prefix } => format!(
            "(str.prefixof \"{}\" {})",
            escape_smt_str(prefix)?,
            smt_sym("s", field)
        ),
        RuleAst::IntLe { field, value } => {
            format!("(<= {} {})", smt_sym("i", field), fmt_smt_int(*value))
        }
        RuleAst::IntGe { field, value } => {
            format!("(>= {} {})", smt_sym("i", field), fmt_smt_int(*value))
        }
        RuleAst::Not { expr } => format!("(not {})", ast_to_smtlib(expr)?),
        RuleAst::And { exprs } => {
            if exprs.is_empty() {
                "true".to_string()
            } else {
                let mut parts = Vec::with_capacity(exprs.len());
                for e in exprs {
                    parts.push(ast_to_smtlib(e)?);
                }
                format!("(and {})", parts.join(" "))
            }
        }
        RuleAst::Or { exprs } => {
            if exprs.is_empty() {
                "false".to_string()
            } else {
                let mut parts = Vec::with_capacity(exprs.len());
                for e in exprs {
                    parts.push(ast_to_smtlib(e)?);
                }
                format!("(or {})", parts.join(" "))
            }
        }
    })
}

/// Emit the SMT-LIB 2.6 non-weakening query with exact `i64` bounds on every Int variable
/// and WITHOUT unconditional `(get-model)`.
pub fn build_refinement_smt(base: &PolicyRule, head: &PolicyRule) -> Result<String, String> {
    let mut str_fields = BTreeSet::new();
    let mut int_fields = BTreeSet::new();
    collect_fields(&base.ast, &mut str_fields, &mut int_fields);
    collect_fields(&head.ast, &mut str_fields, &mut int_fields);

    let mut out = String::from("(set-logic QF_SLIA)\n");
    for f in &str_fields {
        out.push_str(&format!("(declare-const {} String)\n", smt_sym("s", f)));
    }
    for f in &int_fields {
        out.push_str(&format!("(declare-const {} Int)\n", smt_sym("i", f)));
    }
    out.push_str(&int_domain_assertions(&int_fields));
    let b = ast_to_smtlib(&base.ast)?;
    let h = ast_to_smtlib(&head.ast)?;
    let assertion = match base.polarity {
        Polarity::Allow => format!("(and {h} (not {b}))"),
        Polarity::Deny => format!("(and {b} (not {h}))"),
    };
    out.push_str(&format!("(assert {assertion})\n(check-sat)\n"));
    Ok(out)
}

/// Emit the SMT-LIB 2.6 query requesting a model ONLY after `check-sat` returned `sat`.
pub fn build_refinement_model_smt(base: &PolicyRule, head: &PolicyRule) -> Result<String, String> {
    Ok(format!("{}(get-model)\n", build_refinement_smt(base, head)?))
}

/// Emit the SMT-LIB 2.6 non-vacuity query for `Allow` rules with exact `i64` bounds.
pub fn build_non_vacuity_smt(head: &PolicyRule) -> Result<String, String> {
    let mut str_fields = BTreeSet::new();
    let mut int_fields = BTreeSet::new();
    collect_fields(&head.ast, &mut str_fields, &mut int_fields);

    let mut out = String::from("(set-logic QF_SLIA)\n");
    for f in &str_fields {
        out.push_str(&format!("(declare-const {} String)\n", smt_sym("s", f)));
    }
    for f in &int_fields {
        out.push_str(&format!("(declare-const {} Int)\n", smt_sym("i", f)));
    }
    out.push_str(&int_domain_assertions(&int_fields));
    out.push_str(&format!("(assert {})\n(check-sat)\n", ast_to_smtlib(&head.ast)?));
    Ok(out)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtStatus {
    Unsat,
    Sat(String),
    Unknown(String),
}

pub fn parse_z3_output(stdout: &str) -> SmtStatus {
    let mut lines = stdout.lines();
    match lines.next().map(str::trim) {
        Some("unsat") => SmtStatus::Unsat,
        Some("sat") => {
            let model = lines.collect::<Vec<_>>().join("\n");
            SmtStatus::Sat(model)
        }
        Some(other) => SmtStatus::Unknown(other.to_string()),
        None => SmtStatus::Unknown("empty solver output".to_string()),
    }
}

pub fn run_z3(smt: &str, z3_bin: &str) -> SmtStatus {
    let mut child = match Command::new(z3_bin)
        .arg("-in")
        .arg("-smt2")
        .arg("-T:10")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => return SmtStatus::Unknown(format!("z3 unavailable: {e}")),
    };
    if let Some(mut stdin) = child.stdin.take() {
        if let Err(e) = stdin.write_all(smt.as_bytes()) {
            return SmtStatus::Unknown(format!("failed writing SMT query: {e}"));
        }
    }
    match child.wait_with_output() {
        Ok(out) if out.status.success() => {
            parse_z3_output(&String::from_utf8_lossy(&out.stdout))
        }
        Ok(out) => SmtStatus::Unknown(format!(
            "z3 exited {}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        )),
        Err(e) => SmtStatus::Unknown(format!("z3 wait failed: {e}")),
    }
}

pub fn compare_rules_with_solver<F>(
    base: &PolicyRule,
    head: &PolicyRule,
    trust_level: TrustLevel,
    solver: F,
) -> RefinementResult
where
    F: Fn(&str) -> SmtStatus,
{
    let mut engine_versions = BTreeMap::new();
    engine_versions.insert("refinement-gate".to_string(), env!("CARGO_PKG_VERSION").to_string());
    engine_versions.insert("engine-b".to_string(), "dsl-smtlib2.6-v3-i64".to_string());

    if base.id != head.id {
        return RefinementResult {
            engine: EngineKind::Z3,
            verdict: Verdict::Inconclusive,
            trust_level,
            reason: format!("rule id mismatch (`{}` vs `{}`) — fail-closed", base.id, head.id),
            witness: None,
            engine_versions,
            bounds_hash: base.bounds_hash.clone(),
        };
    }

    if base.bounds_hash != head.bounds_hash {
        return RefinementResult {
            engine: EngineKind::Z3,
            verdict: Verdict::Inconclusive,
            trust_level,
            reason: "bounds_hash mismatch between base and head rule (fail-closed)".to_string(),
            witness: None,
            engine_versions,
            bounds_hash: base.bounds_hash.clone(),
        };
    }

    if base.polarity != head.polarity {
        return RefinementResult {
            engine: EngineKind::Z3,
            verdict: Verdict::Block,
            trust_level,
            reason: format!(
                "polarity change forbidden on rule `{}` ({:?} -> {:?})",
                base.id, base.polarity, head.polarity
            ),
            witness: Some(Witness {
                kind: "polarity_flip".to_string(),
                summary: format!("{:?} -> {:?}", base.polarity, head.polarity),
                payload: json!({
                    "rule_id": base.id,
                    "base_polarity": base.polarity,
                    "head_polarity": head.polarity,
                }),
                replayed: false,
            }),
            engine_versions,
            bounds_hash: base.bounds_hash.clone(),
        };
    }

    let ref_smt = match build_refinement_smt(base, head) {
        Ok(s) => s,
        Err(why) => {
            return RefinementResult {
                engine: EngineKind::Z3,
                verdict: Verdict::Inconclusive,
                trust_level,
                reason: why,
                witness: None,
                engine_versions,
                bounds_hash: base.bounds_hash.clone(),
            };
        }
    };
    match solver(&ref_smt) {
        SmtStatus::Sat(model) => {
            return RefinementResult {
                engine: EngineKind::Z3,
                verdict: Verdict::Block,
                trust_level,
                reason: format!("rule `{}` weakened under {:?} polarity", base.id, base.polarity),
                witness: Some(Witness {
                    kind: "smt_counterexample".to_string(),
                    summary: format!("counterexample weakening rule `{}`", base.id),
                    payload: json!({ "rule_id": base.id, "model": model, "smt": ref_smt }),
                    replayed: false,
                }),
                engine_versions,
                bounds_hash: base.bounds_hash.clone(),
            };
        }
        SmtStatus::Unknown(why) => {
            return RefinementResult {
                engine: EngineKind::Z3,
                verdict: Verdict::Inconclusive,
                trust_level,
                reason: format!("Z3 refinement check inconclusive: {why}"),
                witness: None,
                engine_versions,
                bounds_hash: base.bounds_hash.clone(),
            };
        }
        SmtStatus::Unsat => {}
    }

    if base.polarity == Polarity::Allow {
        let nv_smt = match build_non_vacuity_smt(head) {
            Ok(s) => s,
            Err(why) => {
                return RefinementResult {
                    engine: EngineKind::Z3,
                    verdict: Verdict::Inconclusive,
                    trust_level,
                    reason: why,
                    witness: None,
                    engine_versions,
                    bounds_hash: base.bounds_hash.clone(),
                };
            }
        };
        match solver(&nv_smt) {
            SmtStatus::Unsat => {
                return RefinementResult {
                    engine: EngineKind::Z3,
                    verdict: Verdict::Block,
                    trust_level,
                    reason: format!("allow rule `{}` became vacuous (UNSAT)", base.id),
                    witness: Some(Witness {
                        kind: "vacuous_allow_rule".to_string(),
                        summary: format!("rule `{}` accepts no inputs", base.id),
                        payload: json!({ "rule_id": base.id, "smt": nv_smt }),
                        replayed: false,
                    }),
                    engine_versions,
                    bounds_hash: base.bounds_hash.clone(),
                };
            }
            SmtStatus::Unknown(why) => {
                return RefinementResult {
                    engine: EngineKind::Z3,
                    verdict: Verdict::Inconclusive,
                    trust_level,
                    reason: format!("Z3 non-vacuity check inconclusive: {why}"),
                    witness: None,
                    engine_versions,
                    bounds_hash: base.bounds_hash.clone(),
                };
            }
            SmtStatus::Sat(_) => {}
        }
    }

    RefinementResult {
        engine: EngineKind::Z3,
        verdict: Verdict::Allow,
        trust_level,
        reason: format!("rule `{}` semantically preserved/tightened", base.id),
        witness: None,
        engine_versions,
        bounds_hash: base.bounds_hash.clone(),
    }
}
