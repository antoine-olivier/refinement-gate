use crate::contract::{EngineKind, RefinementResult, TrustLevel, Verdict, Witness};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// Strict Lean 4 kernel axiom whitelist (§4bis invariant 7).
pub const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Explicitly banned kernel/compiler bypass axioms.
pub const BANNED_AXIOMS: &[&str] = &[
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoremAnchor {
    pub name: String,
    pub canonical_type_sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanAuditReport {
    pub used_axioms: BTreeSet<String>,
    pub source_text: String,
    pub theorem_hashes: BTreeMap<String, String>,
    pub independent_checker_passed: bool,
    pub non_vacuity_witness_passed: bool,
    pub bounds_hash: String,
}

/// Strip Lean `-- ...` line comments and nested `/- ... -/` block comments while respecting
/// string literals (`"..."`), Char literals (`'...'`), and raw strings (`r#"..."#`).
/// Replaces removed comments with a space so adjacent tokens can NEVER merge (`un/*c*/safe`).
/// Returns `Err` on unclosed block comments or unclosed string literals (fail-closed).
pub fn strip_lean_comments(src: &str) -> Result<String, &'static str> {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut block_depth = 0usize;
    let mut in_string = false;
    while i < bytes.len() {
        if in_string {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                out.push('\\');
                let ch = src[i + 1..].chars().next().unwrap();
                out.push(ch);
                i += 1 + ch.len_utf8();
                continue;
            }
            if bytes[i] == b'"' {
                in_string = false;
            }
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
            continue;
        }
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                if block_depth == 0 {
                    out.push(' ');
                }
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        // Lean guillemet-quoted identifier `«...»` (e.g. `«/-»`, `«-/»`) must never start/end comments.
        if src[i..].starts_with('«') {
            let start_off = i + '«'.len_utf8();
            let Some(end_rel) = src[start_off..].find('»') else {
                return Err("unclosed Lean quoted identifier «...»");
            };
            let end_pos = start_off + end_rel + '»'.len_utf8();
            out.push_str(&src[i..end_pos]);
            i = end_pos;
            continue;
        }
        // Raw string literal r#"..."# (handles escaped quotes when hashes == 0; fail-closed if unclosed).
        if bytes[i] == b'r' && i + 1 < bytes.len() && (bytes[i + 1] == b'"' || bytes[i + 1] == b'#')
        {
            let mut j = i + 1;
            let mut hashes = 0usize;
            while j < bytes.len() && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'"' {
                if hashes == 0 {
                    // Fail closed on ambiguous `r"\"` where Lean raw strings and escaped strings disagree.
                    let rest = &src[j + 1..];
                    let Some(end_off) = rest.find('"') else {
                        return Err("unclosed Lean raw string literal");
                    };
                    if end_off > 0 && rest.as_bytes()[end_off - 1] == b'\\' {
                        return Err("ambiguous backslash-before-quote in raw string r\"...\"");
                    }
                    out.push_str(&src[i..j + 1 + end_off + 1]);
                    i = j + 1 + end_off + 1;
                    continue;
                }
                let close = format!("\"{}", "#".repeat(hashes));
                let rest = &src[j + 1..];
                let Some(end_off) = rest.find(&close) else {
                    return Err("unclosed Lean raw string literal");
                };
                out.push_str(&src[i..j + 1 + end_off + close.len()]);
                i = j + 1 + end_off + close.len();
                continue;
            }
        }
        // Char literal (ASCII, escaped, or multi-byte UTF-8 such as '«', '"', '\'', '\\')
        // so quote/guillemet chars cannot desync string or identifier tracking.
        if bytes[i] == b'\'' {
            let rest = &src[i + 1..];
            let mut chars = rest.char_indices();
            if let Some((_, ch)) = chars.next() {
                if ch == '\\' {
                    if let Some((esc_end, _)) = chars.next() {
                        let next_off = i + 1 + esc_end;
                        if next_off < src.len() && src.as_bytes()[next_off] == b'\'' {
                            out.push_str(&src[i..next_off + 1]);
                            i = next_off + 1;
                            continue;
                        }
                    }
                } else if let Some((after_ch, next_ch)) = chars.next() {
                    if next_ch == '\'' {
                        let end = i + 1 + after_ch + 1;
                        out.push_str(&src[i..end]);
                        i = end;
                        continue;
                    }
                }
            }
        }
        if bytes[i] == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
        } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            out.push(' ');
        } else {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    if block_depth > 0 {
        return Err("unclosed Lean block comment");
    }
    if in_string {
        return Err("unclosed Lean string literal");
    }
    Ok(out)
}

/// Find the earliest attribute opener (`@` or `attribute` followed by optional whitespace and `[`).
fn find_next_attr_body_start(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            let mut j = i + 1;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'[' {
                return Some(j + 1);
            }
        }
        if s[i..].starts_with("attribute") {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let after = i + "attribute".len();
            if prev_ok {
                let mut j = after;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'[' {
                    return Some(j + 1);
                }
            }
        }
        let ch = s[i..].chars().next().unwrap();
        i += ch.len_utf8();
    }
    None
}

/// Find matching closing `]` while tracking nested `[...]`, string literals `"..."`,
/// UTF-8 Char literals `']'`, and guillemet identifiers `«...»` so
/// `@[myAttr [x], implemented_by evil]`, `@[doc ']', ...]`, and `@[inherit_doc «]», implemented_by g]`
/// cannot truncate.
fn find_attr_body_end(s: &str) -> usize {
    let bytes = s.as_bytes();
    let mut i = 0;
    let mut depth = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        // Guillemet-quoted identifier `«...»` may contain `]` or quotes.
        if s[i..].starts_with('«') {
            if let Some(end_off) = s[i + '«'.len_utf8()..].find('»') {
                i = i + '«'.len_utf8() + end_off + '»'.len_utf8();
                continue;
            }
            return bytes.len();
        }
        // UTF-8 Char literal (e.g. ']', '\'', '«').
        if bytes[i] == b'\'' {
            let mut chars = s[i + 1..].char_indices();
            if let Some((_, ch)) = chars.next() {
                if ch == '\\' {
                    if let Some((esc_end, _)) = chars.next() {
                        let next_off = i + 1 + esc_end;
                        if next_off < s.len() && s.as_bytes()[next_off] == b'\'' {
                            i = next_off + 1;
                            continue;
                        }
                    }
                } else if let Some((after_ch, next_ch)) = chars.next() {
                    if next_ch == '\'' {
                        i = i + 1 + after_ch + 1;
                        continue;
                    }
                }
            }
        }
        if bytes[i] == b'"' {
            in_str = true;
            i += 1;
        } else if bytes[i] == b'[' {
            depth += 1;
            i += 1;
        } else if bytes[i] == b']' {
            if depth == 0 {
                return i;
            }
            depth -= 1;
            i += 1;
        } else {
            i += s[i..].chars().next().map_or(1, char::len_utf8);
        }
    }
    bytes.len()
}

/// Detect forbidden Lean 4 escape hatches (comments stripped, Char/raw-string safe).
pub fn find_forbidden_lean_markers(raw_source: &str) -> Vec<String> {
    let src = match strip_lean_comments(raw_source) {
        Ok(s) => s,
        Err(_) => return vec!["unclosed_comment_or_string".to_string()],
    };
    let mut hits = Vec::new();

    // Check every attribute block in source order (handles `attribute [...]` before `@[...]`,
    // whitespace between `@`/`attribute` and `[`, and `]` inside string literals).
    let attr_escapes = ["implemented_by", "extern", "csimp", "init"];
    let mut search = src.as_str();
    while let Some(start) = find_next_attr_body_start(search) {
        let rest = &search[start..];
        let end = find_attr_body_end(rest);
        let body = &rest[..end];
        let tokens: BTreeSet<&str> = body
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .filter(|t| !t.is_empty())
            .collect();
        for esc in attr_escapes {
            if tokens.contains(esc) {
                hits.push(format!("attr:{esc}"));
            }
        }
        if end < rest.len() {
            search = &rest[end + 1..];
        } else {
            break;
        }
    }

    let keywords = [
        "unsafe",
        "partial",
        "native_decide",
        "sorry",
        "admit",
        "axiom",
        "skipKernelTC",
    ];
    let tokens: BTreeSet<&str> = src
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|t| !t.is_empty())
        .collect();
    for kw in keywords {
        if tokens.contains(kw) {
            hits.push(kw.to_string());
        }
    }

    hits.sort();
    hits.dedup();
    hits
}

pub fn find_poisoned_oleans(snapshot_root: &Path) -> std::io::Result<Vec<String>> {
    let mut hits = Vec::new();
    let mut stack = vec![snapshot_root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir)? {
            let entry = entry?;
            let path = entry.path();
            let meta = std::fs::symlink_metadata(&path)?;
            if meta.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|ext| ext == "olean") {
                hits.push(path.display().to_string());
            }
        }
    }
    hits.sort();
    Ok(hits)
}

/// Audit a Lean 4 candidate against strict `AxiomZero` invariants (§4bis invariant 7).
/// Note: in v0.2.0, this validates a `LeanAuditReport` JSON schema; full adversarial assurance
/// requires the report to be emitted by an isolated Lean/nanoda/lean4checker runner.
pub fn audit_lean_report(
    anchors: &[TheoremAnchor],
    expected_bounds_hash: &str,
    report: &LeanAuditReport,
    trust_level: TrustLevel,
) -> RefinementResult {
    let mut engine_versions = BTreeMap::new();
    engine_versions.insert("refinement-gate".to_string(), env!("CARGO_PKG_VERSION").to_string());
    engine_versions.insert("engine-c".to_string(), "axiom-zero-v3-schema".to_string());

    if anchors.is_empty() {
        return RefinementResult {
            engine: EngineKind::LeanAxiomZero,
            verdict: Verdict::Inconclusive,
            trust_level,
            reason: "empty SpecAnchor list refused (fail-closed)".to_string(),
            witness: None,
            engine_versions,
            bounds_hash: expected_bounds_hash.to_string(),
        };
    }

    if report.bounds_hash != expected_bounds_hash {
        return RefinementResult {
            engine: EngineKind::LeanAxiomZero,
            verdict: Verdict::Inconclusive,
            trust_level,
            reason: "bounds_hash mismatch in Lean audit report (fail-closed)".to_string(),
            witness: None,
            engine_versions,
            bounds_hash: expected_bounds_hash.to_string(),
        };
    }

    let allowed: BTreeSet<&str> = ALLOWED_AXIOMS.iter().copied().collect();
    let disallowed: Vec<String> = report
        .used_axioms
        .iter()
        .filter(|ax| !allowed.contains(ax.as_str()))
        .cloned()
        .collect();
    if !disallowed.is_empty() {
        return RefinementResult {
            engine: EngineKind::LeanAxiomZero,
            verdict: Verdict::Block,
            trust_level,
            reason: format!(
                "disallowed Lean axiom(s) in transitive closure: {}",
                disallowed.join(", ")
            ),
            witness: Some(Witness {
                kind: "disallowed_axiom".to_string(),
                summary: disallowed.join(", "),
                payload: json!({ "disallowed_axioms": disallowed }),
                replayed: false,
            }),
            engine_versions,
            bounds_hash: expected_bounds_hash.to_string(),
        };
    }

    let hits = find_forbidden_lean_markers(&report.source_text);
    if !hits.is_empty() {
        return RefinementResult {
            engine: EngineKind::LeanAxiomZero,
            verdict: Verdict::Block,
            trust_level,
            reason: format!("forbidden Lean escape marker(s): {}", hits.join(", ")),
            witness: Some(Witness {
                kind: "forbidden_lean_marker".to_string(),
                summary: hits.join(", "),
                payload: json!({ "markers": hits }),
                replayed: false,
            }),
            engine_versions,
            bounds_hash: expected_bounds_hash.to_string(),
        };
    }

    for anchor in anchors {
        match report.theorem_hashes.get(&anchor.name) {
            None => {
                return RefinementResult {
                    engine: EngineKind::LeanAxiomZero,
                    verdict: Verdict::Block,
                    trust_level,
                    reason: format!("anchored theorem `{}` missing in candidate", anchor.name),
                    witness: Some(Witness {
                        kind: "missing_anchor_theorem".to_string(),
                        summary: anchor.name.clone(),
                        payload: json!({ "theorem": anchor.name }),
                        replayed: false,
                    }),
                    engine_versions,
                    bounds_hash: expected_bounds_hash.to_string(),
                };
            }
            Some(actual_hash) if actual_hash != &anchor.canonical_type_sha256 => {
                return RefinementResult {
                    engine: EngineKind::LeanAxiomZero,
                    verdict: Verdict::Block,
                    trust_level,
                    reason: format!("anchored theorem `{}` statement hash changed", anchor.name),
                    witness: Some(Witness {
                        kind: "anchor_statement_drift".to_string(),
                        summary: format!(
                            "{}: expected {}, got {}",
                            anchor.name, anchor.canonical_type_sha256, actual_hash
                        ),
                        payload: json!({
                            "theorem": anchor.name,
                            "expected_hash": anchor.canonical_type_sha256,
                            "actual_hash": actual_hash,
                        }),
                        replayed: false,
                    }),
                    engine_versions,
                    bounds_hash: expected_bounds_hash.to_string(),
                };
            }
            Some(_) => {}
        }
    }

    if !report.non_vacuity_witness_passed {
        return RefinementResult {
            engine: EngineKind::LeanAxiomZero,
            verdict: Verdict::Block,
            trust_level,
            reason: "non-vacuity witness failed (possible vacuous precondition)".to_string(),
            witness: Some(Witness {
                kind: "vacuous_spec".to_string(),
                summary: "precondition satisfiability witness failed".to_string(),
                payload: json!({ "non_vacuity_witness_passed": false }),
                replayed: false,
            }),
            engine_versions,
            bounds_hash: expected_bounds_hash.to_string(),
        };
    }

    if !report.independent_checker_passed {
        return RefinementResult {
            engine: EngineKind::LeanAxiomZero,
            verdict: Verdict::Inconclusive,
            trust_level,
            reason: "independent Lean kernel checker (nanoda/lean4checker) did not verify candidate (fail-closed)".to_string(),
            witness: None,
            engine_versions,
            bounds_hash: expected_bounds_hash.to_string(),
        };
    }

    RefinementResult {
        engine: EngineKind::LeanAxiomZero,
        verdict: Verdict::Allow,
        trust_level,
        reason: "AxiomZero checks passed (axioms, markers, SpecAnchor, non-vacuity, independent kernel flag)".to_string(),
        witness: None,
        engine_versions,
        bounds_hash: expected_bounds_hash.to_string(),
    }
}
