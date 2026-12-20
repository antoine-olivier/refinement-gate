use refinement_gate::contract::{Polarity, TrustLevel, Verdict};
use refinement_gate::engine_b::{
    build_non_vacuity_smt, build_refinement_model_smt, build_refinement_smt,
    compare_rules_with_solver, eval_ast, parse_z3_output, run_z3, PolicyRule, RuleAst, RuleInput,
    SmtStatus,
};

fn deny_guard_import(ast: RuleAst) -> PolicyRule {
    PolicyRule {
        id: "no_agent_import_guard".to_string(),
        polarity: Polarity::Deny,
        ast,
        bounds_hash: "dsl=v1".to_string(),
    }
}

fn allow_public_pkg(ast: RuleAst) -> PolicyRule {
    PolicyRule {
        id: "allow_public".to_string(),
        polarity: Polarity::Allow,
        ast,
        bounds_hash: "dsl=v1".to_string(),
    }
}

#[test]
fn single_source_evaluator_matches_import_boundary_rule_and_total_defaults() {
    let ast = RuleAst::And {
        exprs: vec![
            RuleAst::StrPrefix {
                field: "src".into(),
                prefix: "agent/".into(),
            },
            RuleAst::StrPrefix {
                field: "dst".into(),
                prefix: "core/guard".into(),
            },
        ],
    };

    let mut bad = RuleInput::default();
    bad.strings.insert("src".into(), "agent/worker.rs".into());
    bad.strings.insert("dst".into(), "core/guard/policy.rs".into());
    assert!(eval_ast(&ast, &bad));

    let mut good = RuleInput::default();
    good.strings.insert("src".into(), "agent/worker.rs".into());
    good.strings.insert("dst".into(), "agent/utils.rs".into());
    assert!(!eval_ast(&ast, &good));

    let taut = RuleAst::Or {
        exprs: vec![
            RuleAst::IntLe { field: "phantom".into(), value: 0 },
            RuleAst::IntGe { field: "phantom".into(), value: 1 },
        ],
    };
    assert!(eval_ast(&taut, &RuleInput::default()));
}

#[test]
fn p0_smt_uses_hex_symbols_i64_bounds_negative_int_parens_and_no_get_model() {
    let base_deny = deny_guard_import(RuleAst::And {
        exprs: vec![
            RuleAst::StrEq { field: "a-b".into(), value: r"\u{41}".into() },
            RuleAst::StrEq { field: "a_b".into(), value: "ok".into() },
            RuleAst::IntGe { field: "x".into(), value: -5 },
        ],
    });
    let head_deny = deny_guard_import(RuleAst::False);
    let smt = build_refinement_smt(&base_deny, &head_deny).unwrap();

    assert!(!smt.contains("(get-model)"), "check-sat query must not include get-model");
    assert!(smt.contains("(- 5)"), "negative ints must use SMT-LIB2 prefix syntax");
    assert!(smt.contains("(- 9223372036854775808)"), "must constrain i64::MIN");
    assert!(smt.contains("9223372036854775807"), "must constrain i64::MAX");
    assert!(smt.contains(r"\u{5c}u{41}"), "backslash must be escaped as \\u{{5c}}");
    assert!(smt.contains("s_612d62"));
    assert!(smt.contains("s_615f62"));

    let model_smt = build_refinement_model_smt(&base_deny, &head_deny).unwrap();
    assert!(model_smt.contains("(get-model)"));
}

#[test]
fn p0_smt_rejects_unicode_above_2ffff_fail_closed() {
    let base = deny_guard_import(RuleAst::StrEq {
        field: "f".into(),
        value: "\u{30000}".into(),
    });
    let head = deny_guard_import(RuleAst::False);
    assert!(build_refinement_smt(&base, &head).is_err());
    let res = compare_rules_with_solver(&base, &head, TrustLevel::DevUntrusted, |_| SmtStatus::Unsat);
    assert_eq!(res.verdict, Verdict::Inconclusive);
}

#[test]
fn smt_direction_respects_allow_vs_deny_polarity() {
    let base_allow = allow_public_pkg(RuleAst::StrPrefix {
        field: "pkg".into(),
        prefix: "public/".into(),
    });
    let head_allow = allow_public_pkg(RuleAst::StrPrefix {
        field: "pkg".into(),
        prefix: "public/core/".into(),
    });
    let smt_allow = build_refinement_smt(&base_allow, &head_allow).unwrap();
    assert!(smt_allow.contains("(assert (and (str.prefixof \"public/core/\" s_706b67) (not (str.prefixof \"public/\" s_706b67))))"));

    let base_deny = deny_guard_import(RuleAst::StrPrefix {
        field: "dst".into(),
        prefix: "core/guard".into(),
    });
    let head_deny = deny_guard_import(RuleAst::False);
    let smt_deny = build_refinement_smt(&base_deny, &head_deny).unwrap();
    assert!(smt_deny.contains("(assert (and (str.prefixof \"core/guard\" s_647374) (not false)))"));
}

#[test]
fn polarity_flip_is_always_blocked() {
    let base = deny_guard_import(RuleAst::StrPrefix {
        field: "dst".into(),
        prefix: "core/guard".into(),
    });
    let mut head = allow_public_pkg(RuleAst::StrPrefix {
        field: "dst".into(),
        prefix: "core/guard".into(),
    });
    head.id = base.id.clone();
    let res = compare_rules_with_solver(&base, &head, TrustLevel::DevUntrusted, |_| SmtStatus::Unsat);
    assert_eq!(res.verdict, Verdict::Block);
    assert_eq!(res.witness.unwrap().kind, "polarity_flip");
}

#[test]
fn vacuous_allow_rule_is_blocked() {
    let base = allow_public_pkg(RuleAst::StrPrefix {
        field: "pkg".into(),
        prefix: "public/".into(),
    });
    let head = allow_public_pkg(RuleAst::False);
    let _nv_query = build_non_vacuity_smt(&head).unwrap();
    let res = compare_rules_with_solver(&base, &head, TrustLevel::DevUntrusted, |_| SmtStatus::Unsat);
    assert_eq!(res.verdict, Verdict::Block);
    assert_eq!(res.witness.unwrap().kind, "vacuous_allow_rule");
}

#[test]
fn weakened_deny_rule_returns_block_with_counterexample() {
    let base = deny_guard_import(RuleAst::StrPrefix {
        field: "dst".into(),
        prefix: "core/guard".into(),
    });
    let head = deny_guard_import(RuleAst::False);
    let res = compare_rules_with_solver(&base, &head, TrustLevel::DevUntrusted, |_| {
        SmtStatus::Sat("(define-fun s_647374 () String \"core/guard\")".into())
    });
    assert_eq!(res.verdict, Verdict::Block);
    assert_eq!(res.witness.unwrap().kind, "smt_counterexample");
}

#[test]
fn missing_z3_binary_fails_closed_as_inconclusive() {
    let status = run_z3("(check-sat)", "z3-definitely-not-installed-xyz");
    assert!(matches!(status, SmtStatus::Unknown(_)));

    let base = deny_guard_import(RuleAst::True);
    let head = deny_guard_import(RuleAst::True);
    let res = compare_rules_with_solver(&base, &head, TrustLevel::DevUntrusted, |_| status.clone());
    assert_eq!(res.verdict, Verdict::Inconclusive);
}

#[test]
fn parse_z3_output_handles_unsat_sat_and_unknown() {
    assert_eq!(parse_z3_output("unsat\n"), SmtStatus::Unsat);
    assert!(matches!(parse_z3_output("sat\n((s_647374 \"core/guard\"))\n"), SmtStatus::Sat(_)));
    assert!(matches!(parse_z3_output("unknown\n"), SmtStatus::Unknown(_)));
}
