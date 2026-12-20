use refinement_gate::contract::{TrustLevel, Verdict};
use refinement_gate::engine_c::{
    audit_lean_report, find_poisoned_oleans, LeanAuditReport, TheoremAnchor,
};
use std::collections::{BTreeMap, BTreeSet};

fn base_anchors() -> Vec<TheoremAnchor> {
    vec![TheoremAnchor {
        name: "Noodle.ApprovePreservesOtherReviews".to_string(),
        canonical_type_sha256: "abc123def456".to_string(),
    }]
}

fn clean_report() -> LeanAuditReport {
    let mut used_axioms = BTreeSet::new();
    used_axioms.insert("propext".to_string());
    used_axioms.insert("Quot.sound".to_string());
    let mut theorem_hashes = BTreeMap::new();
    theorem_hashes.insert("Noodle.ApprovePreservesOtherReviews".to_string(), "abc123def456".to_string());
    LeanAuditReport {
        used_axioms,
        source_text: "theorem ApprovePreservesOtherReviews : True := by trivial".to_string(),
        theorem_hashes,
        independent_checker_passed: true,
        non_vacuity_witness_passed: true,
        bounds_hash: "lean=v4.34.1".to_string(),
    }
}

#[test]
fn clean_verified_lean_proof_is_allowed() {
    let res = audit_lean_report(&base_anchors(), "lean=v4.34.1", &clean_report(), TrustLevel::IsolatedTcb);
    assert_eq!(res.verdict, Verdict::Allow);
}

#[test]
fn banned_axioms_are_blocked() {
    for bad in [
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
        "CustomCheatAxiom",
    ] {
        let mut rep = clean_report();
        rep.used_axioms.insert(bad.to_string());
        let res = audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb);
        assert_eq!(res.verdict, Verdict::Block, "expected BLOCK for axiom {bad}");
        assert_eq!(res.witness.unwrap().kind, "disallowed_axiom");
    }
}

#[test]
fn implemented_by_extern_csimp_unsafe_partial_are_blocked() {
    for snippet in [
        "@[implemented_by evilFn] def check := true",
        "@[extern \"evil\"] opaque check : Bool",
        "@[csimp] theorem bad : f = g := rfl",
        "unsafe def bypass : Unit := ()",
        "partial def loop : Nat := loop",
    ] {
        let mut rep = clean_report();
        rep.source_text = snippet.to_string();
        let res = audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb);
        assert_eq!(res.verdict, Verdict::Block, "expected BLOCK for snippet {snippet}");
        assert_eq!(res.witness.unwrap().kind, "forbidden_lean_marker");
    }
}

#[test]
fn spec_anchor_drift_and_vacuity_are_blocked() {
    let mut drift = clean_report();
    drift.theorem_hashes.insert("Noodle.ApprovePreservesOtherReviews".to_string(), "weakened_hash".to_string());
    let res = audit_lean_report(&base_anchors(), "lean=v4.34.1", &drift, TrustLevel::IsolatedTcb);
    assert_eq!(res.verdict, Verdict::Block);
    assert_eq!(res.witness.unwrap().kind, "anchor_statement_drift");

    let mut vacuous = clean_report();
    vacuous.non_vacuity_witness_passed = false;
    let res = audit_lean_report(&base_anchors(), "lean=v4.34.1", &vacuous, TrustLevel::IsolatedTcb);
    assert_eq!(res.verdict, Verdict::Block);
    assert_eq!(res.witness.unwrap().kind, "vacuous_spec");
}

#[test]
fn missing_independent_checker_is_inconclusive_fail_closed() {
    let mut rep = clean_report();
    rep.independent_checker_passed = false;
    let res = audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb);
    assert_eq!(res.verdict, Verdict::Inconclusive);
}

#[test]
fn poisoned_olean_files_are_detected() {
    let tmp = std::env::temp_dir().join("refinement_gate_m3_olean_test");
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join(".lake/build")).unwrap();
    std::fs::write(tmp.join("Spec.lean"), "theorem t : True := trivial").unwrap();
    std::fs::write(tmp.join(".lake/build/Evil.olean"), "fake-olean").unwrap();

    let hits = find_poisoned_oleans(&tmp).unwrap();
    assert_eq!(hits.len(), 1);
    assert!(hits[0].ends_with("Evil.olean"));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn p0_multi_attr_newline_keywords_comments_and_empty_anchors() {
    // Empty anchors must fail closed as INCONCLUSIVE.
    assert_eq!(
        audit_lean_report(&[], "lean=v4.34.1", &clean_report(), TrustLevel::IsolatedTcb).verdict,
        Verdict::Inconclusive
    );

    // Obfuscated attributes and newline keywords must be blocked.
    for snippet in [
        "@[ inline, implemented_by evilFn ] def check := true",
        "attribute [implemented_by evilFn] check",
        "unsafe\ndef bypass : Unit := ()",
        "partial\ndef loop : Nat := loop",
    ] {
        let mut rep = clean_report();
        rep.source_text = snippet.to_string();
        let res = audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb);
        assert_eq!(res.verdict, Verdict::Block, "expected BLOCK for {snippet}");
    }

    // Comments and `admitted` identifier must NOT trigger false positives.
    let mut clean_comment = clean_report();
    clean_comment.source_text =
        "-- sorry admit unsafe\n/- nested /- sorry -/ -/\ntheorem admitted_ok : True := by trivial"
            .to_string();
    let res = audit_lean_report(&base_anchors(), "lean=v4.34.1", &clean_comment, TrustLevel::IsolatedTcb);
    assert_eq!(res.verdict, Verdict::Allow);
}

#[test]
fn p0_string_literals_do_not_swallow_following_unsafe_and_unclosed_comments_block() {
    let bypass = "def s := \"/-\"\nunsafe def evil : Unit := ()";
    let mut rep = clean_report();
    rep.source_text = bypass.to_string();
    assert_eq!(
        audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb).verdict,
        Verdict::Block
    );

    let bypass_line = "def s := \"--\" \nunsafe def evil : Unit := ()";
    rep.source_text = bypass_line.to_string();
    assert_eq!(
        audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb).verdict,
        Verdict::Block
    );

    let unclosed = "/- unclosed comment\ntheorem t : True := trivial";
    rep.source_text = unclosed.to_string();
    assert_eq!(
        audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb).verdict,
        Verdict::Block
    );
}

#[test]
fn p0_char_literals_raw_strings_and_attribute_init_false_positive() {
    // Char literal '"' must NOT desync string tracking and hide unsafe behind fake block comment.
    let char_bypass = "def q1 : Char := '\"'\ndef s1 : String := \" /- \"\nunsafe def evil : Unit := ()\ndef s2 : String := \" -/ \"\ndef q2 : Char := '\"'";
    let mut rep = clean_report();
    rep.source_text = char_bypass.to_string();
    assert_eq!(
        audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb).verdict,
        Verdict::Block
    );

    // Unclosed string literal must fail closed.
    rep.source_text = "def s := \"unterminated".to_string();
    assert_eq!(
        audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb).verdict,
        Verdict::Block
    );

    // @[simp] alongside `import Init` must NOT false-positive.
    rep.source_text = "import Init\n@[simp] theorem ok : True := by trivial".to_string();
    assert_eq!(
        audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb).verdict,
        Verdict::Allow
    );
}

#[test]
fn v02_or_else_attr_order_whitespace_bracket_in_str_and_raw_escape() {
    for snippet in [
        "attribute [implemented_by evil] check\n@[simp] theorem ok : True := trivial",
        "@ [implemented_by evil] def f := true",
        "attribute   [csimp] theorem f : True := trivial",
        "@[doc \"]\", implemented_by evil] def f := true",
        "def s := r\"a\\\" /- \"\nunsafe def evil : Unit := ()\ndef t := \" -/ \"",
    ] {
        let mut rep = clean_report();
        rep.source_text = snippet.to_string();
        assert_eq!(
            audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb)
                .verdict,
            Verdict::Block,
            "expected BLOCK for snippet: {snippet}"
        );
    }
}

#[test]
fn claude_audit_raw_backslash_axiom_and_skip_kernel_tc_block() {
    for snippet in [
        "def s := r\"\\\"\ntheorem t : True := by sorry",
        "axiom cheat : False",
        "set_option debug.skipKernelTC true\ntheorem t : True := by trivial",
    ] {
        let mut rep = clean_report();
        rep.source_text = snippet.to_string();
        assert_eq!(
            audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb)
                .verdict,
            Verdict::Block,
            "expected BLOCK for snippet: {snippet}"
        );
    }
}

#[test]
fn v02_guillemet_idents_nested_brackets_and_char_bracket_block() {
    for snippet in [
        "def «/-» := 1\nunsafe def evil : Unit := ()\ndef «-/» := 2",
        "@[myAttr [x], implemented_by evil] def f := true",
        "@[doc ']', implemented_by evil] def f := true",
        "def p := ('«', \"»/-\")\nunsafe def evil : Unit := ()\ndef q := \"-/\"",
        "@[inherit_doc «]», implemented_by g] def f : Nat := 1",
    ] {
        let mut rep = clean_report();
        rep.source_text = snippet.to_string();
        assert_eq!(
            audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb)
                .verdict,
            Verdict::Block,
            "expected BLOCK for snippet: {snippet}"
        );
    }
    // Non-ASCII identifier inside attribute must not panic on UTF-8 char boundary.
    let mut rep = clean_report();
    rep.source_text = "@[inherit_doc α] theorem ok : True := by trivial".to_string();
    assert_eq!(
        audit_lean_report(&base_anchors(), "lean=v4.34.1", &rep, TrustLevel::IsolatedTcb).verdict,
        Verdict::Allow
    );
}
