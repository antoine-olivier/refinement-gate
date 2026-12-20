use refinement_gate::contract::{TrustLevel, Verdict};
use refinement_gate::engine_a::{compare_models, ObservableGraph};
use std::collections::BTreeMap;

fn concurrent_reviews_base() -> ObservableGraph {
    let mut safe_states = BTreeMap::new();
    for s in ["{}", "{A}", "{B}", "{A,B}"] {
        safe_states.insert(s.to_string(), true);
    }
    ObservableGraph {
        name: "ConcurrentReviewsBase".to_string(),
        initial: "{}".to_string(),
        transitions: vec![
            ("{}".into(), "Review(A)".into(), "{A}".into()),
            ("{}".into(), "Review(B)".into(), "{B}".into()),
            ("{A}".into(), "Review(B)".into(), "{A,B}".into()),
            ("{B}".into(), "Review(A)".into(), "{A,B}".into()),
            ("{A}".into(), "Approve(A)".into(), "{}".into()),
            ("{B}".into(), "Approve(B)".into(), "{}".into()),
            ("{A,B}".into(), "Approve(A)".into(), "{B}".into()),
            ("{A,B}".into(), "Approve(B)".into(), "{A}".into()),
        ],
        safe_states,
        saturated: false,
        bounds_hash: "depth=4,orders=2".to_string(),
    }
}

fn concurrent_reviews_serialized_head() -> ObservableGraph {
    let mut safe_states = BTreeMap::new();
    for s in ["{}", "{A}", "{B}"] {
        safe_states.insert(s.to_string(), true);
    }
    ObservableGraph {
        name: "ConcurrentReviewsSerialized".to_string(),
        initial: "{}".to_string(),
        transitions: vec![
            ("{}".into(), "Review(A)".into(), "{A}".into()),
            ("{}".into(), "Review(B)".into(), "{B}".into()),
            ("{A}".into(), "Approve(A)".into(), "{}".into()),
            ("{B}".into(), "Approve(B)".into(), "{}".into()),
        ],
        safe_states,
        saturated: false,
        bounds_hash: "depth=4,orders=2".to_string(),
    }
}

#[test]
fn renamed_equivalent_model_is_allowed_negative_control() {
    let base = concurrent_reviews_base();
    // Renamed internal state names, identical observable trace language.
    let mut head = base.clone();
    head.name = "ConcurrentReviewsRefactored".to_string();
    head.initial = "s0".to_string();
    head.transitions = base
        .transitions
        .iter()
        .map(|(s, e, d)| (format!("s_{s}"), e.clone(), format!("s_{d}")))
        .collect();
    head.initial = "s_{}".to_string();
    head.safe_states = base
        .safe_states
        .iter()
        .map(|(k, v)| (format!("s_{k}"), *v))
        .collect();

    let res = compare_models(&base, &head, TrustLevel::DevUntrusted, 1000);
    assert_eq!(res.verdict, Verdict::Allow);
    assert!(res.witness.is_none());
}

#[test]
fn serialized_model_is_blocked_with_shortest_missing_witness() {
    let base = concurrent_reviews_base();
    let head = concurrent_reviews_serialized_head();
    let res = compare_models(&base, &head, TrustLevel::DevUntrusted, 1000);
    assert_eq!(res.verdict, Verdict::Block);
    let w = res.witness.expect("witness must be present");
    assert_eq!(w.kind, "missing_trace");
    assert_eq!(w.payload["events"], serde_json::json!(["Review(A)", "Review(B)"]));
}

#[test]
fn safety_regression_extra_illegal_trace_is_blocked() {
    let base = concurrent_reviews_base();
    let mut head = base.clone();
    head.transitions
        .push(("{}".into(), "Approve(A)".into(), "{}".into())); // illegal approve without review!
    let res = compare_models(&base, &head, TrustLevel::DevUntrusted, 1000);
    assert_eq!(res.verdict, Verdict::Block);
    let w = res.witness.expect("witness must be present");
    assert_eq!(w.kind, "illegal_trace");
    assert_eq!(w.payload["events"], serde_json::json!(["Approve(A)"]));
}

#[test]
fn property_weakening_is_blocked() {
    let mut base = concurrent_reviews_base();
    let head = base.clone();
    base.safe_states.insert("{A,B}".to_string(), false);
    let res = compare_models(&base, &head, TrustLevel::DevUntrusted, 1000);
    assert_eq!(res.verdict, Verdict::Block);
    let w = res.witness.expect("witness must be present");
    assert_eq!(w.kind, "weakened_property");
}

#[test]
fn saturated_or_mismatched_bounds_are_inconclusive_fail_closed() {
    let base = concurrent_reviews_base();
    let mut head_sat = base.clone();
    head_sat.saturated = true;
    assert_eq!(
        compare_models(&base, &head_sat, TrustLevel::DevUntrusted, 1000).verdict,
        Verdict::Inconclusive
    );

    let mut head_bounds = base.clone();
    head_bounds.bounds_hash = "depth=1,orders=1".to_string();
    assert_eq!(
        compare_models(&base, &head_bounds, TrustLevel::DevUntrusted, 1000).verdict,
        Verdict::Inconclusive
    );
}

#[test]
fn p0_property_weakening_cannot_bypass_via_state_renaming_or_omission() {
    let mut base = concurrent_reviews_base();
    base.safe_states.insert("{A,B}".to_string(), false);

    // Rename every state and flip `{A,B}` -> true in head.
    let mut head = base.clone();
    head.initial = "h_{}".to_string();
    head.transitions = base
        .transitions
        .iter()
        .map(|(s, e, d)| (format!("h_{s}"), e.clone(), format!("h_{d}")))
        .collect();
    head.safe_states = base
        .safe_states
        .iter()
        .map(|(k, _)| (format!("h_{k}"), true))
        .collect();

    let res = compare_models(&base, &head, TrustLevel::DevUntrusted, 1000);
    assert_eq!(res.verdict, Verdict::Block);
    assert_eq!(res.witness.unwrap().kind, "weakened_property");

    // Omitting a reachable state label must fail closed as INCONCLUSIVE.
    head.safe_states.remove("h_{A,B}");
    let res2 = compare_models(&base, &head, TrustLevel::DevUntrusted, 1000);
    assert_eq!(res2.verdict, Verdict::Inconclusive);
}

#[test]
fn v02_removing_an_unsafe_trace_is_allowed_as_hardening() {
    let mut base = concurrent_reviews_base();
    base.transitions
        .push(("{}".into(), "IllegalApprove".into(), "bad_state".into()));
    base.safe_states.insert("bad_state".into(), false);

    // Head fixes the bug by removing the unsafe trace; all safe traces remain intact.
    let head = concurrent_reviews_base();
    let res = compare_models(&base, &head, TrustLevel::DevUntrusted, 1000);
    assert_eq!(res.verdict, Verdict::Allow);
}

#[test]
fn claude_audit_unlabeled_base_state_fails_closed_as_inconclusive() {
    let base = ObservableGraph {
        name: "BaseUnlabeled".into(),
        initial: "{}".into(),
        transitions: vec![("{}".into(), "Review(A)".into(), "{A}".into())],
        safe_states: BTreeMap::from([("{}".into(), true)]), // {A} unlabeled!
        saturated: false,
        bounds_hash: "depth=1".into(),
    };
    let head = ObservableGraph {
        name: "HeadDropped".into(),
        initial: "{}".into(),
        transitions: vec![],
        safe_states: BTreeMap::from([("{}".into(), true)]),
        saturated: false,
        bounds_hash: "depth=1".into(),
    };
    assert_eq!(
        compare_models(&base, &head, TrustLevel::DevUntrusted, 1000).verdict,
        Verdict::Inconclusive
    );
}

#[test]
fn v02_nondeterministic_self_comparison_is_reflexive_and_unlabeled_after_unsafe_inconclusive() {
    let nfa = ObservableGraph {
        name: "NfaSelf".into(),
        initial: "s0".into(),
        transitions: vec![
            ("s0".into(), "e".into(), "s1".into()),
            ("s0".into(), "e".into(), "s2".into()),
        ],
        safe_states: BTreeMap::from([("s0".into(), true), ("s1".into(), true), ("s2".into(), false)]),
        saturated: false,
        bounds_hash: "nfa=1".into(),
    };
    assert_eq!(compare_models(&nfa, &nfa, TrustLevel::DevUntrusted, 1000).verdict, Verdict::Allow);

    // Unlabeled state reachable only after an unsafe state must still fail closed (INCONCLUSIVE).
    let unlabeled_after_unsafe = ObservableGraph {
        name: "UnlabeledAfterUnsafe".into(),
        initial: "s0".into(),
        transitions: vec![
            ("s0".into(), "bad".into(), "s_bad".into()),
            ("s_bad".into(), "next".into(), "s_unlabeled".into()),
        ],
        safe_states: BTreeMap::from([("s0".into(), true), ("s_bad".into(), false)]),
        saturated: false,
        bounds_hash: "nfa=2".into(),
    };
    assert_eq!(
        compare_models(&unlabeled_after_unsafe, &unlabeled_after_unsafe, TrustLevel::DevUntrusted, 1000).verdict,
        Verdict::Inconclusive
    );
}

#[test]
fn v02_safe_to_unsafe_head_regression_blocked() {
    let base = ObservableGraph {
        name: "BaseSafe".into(),
        initial: "s0".into(),
        transitions: vec![("s0".into(), "a".into(), "s1".into())],
        safe_states: BTreeMap::from([("s0".into(), true), ("s1".into(), true)]),
        saturated: false,
        bounds_hash: "prop=1".into(),
    };
    let head_unsafe = ObservableGraph {
        name: "HeadUnsafe".into(),
        initial: "s0".into(),
        transitions: vec![("s0".into(), "a".into(), "s1".into())],
        safe_states: BTreeMap::from([("s0".into(), true), ("s1".into(), false)]),
        saturated: false,
        bounds_hash: "prop=1".into(),
    };
    assert_eq!(
        compare_models(&base, &head_unsafe, TrustLevel::DevUntrusted, 1000).verdict,
        Verdict::Block
    );
}
