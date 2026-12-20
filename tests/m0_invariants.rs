use refinement_gate::contract::{verdict_exit_code, EngineKind, RefinementResult, TrustLevel, Verdict, Witness};
use refinement_gate::git_hygiene::{check_snapshot_tree, safe_git_command, validate_relative_snapshot_path, SAFE_GIT_CONFIG_ARGS};
use refinement_gate::jcs::to_canonical_string;
use refinement_gate::receipt::{
    cache_key, generate_ed25519_keypair, null_witness_hash, sign_receipt, signing_bytes,
    verify_receipt, ExpectedBinding, ReceiptError, ReceiptPayload, SignedReceipt,
};
use serde_json::json;
use std::collections::BTreeMap;
use std::path::Path;

fn sample_payload(key_id: &str, verdict: Verdict, trust_level: TrustLevel) -> ReceiptPayload {
    let mut engine_versions = BTreeMap::new();
    engine_versions.insert("refinement-gate".to_string(), "0.1.0".to_string());
    engine_versions.insert("tlc".to_string(), "pinned-tbd".to_string());
    ReceiptPayload {
        repo_id: "poteto/noodle".to_string(),
        target_ref: "refs/heads/main".to_string(),
        base_tree: "aaa111".to_string(),
        head_tree: "bbb222".to_string(),
        policy_sha256: "pol999".to_string(),
        bounds_hash: "bnd888".to_string(),
        engine_versions,
        trust_level,
        verdict,
        witness_hash: null_witness_hash(),
        key_id: key_id.to_string(),
    }
}

fn binding_from(payload: &ReceiptPayload) -> ExpectedBinding {
    ExpectedBinding {
        repo_id: payload.repo_id.clone(),
        target_ref: payload.target_ref.clone(),
        base_tree: payload.base_tree.clone(),
        head_tree: payload.head_tree.clone(),
        policy_sha256: payload.policy_sha256.clone(),
        bounds_hash: payload.bounds_hash.clone(),
        engine_versions: payload.engine_versions.clone(),
        key_id: payload.key_id.clone(),
    }
}

#[test]
fn jcs_sorts_keys_deterministically_without_whitespace() {
    let v1 = json!({"b": 1, "a": {"z": true, "m": [1, 2, null]}, "é": "x"});
    let v2 = json!({"é": "x", "a": {"m": [1, 2, null], "z": true}, "b": 1});
    let c1 = to_canonical_string(&v1).unwrap();
    let c2 = to_canonical_string(&v2).unwrap();
    assert_eq!(c1, c2);
    assert_eq!(c1, r#"{"a":{"m":[1,2,null],"z":true},"b":1,"é":"x"}"#);
}

#[test]
fn valid_isolated_allow_receipt_verifies() {
    let (priv_key, pub_key, key_id) = generate_ed25519_keypair().unwrap();
    let payload = sample_payload(&key_id, Verdict::Allow, TrustLevel::IsolatedTcb);
    let expected = binding_from(&payload);
    let signed = sign_receipt(payload, &priv_key).unwrap();
    assert!(verify_receipt(&signed, &pub_key, &expected).is_ok());
}

#[test]
fn dev_untrusted_receipt_is_rejected() {
    let (priv_key, pub_key, key_id) = generate_ed25519_keypair().unwrap();
    let payload = sample_payload(&key_id, Verdict::Allow, TrustLevel::DevUntrusted);
    let expected = binding_from(&payload);
    let signed = sign_receipt(payload, &priv_key).unwrap();
    assert!(matches!(
        verify_receipt(&signed, &pub_key, &expected),
        Err(ReceiptError::UntrustedExecution(TrustLevel::DevUntrusted))
    ));
}

#[test]
fn block_and_inconclusive_receipts_are_rejected() {
    let (priv_key, pub_key, key_id) = generate_ed25519_keypair().unwrap();
    for bad_verdict in [Verdict::Block, Verdict::Inconclusive] {
        let payload = sample_payload(&key_id, bad_verdict, TrustLevel::IsolatedTcb);
        let expected = binding_from(&payload);
        let signed = sign_receipt(payload, &priv_key).unwrap();
        assert!(matches!(
            verify_receipt(&signed, &pub_key, &expected),
            Err(ReceiptError::VerdictNotAllow(v)) if v == bad_verdict
        ));
    }
}

#[test]
fn tampered_binding_fields_are_rejected() {
    let (priv_key, pub_key, key_id) = generate_ed25519_keypair().unwrap();
    let payload = sample_payload(&key_id, Verdict::Allow, TrustLevel::IsolatedTcb);
    let base_expected = binding_from(&payload);
    let signed = sign_receipt(payload, &priv_key).unwrap();

    let mut bad = base_expected.clone();
    bad.base_tree = "forged_base".to_string();
    assert!(verify_receipt(&signed, &pub_key, &bad).is_err());

    let mut bad = base_expected.clone();
    bad.head_tree = "stale_head".to_string();
    assert!(verify_receipt(&signed, &pub_key, &bad).is_err());

    let mut bad = base_expected.clone();
    bad.policy_sha256 = "weakened_policy".to_string();
    assert!(verify_receipt(&signed, &pub_key, &bad).is_err());

    let mut bad = base_expected.clone();
    bad.bounds_hash = "depth_1".to_string();
    assert!(verify_receipt(&signed, &pub_key, &bad).is_err());

    let mut bad = base_expected.clone();
    bad.repo_id = "other/repo".to_string();
    assert!(verify_receipt(&signed, &pub_key, &bad).is_err());

    let mut bad = base_expected;
    bad.target_ref = "refs/heads/feature".to_string();
    assert!(verify_receipt(&signed, &pub_key, &bad).is_err());
}

#[test]
fn domain_prefix_is_enforced_in_signing_bytes() {
    let (priv_key, pub_key, key_id) = generate_ed25519_keypair().unwrap();
    let payload = sample_payload(&key_id, Verdict::Allow, TrustLevel::IsolatedTcb);
    let expected = binding_from(&payload);
    let msg = signing_bytes(&payload).unwrap();
    assert!(msg.starts_with(b"refinement-gate.receipt.v1\0"));

    // Sign without domain prefix -> must fail verification.
    let kp = ring::signature::Ed25519KeyPair::from_pkcs8(&priv_key).unwrap();
    let raw_without_prefix = &msg[b"refinement-gate.receipt.v1\0".len()..];
    let bad_sig = kp.sign(raw_without_prefix);
    let forged = SignedReceipt {
        payload,
        signature_hex: hex::encode(bad_sig.as_ref()),
    };
    assert!(matches!(
        verify_receipt(&forged, &pub_key, &expected),
        Err(ReceiptError::BadSignature)
    ));
}

#[test]
fn cache_key_changes_when_any_input_changes() {
    let mut ev1 = BTreeMap::new();
    ev1.insert("tlc".to_string(), "2.18".to_string());
    let mut ev2 = BTreeMap::new();
    ev2.insert("tlc".to_string(), "2.19".to_string());

    let k0 = cache_key("a", "b", "p", "bounds1", &ev1).unwrap();
    assert_eq!(k0, cache_key("a", "b", "p", "bounds1", &ev1).unwrap());
    assert_ne!(k0, cache_key("a", "b", "p2", "bounds1", &ev1).unwrap());
    assert_ne!(k0, cache_key("a", "b", "p", "bounds2", &ev1).unwrap());
    assert_ne!(k0, cache_key("a", "b", "p", "bounds1", &ev2).unwrap());
}

#[test]
fn git_hygiene_blocks_traversal_and_sets_safe_flags() {
    assert!(validate_relative_snapshot_path(Path::new("internal/reducer/reducer.go")).is_ok());
    assert!(validate_relative_snapshot_path(Path::new("../escape.txt")).is_err());
    assert!(validate_relative_snapshot_path(Path::new("/etc/passwd")).is_err());

    let cmd = safe_git_command(Path::new("."));
    let args: Vec<String> = cmd
        .get_args()
        .map(|a| a.to_string_lossy().to_string())
        .collect();
    for required in SAFE_GIT_CONFIG_ARGS {
        assert!(args.contains(&required.to_string()), "missing {required}");
    }

    let tmp_dir = std::env::temp_dir().join("refinement_gate_m0_snapshot_test");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();
    std::fs::write(tmp_dir.join("ok.txt"), "hello").unwrap();
    assert_eq!(check_snapshot_tree(&tmp_dir).unwrap(), 1);
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn witness_hash_and_exit_codes_are_stable() {
    assert_eq!(verdict_exit_code(Verdict::Allow), 0);
    assert_eq!(verdict_exit_code(Verdict::Block), 1);
    assert_eq!(verdict_exit_code(Verdict::Inconclusive), 2);

    let res = RefinementResult {
        engine: EngineKind::TlaTlc,
        verdict: Verdict::Block,
        trust_level: TrustLevel::IsolatedTcb,
        reason: "concurrent review lost".to_string(),
        witness: Some(Witness {
            kind: "missing_trace".to_string(),
            summary: "Review(A) -> Review(B) -> Approve(A)".to_string(),
            payload: json!(["Review(A)", "Review(B)", "Approve(A)"]),
            replayed: true,
        }),
        engine_versions: BTreeMap::new(),
        bounds_hash: "bnd".to_string(),
    };
    let h1 = res.witness_hash().unwrap();
    let h2 = res.witness_hash().unwrap();
    assert_eq!(h1, h2);
    assert_eq!(h1.len(), 64);
}

#[test]
fn p0_jcs_rejects_non_integer_floats_and_receipt_checks_versions_and_witness() {
    assert!(to_canonical_string(&json!(1.5)).is_err());
    assert!(to_canonical_string(&json!(1.0)).is_err());

    let (priv_key, pub_key, key_id) = generate_ed25519_keypair().unwrap();
    let mut payload = sample_payload(&key_id, Verdict::Allow, TrustLevel::IsolatedTcb);
    let mut expected = binding_from(&payload);

    // Non-null witness_hash on ALLOW must fail verification.
    payload.witness_hash = "non_null".to_string();
    let signed = sign_receipt(payload.clone(), &priv_key).unwrap();
    assert!(verify_receipt(&signed, &pub_key, &expected).is_err());

    // Mismatched engine_versions must fail verification.
    payload.witness_hash = null_witness_hash();
    let signed = sign_receipt(payload, &priv_key).unwrap();
    let mut wrong_versions = BTreeMap::new();
    wrong_versions.insert("refinement-gate".to_string(), "0.0.1-buggy".to_string());
    expected.engine_versions = wrong_versions;
    assert!(matches!(
        verify_receipt(&signed, &pub_key, &expected),
        Err(ReceiptError::EngineVersionsMismatch)
    ));
}

#[test]
fn v02_empty_binding_fields_are_rejected() {
    let (priv_key, pub_key, key_id) = generate_ed25519_keypair().unwrap();
    let mut payload = sample_payload(&key_id, Verdict::Allow, TrustLevel::IsolatedTcb);
    payload.repo_id = "".to_string();
    let expected = binding_from(&payload);
    let signed = sign_receipt(payload, &priv_key).unwrap();
    assert!(verify_receipt(&signed, &pub_key, &expected).is_err());
}
