use crate::contract::{TrustLevel, Verdict};
use crate::jcs::{self, JcsError};
use ring::signature::{Ed25519KeyPair, KeyPair, UnparsedPublicKey, ED25519};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use thiserror::Error;

/// Domain separation prefix enforced on every signed receipt (§4bis invariant 2).
pub const RECEIPT_DOMAIN_PREFIX: &[u8] = b"refinement-gate.receipt.v1\0";

#[derive(Debug, Error)]
pub enum ReceiptError {
    #[error("JCS canonicalization failed: {0}")]
    Jcs(#[from] JcsError),
    #[error("JSON serialization failed: {0}")]
    Json(#[from] serde_json::Error),
    #[error("invalid hex encoding: {0}")]
    Hex(#[from] hex::FromHexError),
    #[error("invalid Ed25519 key material")]
    InvalidKey,
    #[error("payload key_id `{payload}` does not match signing key `{derived}`")]
    SigningKeyMismatch { payload: String, derived: String },
    #[error("signature verification failed")]
    BadSignature,
    #[error("receipt rejected: verdict is {0:?}, expected ALLOW")]
    VerdictNotAllow(Verdict),
    #[error("receipt rejected: trust_level is {0:?}, expected isolated_tcb")]
    UntrustedExecution(TrustLevel),
    #[error("receipt rejected: field `{field}` mismatch (expected `{expected}`, got `{actual}`)")]
    BindingMismatch {
        field: &'static str,
        expected: String,
        actual: String,
    },
    #[error("receipt rejected: engine_versions mismatch")]
    EngineVersionsMismatch,
    #[error("receipt rejected: unknown key_id `{0}`")]
    UnknownKeyId(String),
}

/// Signed payload fields required by §4bis invariant 2.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReceiptPayload {
    pub repo_id: String,
    pub target_ref: String,
    pub base_tree: String,
    pub head_tree: String,
    pub policy_sha256: String,
    pub bounds_hash: String,
    pub engine_versions: BTreeMap<String, String>,
    pub trust_level: TrustLevel,
    pub verdict: Verdict,
    pub witness_hash: String,
    pub key_id: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignedReceipt {
    pub payload: ReceiptPayload,
    /// Hex-encoded Ed25519 signature over `RECEIPT_DOMAIN_PREFIX || JCS(payload)`.
    pub signature_hex: String,
}

/// Expected target state against which a receipt must verify.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpectedBinding {
    pub repo_id: String,
    pub target_ref: String,
    pub base_tree: String,
    pub head_tree: String,
    pub policy_sha256: String,
    pub bounds_hash: String,
    pub engine_versions: BTreeMap<String, String>,
    pub key_id: String,
}

/// SHA-256 hex digest of JSON `null` (expected `witness_hash` for `ALLOW` verdicts).
pub fn null_witness_hash() -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"null");
    hex::encode(hasher.finalize())
}

/// Compute the deterministic signing message: `RECEIPT_DOMAIN_PREFIX || JCS(payload)`.
pub fn signing_bytes(payload: &ReceiptPayload) -> Result<Vec<u8>, ReceiptError> {
    let val = serde_json::to_value(payload)?;
    let canonical = jcs::to_canonical_string(&val)?;
    let mut msg = Vec::with_capacity(RECEIPT_DOMAIN_PREFIX.len() + canonical.len());
    msg.extend_from_slice(RECEIPT_DOMAIN_PREFIX);
    msg.extend_from_slice(canonical.as_bytes());
    Ok(msg)
}

/// Sign a receipt payload using a PKCS#8-encoded Ed25519 private key.
/// Enforces that `payload.key_id` matches the signing key's derived id.
pub fn sign_receipt(
    payload: ReceiptPayload,
    pkcs8_private_key: &[u8],
) -> Result<SignedReceipt, ReceiptError> {
    let key_pair =
        Ed25519KeyPair::from_pkcs8(pkcs8_private_key).map_err(|_| ReceiptError::InvalidKey)?;
    let derived = key_id_for_public_key(key_pair.public_key().as_ref());
    if payload.key_id != derived {
        return Err(ReceiptError::SigningKeyMismatch {
            payload: payload.key_id,
            derived,
        });
    }
    let msg = signing_bytes(&payload)?;
    let sig = key_pair.sign(&msg);
    Ok(SignedReceipt {
        payload,
        signature_hex: hex::encode(sig.as_ref()),
    })
}

/// Compute a stable key_id from a raw 32-byte Ed25519 public key (first 16 hex chars of SHA-256).
pub fn key_id_for_public_key(public_key_bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(public_key_bytes);
    hex::encode(hasher.finalize())[..16].to_string()
}

/// Compute cache key for `requirements.toml` / external hook caches (§4bis invariant 2).
pub fn cache_key(
    base_tree: &str,
    head_tree: &str,
    policy_sha256: &str,
    bounds_hash: &str,
    engine_versions: &BTreeMap<String, String>,
) -> Result<String, ReceiptError> {
    let obj = serde_json::json!({
        "base_tree": base_tree,
        "head_tree": head_tree,
        "policy_sha256": policy_sha256,
        "bounds_hash": bounds_hash,
        "engine_versions": engine_versions,
    });
    let canonical = jcs::to_canonical_string(&obj)?;
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    Ok(hex::encode(hasher.finalize()))
}

/// Strictly verify a signed receipt against the expected state and trust policy.
/// Rejects any non-`ALLOW` verdict, any `dev_untrusted` run, any mismatched binding,
/// any mismatched `engine_versions`, any non-null `witness_hash` on `ALLOW`, and any bad signature.
pub fn verify_receipt(
    receipt: &SignedReceipt,
    public_key_bytes: &[u8],
    expected: &ExpectedBinding,
) -> Result<(), ReceiptError> {
    let derived_key_id = key_id_for_public_key(public_key_bytes);
    if receipt.payload.key_id != expected.key_id || receipt.payload.key_id != derived_key_id {
        return Err(ReceiptError::UnknownKeyId(receipt.payload.key_id.clone()));
    }

    let msg = signing_bytes(&receipt.payload)?;
    let sig_bytes = hex::decode(&receipt.signature_hex)?;
    let public_key = UnparsedPublicKey::new(&ED25519, public_key_bytes);
    public_key
        .verify(&msg, &sig_bytes)
        .map_err(|_| ReceiptError::BadSignature)?;

    if receipt.payload.verdict != Verdict::Allow {
        return Err(ReceiptError::VerdictNotAllow(receipt.payload.verdict));
    }
    if receipt.payload.trust_level != TrustLevel::IsolatedTcb {
        return Err(ReceiptError::UntrustedExecution(
            receipt.payload.trust_level,
        ));
    }

    check_eq("repo_id", &expected.repo_id, &receipt.payload.repo_id)?;
    check_eq(
        "target_ref",
        &expected.target_ref,
        &receipt.payload.target_ref,
    )?;
    check_eq("base_tree", &expected.base_tree, &receipt.payload.base_tree)?;
    check_eq("head_tree", &expected.head_tree, &receipt.payload.head_tree)?;
    check_eq(
        "policy_sha256",
        &expected.policy_sha256,
        &receipt.payload.policy_sha256,
    )?;
    check_eq(
        "bounds_hash",
        &expected.bounds_hash,
        &receipt.payload.bounds_hash,
    )?;
    check_eq(
        "witness_hash",
        &null_witness_hash(),
        &receipt.payload.witness_hash,
    )?;
    if receipt.payload.engine_versions.is_empty()
        || receipt.payload.engine_versions != expected.engine_versions
    {
        return Err(ReceiptError::EngineVersionsMismatch);
    }

    Ok(())
}

/// Helper to generate a fresh Ed25519 key pair (PKCS#8 bytes, raw public key bytes, key_id).
pub fn generate_ed25519_keypair() -> Result<(Vec<u8>, Vec<u8>, String), ReceiptError> {
    let rng = ring::rand::SystemRandom::new();
    let pkcs8 = Ed25519KeyPair::generate_pkcs8(&rng).map_err(|_| ReceiptError::InvalidKey)?;
    let kp = Ed25519KeyPair::from_pkcs8(pkcs8.as_ref()).map_err(|_| ReceiptError::InvalidKey)?;
    let pub_bytes = kp.public_key().as_ref().to_vec();
    let key_id = key_id_for_public_key(&pub_bytes);
    Ok((pkcs8.as_ref().to_vec(), pub_bytes, key_id))
}

fn check_eq(field: &'static str, expected: &str, actual: &str) -> Result<(), ReceiptError> {
    if expected.is_empty() || expected != actual {
        return Err(ReceiptError::BindingMismatch {
            field,
            expected: expected.to_string(),
            actual: actual.to_string(),
        });
    }
    Ok(())
}
