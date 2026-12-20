use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// Verdict returned by every RefinementGate proof engine.
/// Strict fail-closed policy (R3): only `Allow` permits auto-merge.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Verdict {
    Allow,
    Block,
    Inconclusive,
}

/// Trust boundary under which a run executed (§4bis invariant 1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TrustLevel {
    /// Executed inside an ephemeral networkless Linux container without the signing key.
    IsolatedTcb,
    /// Executed natively (e.g., Windows dev box) without OS isolation. Never valid for merge.
    DevUntrusted,
}

/// Proof engine identifier (R1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EngineKind {
    TlaTlc,
    Z3,
    LeanAxiomZero,
}

/// Explicit rule polarity required by Engine B (§4bis invariant 5).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Polarity {
    Allow,
    Deny,
}

/// Minimal executable witness attached to `Block` verdicts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Witness {
    pub kind: String,
    pub summary: String,
    /// Ordered observable events (Engine A) or structured counterexample payload (Engine B/C).
    pub payload: serde_json::Value,
    pub replayed: bool,
}

/// Unified output contract shared by all three engines.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefinementResult {
    pub engine: EngineKind,
    pub verdict: Verdict,
    pub trust_level: TrustLevel,
    pub reason: String,
    pub witness: Option<Witness>,
    pub engine_versions: BTreeMap<String, String>,
    pub bounds_hash: String,
}

impl RefinementResult {
    /// SHA-256 hex digest of the canonical witness payload, or of `null` when absent.
    pub fn witness_hash(&self) -> Result<String, crate::jcs::JcsError> {
        let canonical = match &self.witness {
            Some(w) => crate::jcs::to_canonical_string(
                &serde_json::to_value(w)
                    .map_err(|e| crate::jcs::JcsError::Serialization(e.to_string()))?,
            )?,
            None => "null".to_string(),
        };
        let mut hasher = Sha256::new();
        hasher.update(canonical.as_bytes());
        Ok(hex::encode(hasher.finalize()))
    }
}

/// Exit code contract for the `refinement-gate` CLI.
/// `0` = ALLOW, `1` = BLOCK, `2` = INCONCLUSIVE (fail-closed).
pub fn verdict_exit_code(verdict: Verdict) -> i32 {
    match verdict {
        Verdict::Allow => 0,
        Verdict::Block => 1,
        Verdict::Inconclusive => 2,
    }
}
