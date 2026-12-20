use refinement_gate::contract::{verdict_exit_code, TrustLevel, Verdict};
use refinement_gate::engine_a::{compare_models, ObservableGraph};
use refinement_gate::engine_b::{
    build_refinement_model_smt, compare_rules_with_solver, run_z3, PolicyRule, SmtStatus,
};
use refinement_gate::engine_c::{audit_lean_report, LeanAuditReport, TheoremAnchor};
use refinement_gate::receipt::{
    generate_ed25519_keypair, key_id_for_public_key, sign_receipt, verify_receipt,
    ExpectedBinding, ReceiptPayload, SignedReceipt,
};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Deserialize)]
struct EngineACase {
    base: ObservableGraph,
    head: ObservableGraph,
    #[serde(default = "default_max_states")]
    max_product_states: usize,
}

fn default_max_states() -> usize {
    10_000
}

#[derive(Deserialize)]
struct EngineBCase {
    base: PolicyRule,
    head: PolicyRule,
}

#[derive(Deserialize)]
struct EngineCCase {
    anchors: Vec<TheoremAnchor>,
    expected_bounds_hash: String,
    report: LeanAuditReport,
}

#[derive(Deserialize)]
struct BenchManifest {
    manifest: Vec<BenchEntry>,
}

#[derive(Deserialize)]
struct BenchEntry {
    id: String,
    engine: String,
    file: String,
    expected: String,
}

fn parse_flags(args: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut map = BTreeMap::new();
    let mut i = 0;
    while i < args.len() {
        let Some(key) = args[i].strip_prefix("--") else {
            return Err(format!("unexpected positional argument `{}`", args[i]));
        };
        let Some(val) = args.get(i + 1) else {
            return Err(format!("missing value for flag --{key}"));
        };
        if val.starts_with("--") {
            return Err(format!("missing value for flag --{key} (got `{val}`)"));
        }
        map.insert(key.to_string(), val.clone());
        i += 2;
    }
    Ok(map)
}

fn require_flag<'a>(flags: &'a BTreeMap<String, String>, key: &str) -> Result<&'a str, String> {
    flags
        .get(key)
        .map(String::as_str)
        .ok_or_else(|| format!("missing required flag --{key}"))
}

fn parse_trust_level(flags: &BTreeMap<String, String>) -> Result<TrustLevel, String> {
    match flags.get("trust-level").map(String::as_str) {
        None | Some("dev_untrusted") => Ok(TrustLevel::DevUntrusted),
        Some("isolated_tcb") => Ok(TrustLevel::IsolatedTcb),
        Some(other) => Err(format!("invalid --trust-level `{other}`")),
    }
}

fn write_private_key(path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::io::Write;
        use std::os::unix::fs::OpenOptionsExt;
        let mut f = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(path)?;
        f.write_all(bytes)?;
        Ok(())
    }
    #[cfg(not(unix))]
    {
        std::fs::write(path, bytes)
    }
}

fn emit_result(res: &refinement_gate::contract::RefinementResult) -> ExitCode {
    match serde_json::to_string_pretty(res) {
        Ok(json) => {
            println!("{json}");
            ExitCode::from(verdict_exit_code(res.verdict) as u8)
        }
        Err(e) => {
            eprintln!("INCONCLUSIVE: failed to serialize result: {e}");
            ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8)
        }
    }
}

fn verdict_label(v: Verdict) -> &'static str {
    match v {
        Verdict::Allow => "ALLOW",
        Verdict::Block => "BLOCK",
        Verdict::Inconclusive => "INCONCLUSIVE",
    }
}

fn eval_engine(
    engine: &str,
    raw: &str,
    trust_level: TrustLevel,
    z3_bin: &str,
) -> Result<refinement_gate::contract::RefinementResult, String> {
    match engine {
        "tla-tlc" => {
            let case: EngineACase =
                serde_json::from_str(raw).map_err(|e| format!("invalid Engine A JSON: {e}"))?;
            Ok(compare_models(&case.base, &case.head, trust_level, case.max_product_states))
        }
        "z3" => {
            let case: EngineBCase =
                serde_json::from_str(raw).map_err(|e| format!("invalid Engine B JSON: {e}"))?;
            let mut res =
                compare_rules_with_solver(&case.base, &case.head, trust_level, |smt| {
                    run_z3(smt, z3_bin)
                });
            if res.verdict == Verdict::Block
                && res.witness.as_ref().is_some_and(|w| w.kind == "smt_counterexample")
            {
                if let Ok(model_smt) = build_refinement_model_smt(&case.base, &case.head) {
                    if let SmtStatus::Sat(model) = run_z3(&model_smt, z3_bin) {
                        if let Some(w) = res.witness.as_mut() {
                            w.payload["model"] = serde_json::Value::String(model);
                        }
                    }
                }
            }
            Ok(res)
        }
        "lean-axiom-zero" => {
            let case: EngineCCase =
                serde_json::from_str(raw).map_err(|e| format!("invalid Engine C JSON: {e}"))?;
            Ok(audit_lean_report(
                &case.anchors,
                &case.expected_bounds_hash,
                &case.report,
                trust_level,
            ))
        }
        other => Err(format!(
            "unknown engine `{other}` (expected tla-tlc|z3|lean-axiom-zero)"
        )),
    }
}

fn run_bench(flags: &BTreeMap<String, String>) -> ExitCode {
    let dir = match require_flag(flags, "dir") {
        Ok(v) => PathBuf::from(v),
        Err(e) => {
            eprintln!("INCONCLUSIVE: {e}");
            return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
        }
    };
    let trust_level = match parse_trust_level(flags) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("INCONCLUSIVE: {e}");
            return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
        }
    };
    let z3_bin = flags.get("z3-bin").map(String::as_str).unwrap_or("z3");
    let manifest_raw = match std::fs::read_to_string(dir.join("manifest.json")) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("INCONCLUSIVE: failed reading manifest.json: {e}");
            return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
        }
    };
    let manifest: BenchManifest = match serde_json::from_str(&manifest_raw) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("INCONCLUSIVE: invalid manifest.json: {e}");
            return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
        }
    };

    let mut passed = 0usize;
    let total = manifest.manifest.len();
    for entry in &manifest.manifest {
        let raw = match std::fs::read_to_string(dir.join(&entry.file)) {
            Ok(s) => s,
            Err(e) => {
                println!("FAIL {:38} read_error: {e}", entry.id);
                continue;
            }
        };
        match eval_engine(&entry.engine, &raw, trust_level, z3_bin) {
            Ok(res) => {
                let got = verdict_label(res.verdict);
                let ok = got == entry.expected;
                if ok {
                    passed += 1;
                }
                println!(
                    "{:4} {:38} expected={:12} got={}",
                    if ok { "PASS" } else { "FAIL" },
                    entry.id,
                    entry.expected,
                    got
                );
            }
            Err(e) => {
                println!("FAIL {:38} error: {e}", entry.id);
            }
        }
    }
    println!("WeakeningBench summary: {passed}/{total} passed");
    if passed == total && total > 0 {
        ExitCode::from(0)
    } else {
        ExitCode::from(1)
    }
}

fn run_check(flags: &BTreeMap<String, String>) -> ExitCode {
    let engine = match require_flag(flags, "engine") {
        Ok(v) => v,
        Err(e) => {
            eprintln!("INCONCLUSIVE: {e}");
            return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
        }
    };
    let input_path = match require_flag(flags, "input") {
        Ok(v) => v,
        Err(e) => {
            eprintln!("INCONCLUSIVE: {e}");
            return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
        }
    };
    let trust_level = match parse_trust_level(flags) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("INCONCLUSIVE: {e}");
            return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
        }
    };
    let z3_bin = flags.get("z3-bin").map(String::as_str).unwrap_or("z3");
    let raw = match std::fs::read_to_string(input_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("INCONCLUSIVE: failed reading input `{input_path}`: {e}");
            return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
        }
    };
    match eval_engine(engine, &raw, trust_level, z3_bin) {
        Ok(res) => emit_result(&res),
        Err(e) => {
            eprintln!("INCONCLUSIVE: {e}");
            ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8)
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let sub = args.get(1).map(String::as_str).unwrap_or("help");
    let flags = if args.len() > 2 {
        match parse_flags(&args[2..]) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("INCONCLUSIVE: {e}");
                return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
            }
        }
    } else {
        BTreeMap::new()
    };

    match sub {
        "keygen" => {
            let out_dir = match require_flag(&flags, "out-dir") {
                Ok(v) => PathBuf::from(v),
                Err(e) => {
                    eprintln!("INCONCLUSIVE: {e}");
                    return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
                }
            };
            if let Err(err) = std::fs::create_dir_all(&out_dir) {
                eprintln!("INCONCLUSIVE: failed to create out-dir: {err}");
                return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
            }
            match generate_ed25519_keypair() {
                Ok((pkcs8, pub_bytes, key_id)) => {
                    let priv_path = out_dir.join("ed25519_pkcs8.bin");
                    let pub_path = out_dir.join("ed25519_pub.hex");
                    if let Err(err) = write_private_key(&priv_path, &pkcs8)
                        .and_then(|_| std::fs::write(&pub_path, hex::encode(pub_bytes)))
                    {
                        eprintln!("INCONCLUSIVE: failed to write keys: {err}");
                        return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
                    }
                    println!("key_id={key_id}");
                    ExitCode::from(0)
                }
                Err(err) => {
                    eprintln!("INCONCLUSIVE: keygen failed: {err}");
                    ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8)
                }
            }
        }
        "verify-receipt" => {
            let (receipt_path, pubkey_path, expected) = match (|| -> Result<(&str, &str, ExpectedBinding), String> {
                let receipt_path = require_flag(&flags, "receipt")?;
                let pubkey_path = require_flag(&flags, "pubkey-hex")?;
                let raw_ev = require_flag(&flags, "engine-versions-json")?;
                let engine_versions: BTreeMap<String, String> = serde_json::from_str(raw_ev)
                    .map_err(|e| format!("invalid --engine-versions-json: {e}"))?;
                let expected = ExpectedBinding {
                    repo_id: require_flag(&flags, "repo-id")?.to_string(),
                    target_ref: require_flag(&flags, "target-ref")?.to_string(),
                    base_tree: require_flag(&flags, "base-tree")?.to_string(),
                    head_tree: require_flag(&flags, "head-tree")?.to_string(),
                    policy_sha256: require_flag(&flags, "policy-sha256")?.to_string(),
                    bounds_hash: require_flag(&flags, "bounds-hash")?.to_string(),
                    engine_versions,
                    key_id: require_flag(&flags, "key-id")?.to_string(),
                };
                Ok((receipt_path, pubkey_path, expected))
            })() {
                Ok(v) => v,
                Err(err) => {
                    eprintln!("INCONCLUSIVE: {err}");
                    return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
                }
            };
            let receipt_str = match std::fs::read_to_string(receipt_path) {
                Ok(s) => s,
                Err(err) => {
                    eprintln!("INCONCLUSIVE: failed reading receipt: {err}");
                    return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
                }
            };
            let pub_hex = match std::fs::read_to_string(pubkey_path) {
                Ok(s) => s,
                Err(err) => {
                    eprintln!("INCONCLUSIVE: failed reading pubkey: {err}");
                    return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
                }
            };
            let signed: SignedReceipt = match serde_json::from_str(&receipt_str) {
                Ok(r) => r,
                Err(err) => {
                    eprintln!("BLOCK: malformed receipt JSON: {err}");
                    return ExitCode::from(verdict_exit_code(Verdict::Block) as u8);
                }
            };
            let pub_bytes = match hex::decode(pub_hex.trim()) {
                Ok(b) => b,
                Err(err) => {
                    eprintln!("INCONCLUSIVE: invalid pubkey hex: {err}");
                    return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
                }
            };
            match verify_receipt(&signed, &pub_bytes, &expected) {
                Ok(()) => {
                    println!("ALLOW: receipt verified");
                    ExitCode::from(verdict_exit_code(Verdict::Allow) as u8)
                }
                Err(err) => {
                    eprintln!("BLOCK: {err}");
                    ExitCode::from(verdict_exit_code(Verdict::Block) as u8)
                }
            }
        }
        // TCB-internal signing helper: signs a caller-supplied RefinementResult JSON without re-running engines.
        "sign-receipt" => {
            let signed = match (|| -> Result<(SignedReceipt, String), String> {
                let result_path = require_flag(&flags, "result")?;
                let privkey_path = require_flag(&flags, "privkey")?;
                let out_path = require_flag(&flags, "out")?;
                let repo_id = require_flag(&flags, "repo-id")?.to_string();
                let target_ref = require_flag(&flags, "target-ref")?.to_string();
                let base_tree = require_flag(&flags, "base-tree")?.to_string();
                let head_tree = require_flag(&flags, "head-tree")?.to_string();
                let policy_sha256 = require_flag(&flags, "policy-sha256")?.to_string();
                let raw_result = std::fs::read_to_string(result_path)
                    .map_err(|e| format!("failed reading --result: {e}"))?;
                let res: refinement_gate::contract::RefinementResult =
                    serde_json::from_str(&raw_result)
                        .map_err(|e| format!("invalid RefinementResult JSON: {e}"))?;
                let witness_hash = res.witness_hash().map_err(|e| format!("witness hash: {e}"))?;
                let priv_bytes = std::fs::read(privkey_path)
                    .map_err(|e| format!("failed reading --privkey: {e}"))?;
                let kp = ring::signature::Ed25519KeyPair::from_pkcs8(&priv_bytes)
                    .map_err(|_| "invalid Ed25519 PKCS#8 private key".to_string())?;
                let key_id = key_id_for_public_key(ring::signature::KeyPair::public_key(&kp).as_ref());
                let payload = ReceiptPayload {
                    repo_id,
                    target_ref,
                    base_tree,
                    head_tree,
                    policy_sha256,
                    bounds_hash: res.bounds_hash,
                    engine_versions: res.engine_versions,
                    trust_level: res.trust_level,
                    verdict: res.verdict,
                    witness_hash,
                    key_id,
                };
                let signed = sign_receipt(payload, &priv_bytes)
                    .map_err(|e| format!("signing failed: {e}"))?;
                Ok((signed, out_path.to_string()))
            })() {
                Ok(v) => v,
                Err(e) => {
                    eprintln!("INCONCLUSIVE: {e}");
                    return ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8);
                }
            };
            match serde_json::to_string_pretty(&signed.0)
                .map_err(|e| e.to_string())
                .and_then(|s| std::fs::write(&signed.1, s).map_err(|e| e.to_string()))
            {
                Ok(()) => {
                    println!("signed: key_id={} out={}", signed.0.payload.key_id, signed.1);
                    ExitCode::from(0)
                }
                Err(e) => {
                    eprintln!("INCONCLUSIVE: failed writing signed receipt: {e}");
                    ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8)
                }
            }
        }
        "check" => run_check(&flags),
        "bench" => run_bench(&flags),
        "replay" => {
            eprintln!("INCONCLUSIVE: replay CLI wiring pending (run Go shim cmd/refinement_replay)");
            ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8)
        }
        _ => {
            eprintln!("usage: refinement-gate <keygen|sign-receipt|verify-receipt|check|replay|bench> [flags]");
            ExitCode::from(verdict_exit_code(Verdict::Inconclusive) as u8)
        }
    }
}
