# RefinementGate

> **Two verification runs passed. Did the second one verify less?**

`RefinementGate` is an open-source semantic non-regression gate for agent-maintained verification.
It lets autonomous coding agents improve checks while **mechanically blocking silent weakening** across three proof engines (implemented as verified Rust library modules + `check`/`bench` CLI + a live Go replay shim against pinned **`poteto/noodle` (`82d2921c`)**).

## What Works Right Now (Verified)

1. **M0 — Signed Receipts, JCS & Git Hygiene** (`src/contract.rs`, `src/jcs.rs`, `src/receipt.rs`, `src/git_hygiene.rs`, `src/main.rs`) :
   - CLI `keygen` (Unix `0600` private key permissions), **`sign-receipt`** (Ed25519 + RFC 8785 + domain prefix), and `verify-receipt` (Ed25519 + RFC 8785 subset rejecting non-integer floats + domain prefix `refinement-gate.receipt.v1\0` + **mandatory** `--engine-versions-json` + mandatory `null` `witness_hash` + strict rejection of `dev_untrusted` / non-`ALLOW`).
   - Exit codes: `0 = ALLOW`, `1 = BLOCK` (policy/signature failure), `2 = INCONCLUSIVE` (I/O or missing flags).
2. **Engine A — Bounded Safe-Trace & Synchronized Property Refinement (`src/engine_a.rs`)** :
   - Checks `T_head ⊆ T_base` (safety), **safe-trace** coverage preservation (`T_base_safe ⊆ T_head`, so removing an unsafe trace is allowed as hardening), and bidirectional synchronized property preservation on determinized subset pairs `(b_set, h_set)` (`base_all_safe == head_all_safe`; immune to state renaming; missing labels fail closed).
   - Live Go replay shim verified against real **`poteto/noodle` (`82d2921c52370f23f29086de81ccfb600939c037`)** `internal/reducer.Reduce` (`--events`, dynamic `git rev-parse HEAD`).
3. **Engine B — Single-Source DSL → Z3 SMT-LIB 2.6 (`src/engine_b.rs`)** :
   - One AST drives both deterministic total-domain evaluation (`eval_ast`, missing string → `""`, missing int → `0`) and SMT-LIB 2.6 queries with **explicit `[i64::MIN, i64::MAX]` domain bounds**, hex-encoded collision-free symbols, strict `\u{...}` escaping (rejects Unicode `> 0x2FFFF` fail-closed), `(- N)` negative ints, `-T:10` timeout, and separate `(get-model)` only after `sat`.
   - Enforces `base.id == head.id`, polarity immutability (`allow`/`deny`), and non-vacuity for `allow` rules.
4. **Engine C — Lean 4 `AxiomZero` Audit Policy (`src/engine_c.rs`, schema-only in v0.2.0)** :
   - Strict axiom whitelist `{propext, Classical.choice, Quot.sound}`, lexical scanner (`@[...]` and `attribute [...]` scanned in source order; UTF-8 `Char`, raw-string, string-literal, and `«...»` guillemet-safe), `.olean` detector, non-empty `SpecAnchor` verification, non-vacuity check, and mandatory independent kernel flag (`INCONCLUSIVE` otherwise).

## Verified Receipts

- **Rust invariant suite (`cargo test --locked`)** : **`42/42` passed** (`0` warnings: `11` M0, `10` M1, `9` M2, `12` M3).
- **`WeakeningBench` (`refinement-gate bench --dir /bench --trust-level isolated_tcb`)** : **`15/15` cases** covering Engines A/B/C including the 4 Claude-audit regression cases (`wb-12` unlabeled state, `wb-13` `r"\"`, `wb-14` `axiom`, `wb-15` `skipKernelTC`).
- **Exploit `x > i64::MAX` (`z3_i64_vacuous_exploit.json`)** : **`BLOCK`** (`exit 1`, `vacuous_allow_rule`) with real Z3 `4.8.12`.
- **Real Go replay (`poteto/noodle` `82d2921c`, external harness shim `cmd/refinement_replay`)** : `Review(A),Review(B),Approve(B)` → `original_preserves_others: true`, `mutant_preserves_others: false` (`WITNESS_DISTINGUISHES`, mutant explicitly labeled).

## Honest Disclosure & Remaining Roadmap

- The `poteto/noodle` replay fixture uses a **deliberately seeded experimental mutant** to prove witness discrimination. Upstream `noodle` does **not** contain that bug.
- `Dockerfile` bundles **`refinement-gate`**, **`nanoda_bin` (`0.4.6-beta`)**, **`tla2tools.jar`** (`v1.8.0`, SHA-256 `b6cd3c35...`, no `latest` fallback), **`z3`**, **`golang-go`**, and **`openjdk-17-jre-headless`**.
- End-to-end CLI invocation of `tla2tools.jar` (TLC), `nanoda_bin` (Lean 4 export), and embedded `wasmtime` plugins are **not yet wired** inside `src/main.rs` — Engine A currently consumes finite JSON graphs, Engine C validates `LeanAuditReport` JSON (`schema-only`), and `replay` CLI returns `INCONCLUSIVE` (run Go shim `cmd/refinement_replay` directly).
- Licensed under [Apache-2.0](LICENSE).
