use crate::contract::{EngineKind, RefinementResult, TrustLevel, Verdict, Witness};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Finite observable transition system exported by TLC (`-workers 1`) or fixture tests.
/// All bounds and saturation status are mandatory (§4bis invariant 6).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObservableGraph {
    pub name: String,
    pub initial: String,
    /// Directed transitions: (source_state, observable_event, target_state).
    pub transitions: Vec<(String, String, String)>,
    /// Protected safety property evaluation per reachable state (true = safe).
    pub safe_states: BTreeMap<String, bool>,
    /// Mandatory completeness flag: if true, exploration saturated -> INCONCLUSIVE (fail-closed).
    pub saturated: bool,
    pub bounds_hash: String,
}

impl ObservableGraph {
    fn adj(&self) -> BTreeMap<&str, BTreeMap<&str, BTreeSet<&str>>> {
        let mut map: BTreeMap<&str, BTreeMap<&str, BTreeSet<&str>>> = BTreeMap::new();
        for (src, ev, dst) in &self.transitions {
            map.entry(src.as_str())
                .or_default()
                .entry(ev.as_str())
                .or_default()
                .insert(dst.as_str());
        }
        map
    }

    fn alphabet(&self) -> BTreeSet<&str> {
        self.transitions.iter().map(|(_, ev, _)| ev.as_str()).collect()
    }
}

/// Find a shortest observable event trace accepted by `lhs` but rejected by `rhs`.
/// When `safe_only` is true, only explores transitions whose source and destination states
/// are marked safe (`safe_states == Some(true)`), so removing an unsafe trace is allowed as hardening.
pub fn find_shortest_missing_trace_filtered(
    lhs: &ObservableGraph,
    rhs: &ObservableGraph,
    max_states: usize,
    safe_only: bool,
) -> Result<Option<Vec<String>>, &'static str> {
    let lhs_adj = lhs.adj();
    let rhs_adj = rhs.adj();

    if safe_only {
        match lhs.safe_states.get(lhs.initial.as_str()).copied() {
            Some(true) => {}
            Some(false) => return Ok(None),
            None => return Err("missing safe_states label for initial state"),
        }
    }

    let mut events: BTreeSet<&str> = lhs.alphabet();
    events.extend(rhs.alphabet());

    let mut start_rhs = BTreeSet::new();
    start_rhs.insert(rhs.initial.as_str());

    let start_key = (lhs.initial.as_str(), start_rhs);
    let mut visited = BTreeSet::new();
    visited.insert(start_key.clone());

    let mut queue: VecDeque<((&str, BTreeSet<&str>), Vec<String>)> = VecDeque::new();
    queue.push_back((start_key, Vec::new()));

    while let Some(((l_state, r_states), trace)) = queue.pop_front() {
        if let Some(l_events) = lhs_adj.get(l_state) {
            for &ev in &events {
                let Some(l_nexts) = l_events.get(ev) else {
                    continue;
                };
                let mut safe_l_nexts: Vec<&str> = Vec::new();
                for &ln in l_nexts {
                    if !safe_only {
                        safe_l_nexts.push(ln);
                    } else {
                        match lhs.safe_states.get(ln).copied() {
                            Some(true) => safe_l_nexts.push(ln),
                            Some(false) => continue,
                            None => return Err("missing safe_states label for reachable state"),
                        }
                    }
                }
                if safe_l_nexts.is_empty() {
                    continue;
                }
                let mut r_nexts = BTreeSet::new();
                for &rs in &r_states {
                    if let Some(revs) = rhs_adj.get(rs) {
                        if let Some(targets) = revs.get(ev) {
                            for &t in targets {
                                r_nexts.insert(t);
                            }
                        }
                    }
                }
                if r_nexts.is_empty() {
                    let mut witness = trace.clone();
                    witness.push(ev.to_string());
                    return Ok(Some(witness));
                }
                for ln in safe_l_nexts {
                    let next_key = (ln, r_nexts.clone());
                    if !visited.contains(&next_key) {
                        if visited.len() >= max_states {
                            return Err("product exploration limit exceeded");
                        }
                        visited.insert(next_key.clone());
                        let mut next_trace = trace.clone();
                        next_trace.push(ev.to_string());
                        queue.push_back((next_key, next_trace));
                    }
                }
            }
        }
    }
    Ok(None)
}

pub fn find_shortest_missing_trace(
    lhs: &ObservableGraph,
    rhs: &ObservableGraph,
    max_states: usize,
) -> Result<Option<Vec<String>>, &'static str> {
    find_shortest_missing_trace_filtered(lhs, rhs, max_states, false)
}

/// Ensure every reachable state in `graph` carries an explicit `safe_states` label
/// (even states reachable only after an unsafe state).
fn check_all_reachable_labeled(graph: &ObservableGraph, max_states: usize) -> Result<(), String> {
    let adj = graph.adj();
    let mut visited = BTreeSet::new();
    visited.insert(graph.initial.as_str());
    let mut q = VecDeque::new();
    q.push_back(graph.initial.as_str());
    while let Some(s) = q.pop_front() {
        if !graph.safe_states.contains_key(s) {
            return Err(format!("missing {} safe_states entry for `{s}`", graph.name));
        }
        if let Some(evs) = adj.get(s) {
            for targets in evs.values() {
                for &nxt in targets {
                    if !visited.contains(nxt) {
                        if visited.len() >= max_states {
                            return Err("reachability exploration limit exceeded".to_string());
                        }
                        visited.insert(nxt);
                        q.push_back(nxt);
                    }
                }
            }
        }
    }
    Ok(())
}

/// Check trace-level property non-weakening over determinized subset pairs `(base_states, head_states)`
/// reached by the **same observable trace**:
/// - Reflexive on ANY NFA (when `base == head`, `base_states == head_states` always).
/// - Immune to internal state renaming.
/// - Blocks iff head declares a trace universally safe while base has an unsafe branch on that trace.
fn check_synchronized_properties(
    base: &ObservableGraph,
    head: &ObservableGraph,
    max_states: usize,
) -> Result<Option<(Vec<String>, String, String)>, String> {
    check_all_reachable_labeled(base, max_states)?;
    check_all_reachable_labeled(head, max_states)?;

    let base_adj = base.adj();
    let head_adj = head.adj();
    let mut start_b = BTreeSet::new();
    start_b.insert(base.initial.as_str());
    let mut start_h = BTreeSet::new();
    start_h.insert(head.initial.as_str());

    let start = (start_b, start_h);
    let mut visited = BTreeSet::new();
    visited.insert(start.clone());
    let mut queue = VecDeque::new();
    queue.push_back((start, Vec::<String>::new()));

    while let Some(((b_set, h_set), trace)) = queue.pop_front() {
        let base_all_safe = b_set.iter().all(|s| base.safe_states.get(*s).copied().unwrap_or(false));
        let head_all_safe = h_set.iter().all(|s| head.safe_states.get(*s).copied().unwrap_or(false));
        if base_all_safe != head_all_safe {
            let b_desc = b_set.iter().copied().collect::<Vec<_>>().join("|");
            let h_desc = h_set.iter().copied().collect::<Vec<_>>().join("|");
            return Ok(Some((trace, b_desc, h_desc)));
        }

        let mut events: BTreeSet<&str> = BTreeSet::new();
        for &bs in &b_set {
            if let Some(evs) = base_adj.get(bs) {
                events.extend(evs.keys().copied());
            }
        }
        for &ev in &events {
            let mut next_b = BTreeSet::new();
            for &bs in &b_set {
                if let Some(evs) = base_adj.get(bs) {
                    if let Some(targets) = evs.get(ev) {
                        next_b.extend(targets.iter().copied());
                    }
                }
            }
            let mut next_h = BTreeSet::new();
            for &hs in &h_set {
                if let Some(evs) = head_adj.get(hs) {
                    if let Some(targets) = evs.get(ev) {
                        next_h.extend(targets.iter().copied());
                    }
                }
            }
            if next_b.is_empty() || next_h.is_empty() {
                continue;
            }
            let pair = (next_b, next_h);
            if !visited.contains(&pair) {
                if visited.len() >= max_states {
                    return Err("property product exploration limit exceeded".to_string());
                }
                visited.insert(pair.clone());
                let mut next_trace = trace.clone();
                next_trace.push(ev.to_string());
                queue.push_back((pair, next_trace));
            }
        }
    }
    Ok(None)
}

/// Compare `base` and `head` observable graphs under strict §4bis invariant 6:
/// 1. Reject saturation or mismatched bounds (`INCONCLUSIVE`, fail-closed).
/// 2. Check safety refinement `T_head ⊆ T_base`.
/// 3. Check coverage preservation `T_base ⊆ T_head`.
/// 4. Check synchronized property non-weakening (immune to state renaming; missing labels fail closed).
pub fn compare_models(
    base: &ObservableGraph,
    head: &ObservableGraph,
    trust_level: TrustLevel,
    max_product_states: usize,
) -> RefinementResult {
    let mut engine_versions = BTreeMap::new();
    engine_versions.insert("refinement-gate".to_string(), env!("CARGO_PKG_VERSION").to_string());
    engine_versions.insert("engine-a".to_string(), "bounded-nfa-bfs-v2".to_string());

    if base.bounds_hash != head.bounds_hash {
        return RefinementResult {
            engine: EngineKind::TlaTlc,
            verdict: Verdict::Inconclusive,
            trust_level,
            reason: "bounds_hash mismatch between base and head (fail-closed)".to_string(),
            witness: None,
            engine_versions,
            bounds_hash: base.bounds_hash.clone(),
        };
    }

    if base.saturated || head.saturated {
        return RefinementResult {
            engine: EngineKind::TlaTlc,
            verdict: Verdict::Inconclusive,
            trust_level,
            reason: "model exploration saturated before completion (fail-closed)".to_string(),
            witness: None,
            engine_versions,
            bounds_hash: base.bounds_hash.clone(),
        };
    }

    // Check 1: Safety refinement (no new illegal observable traces in head).
    match find_shortest_missing_trace(head, base, max_product_states) {
        Err(msg) => {
            return RefinementResult {
                engine: EngineKind::TlaTlc,
                verdict: Verdict::Inconclusive,
                trust_level,
                reason: format!("safety inclusion inconclusive: {msg}"),
                witness: None,
                engine_versions,
                bounds_hash: base.bounds_hash.clone(),
            };
        }
        Ok(Some(extra_trace)) => {
            return RefinementResult {
                engine: EngineKind::TlaTlc,
                verdict: Verdict::Block,
                trust_level,
                reason: "safety regression: head permits observable trace forbidden by base"
                    .to_string(),
                witness: Some(Witness {
                    kind: "illegal_trace".to_string(),
                    summary: extra_trace.join(" -> "),
                    payload: json!({ "events": extra_trace }),
                    replayed: false,
                }),
                engine_versions,
                bounds_hash: base.bounds_hash.clone(),
            };
        }
        Ok(None) => {}
    }

    // Check 2: Safe-coverage preservation (deleting unsafe traces is allowed as hardening).
    match find_shortest_missing_trace_filtered(base, head, max_product_states, true) {
        Err(msg) => {
            return RefinementResult {
                engine: EngineKind::TlaTlc,
                verdict: Verdict::Inconclusive,
                trust_level,
                reason: format!("coverage inclusion inconclusive: {msg}"),
                witness: None,
                engine_versions,
                bounds_hash: base.bounds_hash.clone(),
            };
        }
        Ok(Some(missing_trace)) => {
            return RefinementResult {
                engine: EngineKind::TlaTlc,
                verdict: Verdict::Block,
                trust_level,
                reason: "coverage regression: head dropped observable behavior present in base"
                    .to_string(),
                witness: Some(Witness {
                    kind: "missing_trace".to_string(),
                    summary: missing_trace.join(" -> "),
                    payload: json!({ "events": missing_trace }),
                    replayed: false,
                }),
                engine_versions,
                bounds_hash: base.bounds_hash.clone(),
            };
        }
        Ok(None) => {}
    }

    // Check 3: Synchronized property non-weakening (immune to state renaming).
    match check_synchronized_properties(base, head, max_product_states) {
        Err(msg) => {
            return RefinementResult {
                engine: EngineKind::TlaTlc,
                verdict: Verdict::Inconclusive,
                trust_level,
                reason: format!("property check inconclusive: {msg}"),
                witness: None,
                engine_versions,
                bounds_hash: base.bounds_hash.clone(),
            };
        }
        Ok(Some((trace, b_state, h_state))) => {
            return RefinementResult {
                engine: EngineKind::TlaTlc,
                verdict: Verdict::Block,
                trust_level,
                reason: format!(
                    "property weakening along trace [{}]: base `{b_state}`=false, head `{h_state}`=true",
                    trace.join(" -> ")
                ),
                witness: Some(Witness {
                    kind: "weakened_property".to_string(),
                    summary: format!("base={b_state}(false), head={h_state}(true)"),
                    payload: json!({
                        "events": trace,
                        "base_state": b_state,
                        "head_state": h_state,
                        "base_safe": false,
                        "head_safe": true
                    }),
                    replayed: false,
                }),
                engine_versions,
                bounds_hash: base.bounds_hash.clone(),
            };
        }
        Ok(None) => {}
    }

    RefinementResult {
        engine: EngineKind::TlaTlc,
        verdict: Verdict::Allow,
        trust_level,
        reason: "bidirectional bounded refinement and synchronized property preservation verified"
            .to_string(),
        witness: None,
        engine_versions,
        bounds_hash: base.bounds_hash.clone(),
    }
}
