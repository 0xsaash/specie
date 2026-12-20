# The coverage latch is re-seeded at restart for the whole recovered active chain and never cleared on disconnect, so reconnected blocks pass the gate without any aggregate verifying under the current key

**Severity**: Info
**Impact**: After a restart, every block of the recovered active chain passes the coverage gate again through `m_coverage_latched` when it is disconnected and later reconnected. No aggregate is re-verified, and the verifier key may have changed across the restart (for example the pending fold-VK rebake). No false aggregate is accepted, and no block that never passed a gate is activated, so this is a verification gap: a restored coverage status that the node has not re-established in this process.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chainstate_manager.cpp:699-716` (`SeedCandidatesAfterRecovery`), `:739-744` (`PassesCoverageGate`), `:810` (`ConnectTip` latch insert), `:827-855` (`DisconnectTip`, no latch erase); `node/src/node/node_context.cpp:662` (`Startup` calls the seed), `:783-800` (cursor restore that does re-verify, for contrast), `:3979-3985` (`SetAggregateVerifier` clears `m_agg_verified_ancestors` but not the latch or cursors)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` l.157-161 (Verdict input coverage / Coverage same-branch predicate / Persisted aggregate re-verification / No unverified fallback)
**Violates security property:** `security-properties.md#verifier-input-handling-and-node-acceptance/node-acceptance-gating-on-verified-aggregates/no-unverified-fallback` (the "latch" path named in l.161). Related: `.../persisted-aggregate-re-verification` (l.160) and `.../crash-consistent-restart-reconciliation` (l.166, "restores no validity, coverage or verdict status that it has not re-established")
**In scope of audit?** Yes, as a verification gap at Info. The fold-VK/profile mismatch with the recursion-profile raise (23/59/62) is known and pending (operator). It is used here only as an example of a key change across restarts and is not re-reported.

## Description

`ChainstateManager::PassesCoverageGate` is the only coverage check used by `ConnectTip`, `TryAddBlockIndexCandidate` and `FindMostWorkCandidate`:

```cpp
// node/src/chainstate/chainstate_manager.cpp:739-744
bool ChainstateManager::PassesCoverageGate(const ::CBlockIndex& pindex) const {
  AssertLockHeld(::cs_main);
  if (!coverage_gate_) return true;
  if (m_coverage_latched.count(&pindex) != 0) return true;
  return coverage_gate_(pindex);
}
```

A block in `m_coverage_latched` skips the live gate (`AggproofVerdict`) completely. The set is filled in two places:

1. `ConnectTip` inserts every block it connects (`chainstate_manager.cpp:810`), after the live gate passed in the same process.
2. `SeedCandidatesAfterRecovery` inserts **every** block of the recovered active chain at startup (`chainstate_manager.cpp:699-707`):

```cpp
void ChainstateManager::SeedCandidatesAfterRecovery() {
  AssertLockHeld(::cs_main);
  active_tip_candidates_.Clear();
  m_coverage_latched.clear();
  const ::CChain& active = block_manager_.ActiveChain();
  for (int h = 0; h <= active.Height(); ++h) {
    const ::CBlockIndex* b = active[h];
    if (b && !IdxFailed(b)) m_coverage_latched.insert(b);
  }
  ...
```

`DisconnectTip` never erases from the set, and neither do `InvalidateBlock`, `ReconsiderBlock` or `SetAggregateVerifier`. So a latched block keeps passing the gate for the rest of the process lifetime, whatever happens to the aggregates or the verifier.

Within one process the latch is sound. A block enters it only after `coverage_gate_` returned covered, and coverage is a fact about the block's own ancestry: there is a verified aggregate for an ancestor within `AGG_LAG`, or for the block itself or a descendant. That fact does not change on a reorg. `m_agg_verified_ancestors` is keyed by `CBlockIndex*`, whose header, height, `nChainWork` and genesis are immutable, and the verifier is not swapped at runtime on production paths (`SetOwnedAggregateVerifier` is called only in `init.cpp:499/503`, before `Startup`).

The restart seed is different. It restores a coverage status established by a **previous** process, under that process's verifier and key, and does not re-establish it. Contrast the aggregate cursor, which `Startup` restores only after re-verifying the stored bytes (`node_context.cpp:783-800`, "restored agg_active from disk ... (verified)"), as `PROOF-HANDLING-SPEC.md` §1 Persistence requires: "A cursor restored from disk MUST be verified before it is trusted, because the gate consults the cursor without re-checking." The latch is consulted by the same gate without re-checking, yet it is not verified.

The node specs disagree on whether this is allowed:

- `CSM-STATE-MACHINE.md` §1b specifies the seed: "`m_coverage_latched` | in-memory, session-scoped: populated on `ConnectTip` and seeded from the recovered active chain in `SeedCandidatesAfterRecovery`".
- `PROOF-HANDLING-SPEC.md` R9: "Gate outcomes MUST NOT be memoized per block."
- `security-properties.md` l.166 requires that startup "restores no validity, coverage or verdict status that it has not re-established".

## Attack Scenario and Steps

There is no false-aggregate acceptance. The concrete sequence where the latch replaces verification is:

1. A node runs with fold key K1 and its active chain C reaches height T. Every block of C connected under the live gate with K1-verified coverage.
2. The operator upgrades to a build pinning key K2 (for example after the pending rebake) and restarts. Stored aggregates verified under K1 no longer verify. The cursor restore at `node_context.cpp:783-800` therefore finds nothing and leaves `m_agg_active` null. `SeedCandidatesAfterRecovery` still latches all of `C[0..T]`.
3. A miner with real proof of work publishes a branch B that forks from C at height f < T, with more work than C, and supplies a K2-verified aggregate on B. The node reorganises to B and disconnects `C[f+1..T]`. Their latch entries remain.
4. B's tip then fails native validation at connect (`INVALID_RETRY`), or the operator invalidates it. `C`'s old tip is again the best candidate (`TrySwitchToNewTip` re-added it via the ungated `AddTipCandidate`). `FindMostWorkCandidate` and `ConnectTip` call `PassesCoverageGate` for `C[f+1..T]`, and each block passes through the latch. No aggregate verifies under K2 for any of them.

The result: blocks above the lag floor activate with no coverage verifiable under the node's current pinned key. They are blocks the node had already accepted under K1, so this restores a previous decision rather than admitting a new false one. A dishonest prover gains nothing it did not already have under K1.

**Attack Requirements and Assumptions:**
- A verifier-key change across a restart (operator action), plus a reorg away from and back onto the recovered chain. A miner can drive the reorg, but cannot cause the key change.
- Even without a key change, the seed trusts that the previous process's gate was sound. This includes any earlier software version whose gate had a bug. Nothing on disk records which verifier established the coverage.

## Impact on Users

None directly. The node keeps following a chain it had already accepted. The cost is in assurance: the "no unverified fallback" sub-property and the restart-reconciliation sub-property (l.166) both hold only on the undocumented assumption that every prior process ran a sound, enforcing gate under the same key. One node spec (PHS R9) forbids per-block memoization of gate outcomes, while another (CSM §1b) requires this one.

## Technical Details / Code Analysis

- Gate installation: `node_context.cpp:553-561` installs `coverage_gate_` as `AggCovered(AggproofVerdict(&index, true))` when `m_aggproof_enforce`. The latch short-circuits this in `PassesCoverageGate`.
- Restart order in `NodeContext::Startup`: `SeedCandidatesAfterRecovery()` (line 662), then the cursor restore with re-verification (783-800), then `ActivateBestChain` (838). The latch is in place before any verification happens in this process.
- `DisconnectTip` (`chainstate_manager.cpp:827-855`) restores state and sets the active tip to the parent, but does not touch `m_coverage_latched`.
- `SetAggregateVerifier` (`node_context.cpp:3979-3985`) clears `m_agg_verified_ancestors` when the verifier changes, which shows the authors treat verifier change as invalidating cached verdicts. It does not clear `m_coverage_latched` or the cursors `m_agg_active` / `m_agg_acquiring`. That is harmless today only because no production path swaps the verifier after `Startup`.
- The tip pointer that defines the recovered active chain is advanced only by `BlockCommit` → `BlockDB::CommitConnect` inside `ConnectTip`'s `OnConnect`, after the gate (`chainstate/block_commit.cpp:262-266`). Recovery (`state_recovery.cpp:RecoverCoinState`) reconciles the coin state to that pointer and never advances it. So the seeded set is exactly what passed some earlier process's gate. This is why the issue is Info and not higher.

## Reproduction

None (no compiler in this container). Suggested test: in `csm_coverage_gate_tests`, or a NodeContext-level test using the mock verifier on regtest:
1. Build a chain C to height T > AGG_LAG+2 with mock-verified coverage. Persist and restart with a mock verifier that returns `rc=4` for every aggregate (simulating a key change).
2. Assert that `m_agg_active` is null after startup, and that `PassesCoverageGate(C[T])` is still true.
3. Submit a more-work fork from C[f] with an aggregate the new mock accepts. Let the node reorg, then mark the fork tip invalid, and observe C[f+1..T] reconnect with no `Verify` call recorded by the mock for any of them.

## Recommendations

- Do not seed `m_coverage_latched` from the recovered chain. Let blocks already on the active chain stay active (they are not re-gated unless disconnected). When one is reconnected after a disconnect, run the live gate. The latch exists so that a mid-reorg verifier outage cannot strand the node below its prior tip (CSM invariant 2), and in-process `ConnectTip` latching still provides that.
- Alternatively, keep the seed but scope it to the verifier: persist the fold VK digest next to the tip pointer and clear the latch when it differs at startup. Clear the latch (and `m_agg_active` / `m_agg_acquiring`) in `SetAggregateVerifier`.
- Reconcile `PROOF-HANDLING-SPEC.md` R9 and `CSM-STATE-MACHINE.md` §1b, stating explicitly whether a positive per-block coverage memo may outlive the process that established it.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
