# The coverage gate adopts aggregates against the intermediate tip of an in-progress reorg, so a reorg that fails and returns leaves the coverage cursor changed

**Severity**: Low
**Impact**: A reorg attempt that fails partway and returns to the original tip can still replace the node's newest active aggregate (`m_agg_active`) with a lower aggregate, or with one on the abandoned branch. The tip never changed, but the coverage derived from recorded aggregates now depends on that failed attempt. A node that was catching up behind a descendant aggregate then withholds its next blocks as uncovered until a peer relays a new aggregate, so it lags peers that did not see the failed attempt.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp`: `SetCoverageGate` lambda (553-561), `NoteAggregateAdopted` (4088-4114), `AggproofVerdict` store scan (4237-4270), `UpdateForReorg` cursor re-derivation (5113-5125), `SubmitBlock` post-activation hook (2969-2971). `node/src/chainstate/chainstate_manager.cpp`: `PassesCoverageGate` (739-744), `ConnectTip` gate call (773), `TrySwitchToNewTip` (633-672, old-tip candidate at 653), `ActivateBestChain` tip-changed notification (455-461), `FindMostWorkCandidate` gate call (1302).
**Found by agent:** sub-property-auditor, batch = security-properties.md#commit-path-serialization-and-consistent-snapshots (children: background-results-bound-to-their-tip, stable-references-in-off-lock-work, no-reentrant-mutation-from-callbacks, no-observation-of-intermediate-state)
**Violates security property:** `security-properties.md#commit-path-serialization/no-observation-of-intermediate-state`. The gate runs as a callback under the chain lock during connect and mutates coverage state, so `#commit-path-serialization/no-reentrant-mutation-from-callbacks` is also affected. The consequence lands on `#coverage-cursors-and-aggregate-storage` (store-derived, branch-current coverage).
**In scope of audit?** Yes. The main property names "the coverage cursors and stored aggregates" and "received aggregates and the coverage derived from them" as derived state. That state must be "a deterministic function of the active chain and those records" and "must not depend on unrecorded arrival timing".

## Description
The chainstate manager calls the coverage gate from inside `ActivateBestChain` while it holds `cs_main`:
- in `ConnectTip`, for every block it is about to connect (chainstate_manager.cpp:773);
- in `FindMostWorkCandidate` (1302);
- in `TryAddBlockIndexCandidate` (879).

The gate is a NodeContext lambda (`SetCoverageGate`, node_context.cpp:553-561) that calls `AggproofVerdict(&index, true)`. That function has side effects. When the RAM pointers do not cover the block, its store scan finds a verified (or newly verified) stored aggregate for an ancestor `cand` and calls `NoteAggregateAdopted(cand)` (4254, 4266). It also erases stored aggregates it judges provably bad.

`NoteAggregateAdopted` decides what to do by comparing against `m_chainstate->ActiveTip()` (4093). Inside a multi-block reorg, that tip is an intermediate block: `DisconnectToFork` has already moved the tip to the fork, and `ConnectFromFork` has connected only a prefix of the new branch. The replacement rule is:

```cpp
// node/src/node/node_context.cpp:4093-4101
  const ::CBlockIndex* tip = m_chainstate ? m_chainstate->ActiveTip() : nullptr;

  if (OnSameBranch(A, tip)) {
    if (!m_agg_active || !OnSameBranch(m_agg_active, tip) || A->nHeight > m_agg_active->nHeight) {
      m_agg_active = A;
      RefreshAggEpisode();
      return true;
    }
    return false;
  }
```

When the second or a later new-branch block is gated, the old branch's `m_agg_active` is no longer on the same branch as the intermediate tip. Any `cand` that is an ancestor of that tip then **replaces** `m_agg_active`, even if `cand` is lower. Nothing records the old pointer, either in `m_agg_acquiring` or in a durable record.

If the reorg then fails, `ActivateBestChain` goes back to the original tip:
- An invalid new-branch block gives `INVALID_RETRY`, an uncovered one gives `COVERAGE_STALLED_RETRY`, and a body mismatch gives `RECONSTRUCT_RETRY`.
- The old tip was re-added as a candidate at 653, so the loop chooses it again.
- The old-branch blocks reconnect without consulting the gate, because they are in `m_coverage_latched` (742).

The final tip equals the entry tip. So `ActivateBestChain` emits no `UpdatedBlockTip` (457). Every caller guards `UpdateForReorg` with `new_tip != old_tip` (for example 2969). The cursor re-derivation in `UpdateForReorg` (5113-5125) therefore never runs. The node ends on its original tip, with `m_agg_active` pointing at `cand`, which is lower or off-branch, instead of its previous newest aggregate.

The node's specification forbids exactly this. PROOF-HANDLING-SPEC §1 (spec-statements `#ph-cursor-monotonicity`):

> "**Cursor monotonicity.** `agg_active` is replaced only by a verified aggregate of strictly greater height on the active chain, or by a successful `ACQUIRING` aggregate at a switch. It never regresses otherwise."

Here `agg_active` is replaced by a lower aggregate, judged "on the active chain" against a tip that is never the result of a completed switch.

## Attack Scenario and Steps
1. A node is catching up on branch X with tip `T_X`. It has adopted a verified aggregate `A_X` for a header-known X block **above** `T_X`, so `m_agg_active = A_X`, which descends from the tip. Blocks `T_X+1 .. A_X` are covered only through this pointer, because the gate's store scan looks at ancestors only (see the existing issue `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart`).
2. A miner with real PoW publishes a short branch Y that forks from X at `F < T_X`. It has more work than `T_X` (but less than X's headers), and its bodies arrive before X's next bodies. Y's block `Y_k` (k ≥ 3) is invalid, or has no coverage yet.
3. Activation chooses Y. It disconnects to `F` and connects `Y_1`. When `Y_2` is gated, `CoverageForBranch(Y_2)` is below `floor_h`: `A_X` is not on Y's branch, and nothing is being acquired for Y. The store scan finds a verified stored aggregate `cand` at a shared ancestor in `[Y_2.h-6, F]`, or a Y ancestor whose aggregate is stored from an earlier time Y was active. `NoteAggregateAdopted(cand)` runs with tip `Y_1`. `OnSameBranch(A_X, Y_1)` is false, so `m_agg_active = cand`.
4. `Y_k` fails. The loop returns to `T_X` and reconnects the old blocks through the latch. No tip change is reported, and `UpdateForReorg` does not run.
5. Now `m_agg_active = cand` (at most `F`, or on Y). When `T_X+1` arrives, the gate's `CoverageForBranch` gives at most `F < (T_X+1) - 6` in the descendant case, and the ancestor scan cannot see `A_X`. The block is withheld (`ABORT_UNCOVERED` → `m_coverage_pending`).
6. The node stays below `A_X` until it adopts a new aggregate on X. That happens when a peer relays a newer aggregate, or re-offers `A_X` (`VerifyStoreAggImpl` re-adopt path, 4518-4565). A restart does not help: the startup walk only looks downward from the tip (existing issue above).

**Attack Requirements and Assumptions:**
- The attacker is a miner with real PoW who can publish a short competing branch with more work than the victim's tip. The branch must contain an invalid or not-yet-covered block, so it costs real work that is then wasted.
- The victim must hold a descendant aggregate above its tip, which is normal while it catches up. A verified aggregate must be stored for an ancestor within `AGG_LAG` of the second new-branch block. This is likely, because aggregates are stored for almost every block.
- The effect heals at the next adoption of a newer X aggregate, so it is a transient divergence.

## Impact on Users
For a while, the victim node's coverage, and so which blocks it will connect, differs from that of a node that never saw the failed reorg attempt, although both have the same active chain and the same stored aggregates. The victim lags the network (a temporary local chain split) until a new aggregate arrives. No invalid block is connected and no valid block is marked invalid.

## Technical Details / Code Analysis
Gate wiring (the callback runs under the chain lock during connect):

```cpp
// node/src/node/node_context.cpp:553-561
  m_chainstate->SetCoverageGate([this](const ::CBlockIndex& index) NO_THREAD_SAFETY_ANALYSIS {
    if (!m_aggproof_enforce)
      return true;
    const AggVerdict v = AggproofVerdict(&index, true);
    const bool covered = AggCovered(v);
    if (!covered && ClassifyAggCoverage(v) == AggCoverage::TransientUnavailable)
      ArmCoverageRetry();
    return covered;
  });
```

Store scan with adoption side effects:

```cpp
// node/src/node/node_context.cpp:4237-4268
  if (CoverageForBranch(block) >= floor_h) {
    ...
    return v;
  }
  ...
  const ::CBlockIndex* active_tip = m_chainstate ? m_chainstate->ActiveTip() : nullptr;
  for (int64_t h = N - 1; h >= floor_h; --h) {
    const ::CBlockIndex* cand = block->GetAncestor(static_cast<int>(h));
    ...
    if (m_agg_verified_ancestors.count(cand) && m_agg_store && m_agg_store->Has(cand->GetBlockHash())) {
      if (OnSameBranch(cand, active_tip))
        NoteAggregateAdopted(cand);
      ...
    }
    ...
    const int32_t rc = VerifyAggregateForAncestor(cand, agg);
    if (rc == 0) {
      m_agg_verified_ancestors.insert(cand);
      if (OnSameBranch(cand, active_tip))
        NoteAggregateAdopted(cand);
```

`cand` is an ancestor of the block being connected, whose parent is the intermediate tip, so `OnSameBranch(cand, active_tip)` always holds in `ConnectTip`.

The gate runs before the tip moves, and the old branch's blocks bypass it on reconnect:

```cpp
// node/src/chainstate/chainstate_manager.cpp:739-744
bool ChainstateManager::PassesCoverageGate(const ::CBlockIndex& pindex) const {
  AssertLockHeld(::cs_main);
  if (!coverage_gate_) return true;
  if (m_coverage_latched.count(&pindex) != 0) return true;
  return coverage_gate_(pindex);
}
```

The old tip becomes a candidate again, and a reorg that fails returns to it:

```cpp
// node/src/chainstate/chainstate_manager.cpp:653-656
  if (is_reorg) AddTipCandidate(const_cast<::CBlockIndex*>(pindexOldTip));

  if (auto err = DisconnectToFork(pindexFork, events, is_initial_download)) return *err;
  if (auto err = ConnectFromFork(pindexFork, pindexMostWork, is_reorg, events, is_initial_download)) return *err;
```

When the tip ends where it started, no event fires and no re-derivation runs:

```cpp
// node/src/chainstate/chainstate_manager.cpp:455-461
  const ::CBlockIndex* const pindexBeforeTip = old_tip_override ? old_tip_override : pindexEntryTip;
  if (pindexNewTip && pindexNewTip != pindexBeforeTip) {
    ...
    pending_events.push_back(PendingNotification{NotifyType::UpdatedBlockTip, ...});
  }
```

```cpp
// node/src/node/node_context.cpp:2968-2971 (SubmitBlock; every activation caller has the same guard)
  const ::CBlockIndex* nt = m_chainstate->GetTip();
  if (nt && nt != old_tip) {
    UpdateForReorg(old_tip, nt);
  }
```

`UpdateForReorg`'s cursor block (5113-5125) also runs only when `disconnected_any` is set, and it does not restore a dropped descendant pointer.

## Reproduction
None (no compiler in this container). To confirm, write a node-level test on regtest with `-aggproof=1`, extending `csm_coverage_gate_tests` or `node_context_tests`:
1. Build branch X to `T_X`. Store and adopt a valid aggregate for an X header above `T_X` (`m_agg_active` above the tip), and store aggregates for X ancestors near the fork point `F`.
2. Submit a branch Y from `F` with more work than `T_X`, whose third block has an invalid state root.
3. After `SubmitBlock` returns with the tip at `T_X`, assert that `m_agg_active` still equals `A_X`. With the current code, it equals a block at or below `F`.
4. Submit body `T_X+1` and observe that it is withheld (`AggPending` / coverage-pending), whereas a control node without step 2 connects it.

A fault-injection variant: use `SetDriveMidHookForTest`-style hooks to call `NoteAggregateAdopted` assertions from the gate when `ActiveTip()` is not the activation's eventual tip.

## Recommendations
- Make the gate a pure predicate during activation. Compute coverage from `CoverageForBranch` and the store scan, but defer cursor adoption (`NoteAggregateAdopted`) and bad-aggregate erasure to a post-activation step (for example `UpdateForReorg`, or a queue drained after `ActivateBestChain` returns) that sees the final tip.
- Alternatively, have `NoteAggregateAdopted` never replace a valid `m_agg_active` with a lower aggregate unless the switch has completed. For example, move the displaced pointer to `m_agg_acquiring`, or keep it and let `CoverageForBranch` take the maximum, as the spec's monotonicity rule requires.
- Re-run the cursor re-derivation whenever any block was disconnected during activation, even if the final tip equals the entry tip.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
