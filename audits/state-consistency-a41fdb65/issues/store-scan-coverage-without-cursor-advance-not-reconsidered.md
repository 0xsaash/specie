# Coverage that becomes available only through the gate's store scan does not re-run ReconsiderCoverage, so withheld blocks stay parked

**Severity**: Info
**Impact**: A branch whose coverage is satisfied by a verified, stored aggregate that does not advance `m_agg_active` or `m_agg_acquiring` keeps its withheld blocks in `m_coverage_pending` until some unrelated advancing event re-runs `ReconsiderCoverage`. This is a transient fork-choice liveness delay, not a wrong tip.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`NoteAggregateAdopted` 4088-4114, `AggproofVerdict` store scan 4244-4290, `VerifyStoreAggImpl` 4545-4566 and 4595-4605); `node/src/chainstate/chainstate_manager.cpp` (`ReconsiderCoverage` 858-870)
**Found by agent:** sub-property-auditor, batch = security-properties.md#coverage-cursors-and-aggregate-storage (D) and #active-tip-and-best-header-selection (A)
**Violates security property:** `security-properties.md#active-tip-and-best-header-selection/mutators-re-activate`; also `#coverage-cursors-and-aggregate-storage/coverage-gate-consistency`
**In scope of audit?** Yes

## Description
Under `rule:aggproof` the gate (`AggproofVerdict`) admits a block B at height N on branch X when `CoverageForBranch(B) >= N-AGG_LAG`, or when the store holds a verified aggregate for an ancestor of B at a height in N-6..N-1. The second path is a scan of the store that reads and verifies stored bytes. A block refused by the gate is recorded in `m_coverage_pending` (or `m_coverage_stalled` mid-reorg) and is re-offered only by `ReconsiderCoverage()`.

The callers of `ReconsiderCoverage()` that respond to a new aggregate are in `VerifyStoreAggImpl` (4560-4562 and 4600-4602), and they run only when `NoteAggregateAdopted(A)` returns `advanced == true`. `NoteAggregateAdopted` returns false in these cases:
- A is on the tip's branch but not higher than `m_agg_active`.
- A is off the tip's branch, an acquisition target is locked (`m_agg_acquiring` on `BlockingBranchRef()`), and A is not on that target (4104-4106).
- A is off-branch and not higher than `m_agg_acquiring`.

In each case, the new verified aggregate has been written to the store and inserted into `m_agg_verified_ancestors`. The gate's store scan would now pass for blocks on A's branch, but no `ReconsiderCoverage()` runs. Those blocks stay out of `ActiveTipCandidates` until a later advancing adoption, a new block arrival on the same branch (via `TryAddBlockIndexCandidate`), or the coverage retry timer (`ArmCoverageRetry` / `RetryWithheldCoverageIfArmed`, if armed for this case). The spec rule `#ph-gate` defines admission purely as a function of coverage on the branch. Eligibility changed, but the mutator did not re-activate.

## Attack Scenario and Steps
1. The node is on tip T (branch X). A competing branch Y has more work, but its blocks were withheld (no coverage on Y). `m_agg_acquiring` is locked onto Y (the blocking branch).
2. A third branch Z also has withheld blocks. A peer relays a valid aggregate for an ancestor on Z.
3. `VerifyStoreAggImpl` verifies and stores it. `NoteAggregateAdopted` returns false (4104-4106: acquiring is locked on target Y, and A is not on Y), so `ReconsiderCoverage` is not called.
4. Z's blocks remain in `m_coverage_pending`. If Z is (or becomes) the most-work covered branch, the node does not switch to it until another trigger fires.

**Attack Requirements and Assumptions:**
- Three competing branches, at least two of them withheld for lack of coverage. This is rare.
- The adversary must produce or relay valid aggregates for a branch, which requires real PoW for that branch.
- The delay is bounded by the next block arrival on Z or the next advancing adoption, so this is a liveness and latency effect only.

## Impact on Users
The node can lag on a covered most-work branch for a period, which shows up as a temporary chain split from peers that saw the events in a different order. Consensus safety is not affected: the gate is still evaluated on every candidate pass, and nothing ineligible is admitted.

## Technical Details / Code Analysis
`node/src/node/node_context.cpp:4097-4113`:
```cpp
  const ::CBlockIndex* target = BlockingBranchRef();
  if (m_agg_acquiring && !OnSameBranch(A, m_agg_acquiring) && OnSameBranch(m_agg_acquiring, target) &&
      !OnSameBranch(A, target)) {
    return false;
  }
  if (!m_agg_acquiring || !OnSameBranch(A, m_agg_acquiring) || A->nHeight > m_agg_acquiring->nHeight) {
    m_agg_acquiring = A;
    RefreshAggEpisode();
    return true;
  }
  return false;
```
`node/src/node/node_context.cpp:4557-4562`:
```cpp
      m_agg_verified_ancestors.insert(A);
      const bool advanced = NoteAggregateAdopted(A);
      if (m_chainstate && advanced) {
        const ::CBlockIndex* const old_tip = m_chainstate->GetTip();
        m_chainstate->ReconsiderCoverage();
        m_chainstate->ActivateBestChain(nullptr);
```
`node/src/node/node_context.cpp:4252-4258` (gate store scan; it uses the verified set and the store, not only the cursors):
```cpp
    if (m_agg_verified_ancestors.count(cand) && m_agg_store && m_agg_store->Has(cand->GetBlockHash())) {
      if (OnSameBranch(cand, active_tip))
        NoteAggregateAdopted(cand);
      v.a_height = cand->nHeight;
      v.present = true;
      v.rc = 0;
      return v;
```
`node/src/chainstate/chainstate_manager.cpp:858-870`: `ReconsiderCoverage` is the only path that moves `m_coverage_pending` entries back to candidates without a new block arriving.

## Reproduction
None. To confirm: extend `csm_coverage_gate_tests` (or a node-level aggproof functional test on regtest with `-aggproof=1`) with three branches. Lock `m_agg_acquiring` onto branch Y, withhold Z's tip, deliver a valid aggregate for a Z ancestor through `VerifyStoreAggImpl`, and assert that `ReconsiderCoverage` call count (`m_reconsider_coverage_calls`) does not change and that the Z tip is not a candidate.

## Recommendations
In `VerifyStoreAggImpl`, call `ReconsiderCoverage()` and `ActivateBestChain()` whenever a new aggregate becomes verified and stored, not only when a cursor advances. Alternatively, arm the coverage retry whenever an aggregate is stored for a branch that has blocks in `m_coverage_pending`.

## Validation Information

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
