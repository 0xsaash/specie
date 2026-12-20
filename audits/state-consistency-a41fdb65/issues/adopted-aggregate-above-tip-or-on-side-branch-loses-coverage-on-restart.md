# An adopted aggregate above the active tip or on a side branch stops counting as coverage after a restart, though its bytes are durable

**Severity**: Low
**Impact**: Before a restart, the node treats blocks below a verified, stored aggregate A as covered. After a restart, with the same aggregate store and block index, it does not. Coverage, and with it which blocks the gate admits and which tip the node can reach, then depends on whether a restart happened. It no longer depends only on the active chain and the durably recorded aggregates. The node stays stuck below A until a peer re-supplies an aggregate, which is the correlated-restart wedge PROOF-HANDLING-SPEC §1 "Persistence" was written to prevent.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp`: `Startup` cursor restore (782-797), `NoteAggregateAdopted` (4088-4114), `CoverageForBranch` (4116-4124), `AggproofVerdict` store scan (4243-4288), `UpdateForReorg` cursor re-derivation (5113-5125)
**Found by agent:** sub-property-auditor, batch = security-properties.md#coverage-cursors-and-aggregate-storage (C: store-derived, branch-current coverage; D: only verified aggregates stored and adopted)
**Violates security property:** `security-properties.md#coverage-cursors-and-aggregate-storage/store-derived-branch-current-coverage`. The restored-cursor half of `#coverage-cursors-and-aggregate-storage/only-verified-aggregates-stored-and-adopted` is also affected: restore re-derives only part of what was adopted.
**In scope of audit?** Yes. The main property lists "received aggregates and the coverage derived from them" as external-input state that must be "a deterministic function of the active chain and those records, identical across restart".

## Description
The coverage gate (`SetCoverageGate` lambda, 553-561) calls `AggproofVerdict(B)`. For a block B at height N, coverage comes from two sources:

1. `CoverageForBranch(B)` (4116-4124) reads two RAM-only pointers, `m_agg_active` and `m_agg_acquiring`, and checks each with `OnSameBranch`. Because `OnSameBranch` accepts ancestors and descendants alike, one of these pointers can cover B through a **descendant** aggregate A, that is, an aggregate for a block above B on B's branch. This implements consensus `rule:aggproof` ("$B$ is an ancestor of $A$" counts as same branch).
2. The store scan (4243-4288) probes the store only for B's **ancestors** at heights N-1 down to N-AGG_LAG.

So a descendant aggregate covers B only through the RAM pointers. The pointers are set by `NoteAggregateAdopted` (4088-4114) when a verified aggregate is stored:
- `m_agg_active = A` whenever `OnSameBranch(A, tip)`. This includes an A **above** the active tip that descends from it, which is the normal case while a lagging node catches up and receives the network's newest aggregate.
- `m_agg_acquiring = A` for an A on another branch.

After a restart, `Startup` (782-797) rebuilds only `m_agg_active`. It walks **down** from `ActiveTip()` for at most `kServeWalkLimit` steps:

```cpp
// node/src/node/node_context.cpp:782-792
  if (m_agg_store && m_chainstate) {
    std::vector<uint8_t> agg;
    const ::CBlockIndex* idx = m_chainstate->ActiveTip();
    for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
      if (!m_agg_store->Read(idx->GetBlockHash(), agg))
        continue;
      const int32_t rc = VerifyAggregateForAncestor(idx, agg);
      if (rc == 0) {
        m_agg_verified_ancestors.insert(idx);
        m_agg_active = idx;
```

The walk never reaches an aggregate above the tip or on a side branch. `m_agg_acquiring` is not restored at all. The bytes for A are still in `<datadir>/aggregates/<A>.agg`, but nothing consults them for blocks below A. The gate's store scan looks only at ancestors, so it cannot see A.

The node's own specification requires the opposite. PROOF-HANDLING-SPEC §1 "Persistence":

> "`agg_active` MUST survive a restart — both the bytes and the cursor that names them. [...] A node that persists the bytes but not the cursor cannot report coverage from an aggregate above the queried block, and so cannot adopt a branch it did not fold itself."

It also defines test I16: "adopt an aggregate, restart the node, then ask for coverage of a block below it on the same branch: MUST be unchanged". The existing I16 test (`node/test/unit/chainstate/aggproof_retain_tests.cpp:932`, `restart_restores_agg_active_from_disk`) adopts an aggregate **at** the active tip, which the downward walk finds. It does not exercise an aggregate above the tip.

## Attack Scenario and Steps
No adversary is needed. The trigger is an ordinary restart (crash, power loss or operator restart) at the wrong time.
1. The node is at tip T, a few dozen blocks behind the network. It has the headers up to T+50 and is downloading bodies. Its newest stored aggregate is at T-3.
2. A peer relays the network's newest aggregate A, for block T+40. `VerifyStoreAggImpl` verifies it against node-derived inputs, writes `<A>.agg`, and calls `NoteAggregateAdopted(A)`. Because T is an ancestor of A, `m_agg_active = A`. Blocks T+1 .. T+46 are now gate-covered (`CoverageForBranch` = T+40).
3. The node connects up to T+20 and then restarts.
4. `Startup` walks down from T+20 and finds the aggregate at T-3, which is more than AGG_LAG below the next block. Even if it finds nothing, `m_agg_active` cannot be A, because A is above the tip.
5. For the block at T+21 the gate needs an aggregate at height ≥ T+15 on its branch. `CoverageForBranch` gives T-3 (or -1). The store scan probes T+20 .. T+15, which are ancestors with no files. The block is refused (`Pending`), even though `<A>.agg`, which covers it, is on disk. The node cannot advance.
6. It recovers only when a peer answers a pull with an aggregate. The `VerifyStoreAggImpl` "already held" re-adopt branch (4515-4566) re-verifies the held A only when A is announced again. If no reachable peer still serves an aggregate at or above T+15 (the spec's "correlated restart while producers are down"), the node stays wedged, and its own copy of A is never served either: `ActiveAggregate` also walks only downward from the tip.

The same mechanism applies to a side branch. A verified `ACQUIRING` aggregate on a heavier branch Y lets the node reorg to Y before a restart. After the restart it does not, until a peer re-sends it.

**Attack Requirements and Assumptions:**
- A restart while the node has adopted an aggregate above its active tip or on a non-active branch. This is common during catch-up and during reorgs to a branch the node did not fold itself.
- No forged data. Everything involved is verified.
- Making the effect persist needs network conditions: no reachable peer re-serves an adequate aggregate. A miner who controls the node's peers could prolong it, but even without that it is a restart-dependent divergence in coverage.

## Impact on Users
- Coverage, a derived value the audit property names, differs before and after a restart even though the durable records are identical.
- A node that was about to catch up stalls after restart until the network re-supplies an aggregate. In the scenario the spec's Persistence rule addresses, it can stay stalled indefinitely while holding the very aggregate it needs.
- Nothing is mis-validated: no block is condemned or connected on a wrong basis. The impact is tip selection and liveness that depend on restart history.

## Technical Details / Code Analysis
`node/src/node/node_context.cpp:4088-4100` (an aggregate above the tip is adopted as `m_agg_active`):
```cpp
bool NodeContext::NoteAggregateAdopted(const ::CBlockIndex* A) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  ...
  const ::CBlockIndex* tip = m_chainstate ? m_chainstate->ActiveTip() : nullptr;
  if (OnSameBranch(A, tip)) {
    if (!m_agg_active || !OnSameBranch(m_agg_active, tip) || A->nHeight > m_agg_active->nHeight) {
      m_agg_active = A;
```
`OnSameBranch` (4081-4086) returns true when `tip` is an ancestor of A.

`node/src/node/node_context.cpp:4116-4124` (the pointers are the only source of descendant coverage):
```cpp
int64_t NodeContext::CoverageForBranch(const ::CBlockIndex* block) const {
  int64_t best = -1;
  if (OnSameBranch(m_agg_active, block))
    best = std::max(best, (int64_t)m_agg_active->nHeight);
  if (OnSameBranch(m_agg_acquiring, block))
    best = std::max(best, (int64_t)m_agg_acquiring->nHeight);
  return best;
}
```
`node/src/node/node_context.cpp:4243-4251` (the store scan probes ancestors only):
```cpp
  for (int64_t h = N - 1; h >= floor_h; --h) {
    const ::CBlockIndex* cand = block->GetAncestor(static_cast<int>(h));
    ...
    if (!(m_agg_store && m_agg_store->Read(cand->GetBlockHash(), agg)))
      continue;
```
The `Startup` walk quoted above (782-797) runs downward from the tip only.

## Reproduction
None. Static reading only, since the container has no toolchain. To confirm, extend `aggproof_retain_tests.cpp` as follows:
1. Mine to LAG+2 on node N, enable enforcement and install `AcceptingVerifier`.
2. Build a branch of LAG+20 more blocks on a helper node, and feed N only the **headers** plus bodies up to LAG+5.
3. Call `VerifyAndStoreAggregate(hash at LAG+15)` and assert `AggActiveHeightForTest() == LAG+15` and `CoverageForAnnouncement(hash at LAG+8) == LAG+15`.
4. Destroy N, re-create it on the same datadir, `Startup()`.
5. Assert `CoverageForAnnouncement(hash at LAG+8) == LAG+15` (spec I16). The expected outcome is that it returns -1 or the at-tip aggregate's height. Also submit the remaining bodies and check that the tip does not pass about LAG+5+AGG_LAG without another `VerifyAndStoreAggregate`.

The side-branch variant is the same with an `ACQUIRING` aggregate on a heavier fork.

## Recommendations
Make the gate's coverage a function of the store and the block index rather than of RAM pointers. Either:
- (a) At startup, also look for stored aggregates on blocks **above** the active tip. For example, walk the best-header chain and the candidate leaves down to the tip, or keep a small durable index of stored aggregate hashes. Verify each one with `VerifyAggregateForAncestor` and restore `m_agg_active` and `m_agg_acquiring` from the results. Or:
- (b) Persist the cursor (the block hash of `m_agg_active`, and of `m_agg_acquiring` if set) next to the store, and re-verify the named aggregate at startup as the spec's Persistence paragraph requires.

Extend the I16 test to an aggregate above the tip and to an `ACQUIRING` aggregate.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
