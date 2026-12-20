# An operator invalidation of a block whose parent was never connected is dropped on restart, so the invalidated branch can be re-adopted

**Severity**: Medium
**Impact**: After a restart, the node forgets an `invalidateblock` the operator issued against a block on a side branch that had not yet been connected. The durable failed mark stays on disk but is never applied, so the node can reorganize onto the exact branch the operator invalidated as soon as a peer re-sends it.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chain_persistence_graft.cpp` (`RebuildBlockTreeFromSubstrate` lines 92-124, `ReloadFailedBlocks` lines 138-181); `node/src/chainstate/chainstate_manager.cpp` (`InvalidateBlock` lines 1052-1095, `AcceptBlockHeader` lines 78-106); `node/src/chainstate/coin_state_commit_sink_graft.cpp` (`OnInvalidBlock` line 500); `node/src/storage/block_db.cpp` (`MarkFailedAtomic` lines 597-606)
**Found by agent:** sub-property-auditor, batch = security-properties.md#block-index-validity-flags-and-invalidity-marking (with #durable-write-ordering-across-stores, #startup-recovery-restores-a-replay-equivalent-state-or-fails-closed)
**Violates security property:** `security-properties.md#block-index-validity-flags-and-invalidity-marking/invalidate-and-reconsider/operator-marks-durable-and-restart-reproducible` (also `#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/per-store-reconciliation-at-startup/block-index-rebuild/side-branch-and-unconnected-block-rows`)
**In scope of audit?** Yes. The property counts operator invalidations as recorded external inputs, and the restart state must be a deterministic function of the active chain plus those records.

## Description

Block-index rows are written to BlockDB in only three places:
- the C5 connect batch (`BlockDB::CommitConnect`);
- `MarkFailedAtomic` (a failed or invalidated block's row plus its `F` mark);
- `WriteIndexSync` from `OnReconsiderBlock`.

A grep for every row writer finds nothing else. The vendored adapter documents that Bitcoin Core's `m_dirty_blockindex` flush has no analogue (`chainstate/vendor/block_manager_adapter.hpp:79-81`). Headers and received-but-unconnected blocks therefore get **no persisted row**.

`InvalidateBlock` accepts any indexed block, including a header-only or bodied-but-unconnected side-branch block. It calls `OnInvalidBlock`, which writes that block's row and `F` mark in one synced batch. If the block's parent also has no row (it was never connected), restart cannot reload the mark:

1. `RebuildBlockTreeFromSubstrate` loads only rows reachable from genesis through rows (frontier walk, lines 92-124). The invalidated row's parent row does not exist, so the row is unreachable and skipped without comment.
2. `ReloadFailedBlocks` reads the `F` marks for blocks still missing. It requires the parent to already be in the index (`if (!hdr.hashPrevBlock.IsNull() && !bm.LookupBlockIndex(hdr.hashPrevBlock)) continue;`, line 162), so it skips the mark again.
3. Nothing else reads `F` marks. `AcceptBlockHeader` checks only the RAM index (`IdxFailed`) and the RAM pre-index reject cache.

When a peer later re-sends the branch, every header (including the invalidated one) is accepted as new. Once the branch is the most-work connectable chain, the node connects it. The restart state does not match "active chain + recorded operator marks". The recorded mark is ignored, and the tip ends up on a branch that replaying the records would forbid.

The spec requires the opposite: "Durable `BLOCK_FAILED_VALID` marks MUST be restored ... so a condemned chain remains condemned across restart" (CSM-STATE-MACHINE.md §6). RESTART-RECOVERY.md lists failed-block marks as reloaded with "failed branches cannot be selected". The existing tests (`an_invalidated_heavier_subtree_stays_invalid_and_is_not_re_adopted_after_restart`, `a_crash_after_the_durable_invalidate_mark_still_rolls_back_and_stays_failed`) invalidate blocks that were connected, so their parents have rows. They do not cover this case.

## Attack Scenario and Steps

1. The node is on branch A at height 100. A miner with real work publishes a competing branch B that forks at height 95 (B96...B110). The branch is not connected yet, for example because:
   - the coverage gate withholds it (no aggregate yet: "an uncovered heavier branch does not force a disconnect"); or
   - bodies are still arriving; or
   - it is not yet heavier.
2. The operator decides B is hostile (for example, a double-spend attempt) and runs `invalidateblock <B97>`. `InvalidateBlock` writes B97's FAILED row and `F` mark durably. B96 has no row because it was never connected.
3. The node restarts (crash, upgrade or routine restart). B96..B110 are not reloaded, because they have no rows. B97's row is unreachable, and its `F` mark is skipped by `ReloadFailedBlocks`.
4. The miner re-announces B (or the node re-syncs headers from any peer). B97 passes `AcceptBlockHeader`. Once B is covered and heavier, `ActivateBestChain` reorganizes onto it, against the operator's recorded invalidation.

**Attack Requirements and Assumptions:**
- The operator must have invalidated a block at depth ≥ 2 in a branch whose blocks were never connected on this node. This is the natural moment to invalidate a hostile branch: before it wins.
- A restart must occur before the branch is connected. The miner only needs to keep the branch available.
- No crash at a specific point is needed. An ordinary restart is enough.

## Impact on Users

The operator's main tool against a hostile but PoW-valid branch silently stops working after a restart. The node can reorganize onto the invalidated branch and reverse transactions the operator meant to protect. Wallets and bridges that rely on this node see the reorganization. Derived state stays internally consistent with the adopted chain, but the active chain no longer matches the node's own durable records.

## Technical Details / Code Analysis

`node/src/chainstate/chainstate_manager.cpp:1088-1093`. Any indexed block can be invalidated, and its row and mark are persisted:

```cpp
  IdxMarkFailed(pindex);
  if (!m_commit_sink->OnInvalidBlock(*pindex)) {
    LatchFatalError();
    ...
    return false;
  }
```

`node/src/chainstate/coin_state_commit_sink_graft.cpp:500-504`:

```cpp
bool CoinStateCommitSink::OnInvalidBlock(const ::CBlockIndex& index) {
  const uint256 bh = index.GetBlockHash();
  const std::vector<uint8_t> entry = EncodeDiskIndex(index);
  try {
    m_commit.MarkFailedAtomic(std::span<const uint8_t>(bh.data(), 32), entry);
```

`node/src/chainstate/chain_persistence_graft.cpp:92-124`. Only rows reachable from genesis through persisted parents are loaded:

```cpp
  std::vector<Hash32> frontier{gen};
  while (!frontier.empty()) {
    const Hash32 parent_h = frontier.back();
    ...
    auto cit = children.find(parent_h);
    if (cit == children.end())
      continue;
    for (const Hash32& ch : cit->second) {
```

`node/src/chainstate/chain_persistence_graft.cpp:147-163`. The fallback reload requires the parent to be indexed:

```cpp
  for (const auto& h : failed) {
    ...
    if (bm.LookupBlockIndex(hash))
      continue;
    ...
    if (!hdr.hashPrevBlock.IsNull() && !bm.LookupBlockIndex(hdr.hashPrevBlock))
      continue;
```

`node/src/chainstate/chainstate_manager.cpp:91-106`. Header acceptance consults only RAM state:

```cpp
  ::CBlockIndex* pindex = block_manager_.LookupBlockIndex(hash);
  if (pindex) {
    if (IdxFailed(pindex)) { ... return nullptr; }
    return pindex;
  }
  if (IsPreIndexRejected(hash)) { ... return nullptr; }
```

The same loss applies to consensus-invalid marks set through `MarkHeaderFailedOnStructuralReject` → `InvalidBlockFound` on headers with row-less parents. Those verdicts are intrinsic, so they are re-derived when the block is re-validated. Only the operator mark, which is an external input, is lost for good.

## Reproduction

None (no build environment in this container). Test to confirm, modelled on `node_context_tests::an_invalidated_heavier_subtree_stays_invalid_and_is_not_re_adopted_after_restart`:
1. Mine A1..A3. On a separate node, build a heavier fork B2..B5 off A1. Submit B2..B5 headers and bodies to node 1 with activation suppressed (`m_suppress_activation_for_test`) or the coverage gate withholding, so B2 is never connected.
2. Call `node.InvalidateBlock(B3)`.
3. Destroy and re-`Startup()` the node. Check that `LookupBlockIndex(B3)` is null.
4. Re-submit B2..B5 and check whether the tip moves to B5. The property requires that it does not.

## Recommendations

- Persist the full ancestry rows (header-only rows at `BLOCK_VALID_TREE`) for any block whose row is written by `MarkFailedAtomic` or `OnReconsiderBlock`. Alternatively, persist an index row for every accepted header, as Bitcoin Core does.
- Alternatively, have `AcceptBlockHeader` consult the durable `F` set, or load all `F` marks into a RAM "known invalid hash" set at startup, so that a re-announced invalidated block is refused.
- Add a restart test for invalidation of a never-connected, depth ≥ 2 side-branch block.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
