# reconsiderblock persists each un-failed block in its own synced writes, so a crash mid-reconsider restarts to a partial reconsideration that no completed operator event implies

**Severity**: Info
**Impact**: A crash or IO error partway through `reconsiderblock` can restart the node with some blocks of the reconsidered lineage un-failed and others still failed: a set of validity flags that equals neither the state before nor the state after the operator event. Fork choice runs on that set until the operator notices and re-issues the call.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chainstate_manager.cpp:1161-1225` (`ReconsiderBlock`), `node/src/chainstate/coin_state_commit_sink_graft.cpp:515-529` (`OnReconsiderBlock`), `node/src/storage/block_db.cpp:211-213,612-614` (`WriteIndexSync`, `RemoveFailedMark`), `node/src/chainstate/chain_persistence_graft.cpp:92-124` (rebuild re-derivation)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#block-index-validity-flags-and-invalidity-marking/invalidate-and-reconsider/operator-marks-durable-and-restart-reproducible`
**Violates security property:** `security-properties.md#block-index-validity-flags-and-invalidity-marking/invalidate-and-reconsider/operator-marks-durable-and-restart-reproducible`
**In scope of audit?** Yes. Operator reconsiderations are recorded external inputs, and a crash at any point must restart to the marks the recorded event implies.

## Description
`InvalidateBlock` records its event in one atomic batch: the target's FAILED row and its `F` mark (`MarkFailedAtomic`). `ReconsiderBlock` has no equivalent. It walks:
1. the target's subtree, in `std::map<uint256,…>` order (that is, by block hash);
2. then the target's ancestors, bottom-up.

For every block that is FAILED in RAM, it clears the bit and calls `OnReconsiderBlock`, which performs two separate synced writes:

```cpp
// coin_state_commit_sink_graft.cpp:515-520
  m_commit.MarkFailed(std::span<const uint8_t>(bh.data(), 32), entry);   // WriteIndexSync(row), sync
  m_commit.RemoveFailedMark(std::span<const uint8_t>(bh.data(), 32));    // Erase('F'+hash), sync
```

Within one block, the pair is resolved correctly at restart: the row wins and a stale `F` mark is ignored for indexed blocks (`ReloadFailedBlocks` skips hashes already in the index), as DURABLE-WRITE-ORDERING.md specifies. Across blocks there is no batch, no "reconsider in progress" record and no recovery rule. A crash, or an IO error that latches fatal (`LatchFatalError(); return false;`), after some blocks are written leaves a durable mix.

Restart re-derives FAILED only downward from a failed parent (`chain_persistence_graft.cpp:111-115`). The mix therefore resolves to the pre-event state only when the still-failed blocks sit above the cleared ones. The two cases:
- **Ancestor walk (bottom-up).** This case is safe. The topmost failed ancestor is cleared last, so until then every cleared block is re-derived failed from it.
- **Subtree walk (hash order).** This case is not safe. Suppose the target X is the topmost failed block and its subtree holds another independently failed block E (separately invalidated, or condemned at connect). If X's hash sorts before E's, X is cleared and persisted first. A crash before E is reached restarts with X un-failed and E failed.

The live node before the call had X and E failed. After a successful call, neither is failed. After the crash, X's branch is eligible up to E's parent and E's subtree is still excluded. `ActivateBestChain` at startup may adopt X's branch up to that point. The operator's RPC never returned, so nothing records that the event was incomplete.

## Attack Scenario and Steps
Operator events plus an environmental crash:
1. The active chain contains `P – X – Y – E – Z`. The operator runs `invalidateblock E` (row and `F(E)` durable), then `invalidateblock X` (row and `F(X)` durable). The tip moves to P or a competitor.
2. The operator runs `reconsiderblock X`. Assume `hash(X) < hash(E)` in `uint256` order (probability 1/2).
3. Loop 1 reaches X first: it clears X in RAM, then persists X's cleared row and removes `F(X)`. It then clears Y and persists Y's row (Y was failed in RAM by derivation).
4. Power is lost, or the write for E fails with an IO error and the node halts.
5. On restart, the rebuild loads X (not failed), Y (parent not failed, row not failed) and E (row FAILED). Z is re-derived failed. Startup activation can connect `P – X – Y` if that branch carries the most work. The flags are {E, Z failed}, a set no completed sequence of the operator's calls produced.

**Attack Requirements and Assumptions:**
- An operator reconsideration over a lineage containing two or more independently failed blocks, with a crash or write fault inside the per-block write loop.
- No adversary capability is needed. This is an atomicity gap at an operator event.

## Impact on Users
The impact is small. The intermediate state is internally consistent, and every block that does connect is fully re-validated. The node can, however, sit on a tip and flag set the operator never chose, and a later restart will not complete the reconsideration. Re-issuing `reconsiderblock X` repairs it. Severity is Info.

## Technical Details / Code Analysis
`chainstate_manager.cpp:1175-1199`:
```cpp
  for (auto& [block_hash, block] : block_manager_.GetMutableBlockIndex()) {      // std::map, hash order
    if (IdxFailed(&block) && block.GetAncestor(nHeight) == pindex) {
      block.nStatus &= ~(BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD);
      if (!m_commit_sink->OnReconsiderBlock(block)) {   // two synced writes per block
        LatchFatalError();
        return false;                                   // earlier blocks stay durably cleared
      }
      ...
  }
  for (::CBlockIndex* p = pindex; p != nullptr; p = p->pprev) {                 // ancestors, bottom-up
    if (IdxFailed(p)) { ... OnReconsiderBlock(*p) ... }
  }
```
`block_manager.hpp:37`: `std::map<uint256, CBlockIndex>& GetMutableBlockIndex()`.

## Reproduction
None (no toolchain). A `chain_persistence_graft_tests` or `node_context_tests` case would confirm it:
1. Invalidate E and then X as above.
2. Enable `m_test_fail_writes` on BlockDB after the first `OnReconsiderBlock`, choosing hashes or a mined order so that X sorts first.
3. Restart and assert the reloaded FAILED set equals either {X, E, …} or {}. The expected observed result is {E, …}.

## Recommendations
Write every row change and mark removal of one `ReconsiderBlock` call in a single `CDBBatch`, mirroring `MarkFailedAtomic`, before the RAM flags are cleared. Alternatively, process the subtree in topological order with the target last, so that a partial write always re-derives to the pre-event state.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
