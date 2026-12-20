# CheckBlockIndex candidate-completeness (fork-choice stall) assertion is vacuous on live nodes because genesis classifies as not connectable

**Severity**: Info
**Impact**: The only runtime self-check that every fully-connectable block sorting at or above the tip is in the candidate set never fires on a real node, so a candidate-set completeness regression (a silent fork-choice stall) would go undetected by regtest and `-checkblockindex` runs.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chainstate_manager.cpp` (`CheckBlockIndex`, lines 279-357); `node/src/chainstate/coin_state_commit_sink_graft.cpp` (`ClassifyBody` / `HasConnectableBody`, lines 554-570)
**Found by agent:** sub-property-auditor, batch = security-properties.md#active-tip-and-best-header-selection (A), with B/C/D in the same batch
**Violates security property:** `security-properties.md#active-tip-and-best-header-selection/candidate-set-completeness` (verification gap)
**In scope of audit?** Yes

## Description
`CheckBlockIndex` walks the block tree depth-first and tracks `pindexFirstMissingData`, the first block on the current DFS path that has no connectable body. The fork-choice-stall assertion fires only when `pindexFirstMissingData == nullptr`. The live commit sink classifies a block as `Durable` only when it has `BLOCK_HAVE_DATA`, as `CountedBodyless` when it has `HaveNumChainTxs()` but no data, and `IsConnectable()` rejects `CountedBodyless`. The genesis index entry carries a chain-tx count but no `BLOCK_HAVE_DATA`: `node/src/node/node_context.cpp:636-637` sets `g->nTx = 1; g->m_chain_tx_count = 1;` after `ChainstateManager::Initialize`, and nothing sets `BLOCK_HAVE_DATA` on genesis. The reload path in `chain_persistence_graft.cpp:85-89` copies the persisted status. Genesis is therefore `CountedBodyless`, so `pindexFirstMissingData` is set to genesis at the start of the DFS. It is reset only when the DFS leaves genesis, which is the end of the walk. On a node using the live `CoinStateCommitSink`, the stall assertion's precondition is never true for any block.

This is a verification gap, not a consensus bug. The positive argument for candidate-set completeness in this run closes by reading every insertion and removal path (`TryAddBlockIndexCandidate`, `ReceivedBlockTransactions`, `SeedCandidatesAfterRecovery`, `ReconsiderBlock`, `ReconsiderCoverage`, `PruneCandidates`, `FindMostWorkCandidate`'s removal arm). The assertion that would guard that argument at runtime is dead code on live nodes. Unit tests that construct the manager with the default sink, whose `HasConnectableBody` returns true, still exercise it, so tests pass while production coverage is missing.

## Attack Scenario and Steps
There is no direct attack. The concern is that a future change could break candidate-set completeness, for example:
1. A new eligibility blocker is cleared without calling `TryAddBlockIndexCandidate`.
2. A connectable side-branch block with more work than the tip is then absent from `ActiveTipCandidates`.
3. The node stays on the lower-work tip (a fork-choice stall). `-checkblockindex` on regtest does not catch it, because the assert's `pindexFirstMissingData == nullptr` precondition is false for every block.

**Attack Requirements and Assumptions:**
- Requires a separate candidate-set regression. This issue only removes the safety net.
- Realistic in the sense that the fork-choice code has many side-band sets (`m_coverage_pending`, `m_coverage_stalled`, `m_reconstruct_failed`, `m_blocks_unlinked`), each with its own re-add path.

## Impact on Users
None today. It lowers assurance: functional and regtest runs give false confidence that the fork-choice stall check is active.

## Technical Details / Code Analysis
`node/src/chainstate/chainstate_manager.cpp:279-290`:
```cpp
  const ::CBlockIndex* pindexFirstMissingData = nullptr;
  ...
    if (!pindexFirstMissingData && m_commit_sink && !m_commit_sink->HasConnectableBody(*pindex))
      pindexFirstMissingData = pindex;
```
`node/src/chainstate/chainstate_manager.cpp:338-345`:
```cpp
      if (tip && pindex != tip && !chain.Contains(*pindex) &&
          pindexFirstInvalid == nullptr && pindexFirstMissingData == nullptr &&
          pindexFirstUncovered == nullptr && pindexFirstReconstructFailed == nullptr &&
          pindexFirstCoverageStalled == nullptr && !below_floor &&
          !CBlockIndexWorkComparator()(...pindex, ...tip)) {
        assert(cands.count(const_cast<::CBlockIndex*>(pindex)) &&
               "fully-connectable block sorting >= tip is missing from the candidate set (fork-choice stall)");
```
`node/src/chainstate/coin_state_commit_sink_graft.cpp:554-570`:
```cpp
  if (m_pending.find(key) != m_pending.end())
    return BodyResolution::Pending;
  if ((index.nStatus & BLOCK_HAVE_DATA) != 0)
    return BodyResolution::Durable;
  if (index.HaveNumChainTxs())
    return BodyResolution::CountedBodyless;
  return BodyResolution::Absent;
...
  return IsConnectable(ClassifyBody(index));
```
Genesis has a chain-tx count and no `HAVE_DATA`. It is `CountedBodyless`, which is not connectable, so it becomes `pindexFirstMissingData` for the entire DFS. (Blocks connected in this session get `BLOCK_HAVE_DATA` from the sink at `coin_state_commit_sink_graft.cpp:308`, so only genesis triggers the suppression. Genesis is the DFS root, so suppressing there suppresses everything.) Upstream Bitcoin's equivalent check uses `pindexFirstMissing` (data) together with `nChainTx`, so connected ancestors do not suppress it there.

## Reproduction
None. To confirm: in `csm_reconstruct_fail_tests` (or a new test), construct the manager with the live `CoinStateCommitSink`, enable `SetCheckBlockIndex(true)`, and deliberately remove a connectable, higher-work side-branch block from `ActiveTipCandidates`. Then call `CheckBlockIndex()`. If the analysis is right, no assert fires. With the default test sink, the same test aborts.

## Recommendations
For the stall check, treat a block as "has connectable data" when it is on the active chain (already connected) or when `HasConnectableBody` is true. Equivalently, track `pindexFirstMissingData` only for blocks not in `chain`. Add a live-sink unit test that proves the assertion fires when a candidate is deliberately dropped.

## Validation Information

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
