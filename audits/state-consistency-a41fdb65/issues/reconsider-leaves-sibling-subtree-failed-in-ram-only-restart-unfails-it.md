# Reconsidering one branch under a failed block leaves sibling branches FAILED only in RAM; a restart un-fails them and can switch the tip

**Severity**: Low
**Impact**: After an operator `invalidateblock` / `reconsiderblock` sequence, the running node and the same node after a restart disagree on which blocks are failed. The restart can reorganize to a heavier branch the running node treated as invalid, so validity flags and the active tip are not a deterministic function of the chain and the recorded operator events.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chainstate_manager.cpp` (`ReconsiderBlock` lines 1161-1226, `InvalidateBlock` descendant marking lines 1110-1118, `InvalidBlockFound` lines 581-606, `IdxMarkFailed` line 66); `node/src/chainstate/coin_state_commit_sink_graft.cpp` (`OnInvalidBlock` lines 500-513, `OnReconsiderBlock` lines 515-529); `node/src/chainstate/chain_persistence_graft.cpp` (`RebuildBlockTreeFromSubstrate` lines 92-124)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#block-index-validity-flags-and-invalidity-marking/validity-flag-lattice`
**Violates security property:** `security-properties.md#block-index-validity-flags-and-invalidity-marking/validity-flag-lattice` (failed-child propagation; also `#block-index-validity-flags-and-invalidity-marking/invalidate-and-reconsider/operator-marks-durable-and-restart-reproducible`)
**In scope of audit?** Yes

## Description

Specie collapses upstream's failed-child flag into `BLOCK_FAILED_VALID`. When a block is condemned or invalidated, every indexed descendant gets `BLOCK_FAILED_VALID` in RAM (`InvalidBlockFound` line 590, `InvalidateBlock` lines 1110-1118). Only the fork root is persisted: `OnInvalidBlock` writes the root's row together with its `F` mark through `MarkFailedAtomic`. Descendants are re-derived at restart from their persisted parent (`chain_persistence_graft.cpp:111-115`):

```cpp
// Only the fork root's failed mark is persisted; descendants must be re-marked to match
// InvalidateBlock and the index consistency check.
if (parent_failed)
  pidx->nStatus |= BLOCK_FAILED_VALID;
```

Since descendants carry the same bit as intrinsically failed blocks, RAM cannot tell "failed because an ancestor failed" from "failed in its own right". `ReconsiderBlock(X)` clears FAILED on X's subtree and on X's failed ancestors (lines 1176-1198), as the spec requires ("un-fails the whole failed lineage, matching upstream's `ResetBlockFailureFlags`"). It does nothing for the *other* subtrees under a cleared ancestor. A sibling branch whose only reason for failure was the now-cleared ancestor stays `BLOCK_FAILED_VALID` in RAM.

Durably, though, that sibling has no failure record of its own. Its parent's row has been rewritten un-failed (`OnReconsiderBlock` writes the cleared row and removes the `F` mark). On restart, `RebuildBlockTreeFromSubstrate` derives the sibling's status from its now-unfailed parent, so the sibling comes back **not failed**. `SeedCandidatesAfterRecovery` re-seeds it, and startup `ActivateBestChain` selects it if it carries more work.

So the same recorded events (an invalidation of A, then a reconsideration of a descendant B1 of A) produce two different flag sets and possibly two different tips: one in the running process and one after a restart.

## Attack Scenario and Steps

Operator events, which the property says derived state must stay consistent across:

1. The active chain is `… P – A – B2a – B2b`. Every block has a row from its C5 commit. A competing child of A, `B1a`, is indexed and bodied, and has less work than `B2b`.
2. The operator runs `invalidateblock A`. RAM: A, B2a, B2b and B1a are `BLOCK_FAILED_VALID`. Durable: A's row plus `F(A)` only. The tip moves to P or to a competitor.
3. The operator runs `reconsiderblock B1a`, intending to restore A and the B1 branch only. RAM: B1a and A are cleared, B2a and B2b stay failed. Durable: rows for B1a and A are rewritten without FAILED, and `F(A)` is removed. Activation adopts `… A – B1a`.
4. The node restarts, cleanly or after a crash. The rebuild loads B2a and B2b from their SCRIPTS rows. Their parent A is not failed, so they are not failed. They are seeded as candidates, and startup activation reorganizes from B1a to the heavier B2b.

Before the restart the node treated B2b as invalid and stayed on B1a. After the restart it is on B2b with no new input. Equally, a node that replays the same recorded marks (`F` set empty, rows un-failed) ends on B2b, while the running node does not.

**Attack Requirements and Assumptions:**
- Operator calls only. No attacker capability is needed, but the outcome is a state divergence across restart that the property forbids.
- `B1a` must be indexed when A is invalidated. B2's blocks must have rows, which they do if B2 was ever the active chain.

## Impact on Users

Validity flags and tip selection change across a restart. An operator who used `reconsiderblock` to restore a specific branch finds the node on a different branch after restart, or the reverse: a running node keeps refusing a branch that every restarted peer accepts. Light clients and users following this node see the tip switch. Within one run the node can also refuse to switch to the heaviest branch that the durable record permits.

## Technical Details / Code Analysis

`chainstate_manager.cpp:1176-1198` (ReconsiderBlock clears the subtree of `pindex` and its failed ancestors):

```cpp
for (auto& [block_hash, block] : block_manager_.GetMutableBlockIndex()) {
  if (IdxFailed(&block) && block.GetAncestor(nHeight) == pindex) {
    block.nStatus &= ~(BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD);
    if (!m_commit_sink->OnReconsiderBlock(block)) { ... }
    ...
  }
}
for (::CBlockIndex* p = pindex; p != nullptr; p = p->pprev) {
  if (IdxFailed(p)) {
    p->nStatus &= ~(BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD);
    if (!m_commit_sink->OnReconsiderBlock(*p)) { ... }
    ...
  }
}
```

No step re-derives the status of blocks under the cleared ancestors that are not under `pindex`. `CheckBlockIndex` (regtest only) does not catch this: it asserts that descendants of a failed block are failed, not that a failed block has a failed ancestor or its own durable mark.

`coin_state_commit_sink_graft.cpp:515-529`: `OnReconsiderBlock` writes the cleared row and removes the `F` mark. Sibling rows are never touched.

`chain_persistence_graft.cpp:92-124`: on restart a block is failed only if its own row says so or its parent was failed during the walk.

The existing test `csm_candidate_tests::reconsider_descendant_clears_failed_ancestors` uses a single linear chain, so it does not exercise a sibling branch. No test reconsiders one branch and then restarts.

## Reproduction

None (no build toolchain). Suggested test, in `node_context_tests` style: mine P–A–B2a–B2b. Build B1a on A with less work and submit it. Run `InvalidateBlock(A)`, then `ReconsiderBlock(B1a)`. Assert that the tip is B1a and that B2b is FAILED. Restart the `NodeContext` on the same datadir. On current code, expect the tip to be B2b and B2b not FAILED, which shows the divergence.

## Recommendations

Make the durable record and the RAM state agree. Either:
- (a) when reconsider clears a failed ancestor, re-derive the status of every descendant of that ancestor, un-failing blocks that have no failed ancestor and no `F` mark of their own (RAM then matches what restart reproduces); or
- (b) keep upstream's RAM behavior and persist it: for each sibling subtree root under a cleared ancestor that stays failed, write its row with FAILED plus an `F` mark in the same reconsider step.

Pick the semantics the spec intends ("matching upstream" suggests (b)) and add a restart test with two branches under the failed block.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
