# Eligible interior blocks are never re-offered as candidates when the tip retreats below them, so a skipped leaf leaves the node on a lower-work tip

**Severity**: Low
**Impact**: After a failed reorganization or a restart, the node can settle on a fork point or on a prefix of a failed branch even though an eligible, heavier block on its previous branch is available. This violates the node's own candidate-completeness and best-chain invariants. The only trigger needed on that branch is a non-MATCH admission verdict (or a coverage withhold) on the branch's leaf. While the leaf stays unselectable, the node does not return to the branch the rest of the network follows.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chainstate_manager.cpp` (`SeedCandidatesAfterRecovery` lines 699-716; `TrySwitchToNewTip` line 653; `ConnectFromFork` lines 532-534; `InvalidBlockFound` line 595; `FindMostWorkCandidate` lines 1296-1310 and 1311-1328; `AdmissionVerdictFor` lines 1272-1280; `CheckBlockIndex` lines 338-345); `node/src/node/node_context.cpp` (`Startup` lines 661-662; `VerifyBlockRootsForAdmission` lines 3881-3913; `GetBlockBody` lines 3153-3190)
**Found by agent:** sub-property-auditor, batch = security-properties.md#active-tip-and-best-header-selection/candidate-set-completeness (with #active-tip-and-best-header-selection/fork-choice-rule)
**Violates security property:** `security-properties.md#active-tip-and-best-header-selection/candidate-set-completeness` (also `#active-tip-and-best-header-selection/fork-choice-rule`)
**In scope of audit?** Yes. The active tip is listed derived state. The adversary set includes a miner with real proof of work (who supplies a heavier branch that fails at connect) and the environment (crashes, a corrupt body record).

## Description

CSM-STATE-MACHINE.md §5 invariant 1 requires: "Every block that is fully connectable (own body and whole ancestry to genesis bodied), available (covered, and parked neither as reconstruct-failed nor coverage-stalled), forking at or above the finality floor (invariant 9), and carrying at least as much work as the active tip MUST be in the candidate set." Invariant 2 requires the tip to be the maximum-work such chain. `rule:forkchoice` says fork choice compares work "across connectable prefixes".

Two facts combine to break this.

**1. Candidate membership is leaf-oriented whenever the tip retreats.** During normal forward operation, every block is offered when its body arrives (`ReceivedBlockTransactions` → `TryAddBlockIndexCandidate`). `PruneCandidates` later drops it once the tip passes it. When the tip later moves back below such a block, only a leaf or the old tip is re-offered:

- `TrySwitchToNewTip` (line 653) re-adds only the old tip before it disconnects to the fork: `if (is_reorg) AddTipCandidate(const_cast<::CBlockIndex*>(pindexOldTip));`. The blocks between the fork and the old tip are not re-added.
- `InvalidBlockFound` (line 595), reached when the new branch fails at connect, re-adds only `pindex->pprev`, which is the current tip.
- `SeedCandidatesAfterRecovery` (lines 708-714) adds only non-failed leaves:

```cpp
// chainstate_manager.cpp:708-714
std::set<const ::CBlockIndex*> has_children;
for (const auto& [hash, block] : block_manager_.GetBlockIndex())
  if (block.pprev && !IdxFailed(&block)) has_children.insert(block.pprev);
for (auto& [hash, block] : block_manager_.GetMutableBlockIndex()) {
  if (has_children.find(&block) == has_children.end() && !IdxFailed(&block))
    AddTipCandidate(&block);
}
```

(`InvalidateBlock` is the exception: it re-offers every off-chain block with work at least `pindex->pprev`'s through `fork_candidates`.)

**2. The selection walk reaches interior blocks only through a candidate above them, and a non-MATCH leaf hides them.** `FindMostWorkCandidate` evaluates the admission verdict starting with the candidate itself. On a non-MATCH verdict it skips the whole branch for this pass. This is deliberate: §1c says "a pass-local skip, never a candidate-set removal".

```cpp
// chainstate_manager.cpp:1296-1310
for (::CBlockIndex* pindexTest = pindexNew;
     pindexTest && !block_manager_.ActiveChain().Contains(*pindexTest);
     pindexTest = pindexTest->pprev) {
  ...
  if (!fFailedChain && !fMissingData && !fUncovered && !fReconstructFailed && !fCoverageStalled
      && AdmissionVerdictFor(pindexTest) != specie::chainstate::AdmissionVerdict::MATCH) {
    skipped_deferred.insert(pindexNew);
    fDeferBranch = true;
    break;
  }
```

If the leaf `Y` is TORN (its own stored body does not read back or does not hash to `payloadRoot`) or DEFER, the walk stops at `Y`. Its ancestors `X`, `W` (each eligible, MATCH, more work than the tip) are not candidates, so nothing selects them. The coverage blocker behaves the same way: when `Y` is uncovered, the walk removes `Y` and records only `Y` in `m_coverage_pending` (lines 1314-1326, `pindexTest == pindexNew`). `X` is recorded nowhere.

The admission verdict is memoized only on MATCH and only for blocks the selection walk has visited in this process (`m_admission_matched` is RAM-only and starts empty). Blocks of the startup-recovered active chain have never been through `AdmissionVerdictFor`. When such a block becomes a leaf again, it is re-verified from disk:

```cpp
// node_context.cpp:3887-3889
if (!GetBlockBody(index.GetBlockHash().ToString(), bb, gh))
  return (index.nStatus & BLOCK_HAVE_DATA) ? V::TORN : V::DEFER;
```

`GetBlockBody` serves from the RAM `m_blockindex` cache only for blocks indexed in this session (`IndexConfirmedBlock`). Recovered-chain blocks are read from the body store.

The spec's argument that leaf seeding is enough (§6: "candidate re-seeding scans every non-failed leaf of the reconstructed tree, and `select` independently withholds any candidate whose ancestry still lacks a durable body") only covers a blocker *below* the leaf. It does not cover a blocker *at* the leaf, where the eligible prefix lies under a leaf that selection skips or removes.

The code's own self-check flags this state. `CheckBlockIndex` (lines 338-345) asserts that every block with no failed, missing-data, uncovered, reconstruct-failed or stalled ancestor, not below the floor, and sorting at or above the tip is in the candidate set. `X` meets every condition, so the assertion would fire. On live nodes the check is vacuous (see `checkblockindex-stall-check-vacuous-genesis-not-connectable`) and off by default outside regtest, so nothing detects the state.

## Attack Scenario and Steps

Scenario A (live, failed reorg):
1. The node restarts onto the active chain `... F → ... → W → X → Y` (tip `Y`). None of these blocks is in `m_admission_matched`.
2. The environment damages `Y`'s body record after startup (bit rot or a misdirected write; the startup tip-body check at `node_context.cpp:648-659` ran before the damage). `Y` stays the tip, so nothing reads the body again.
3. A miner publishes branch `B` from `F` with more cumulative work than `Y`. `B1` carries a valid header and payload binding but an invalid state transition, so it passes the selection-time admission check (which does not check `stateRoot`) and fails at connect.
4. `ActivateBestChain` → `TrySwitchToNewTip(Bk)`: `AddTipCandidate(Y)`, disconnect `Y`, `X`, `W`, ... to `F`, connect `B1` → `REJECT_INVALID` → `InvalidBlockFound(B1)` condemns `B` and re-adds `F`. The result is `INVALID_RETRY`.
5. `FindMostWorkCandidate`: candidate `Y` → `AdmissionVerdictFor(Y)` reads the damaged body → `TORN` → skipped. The next candidate is `F`, which is the tip, so the loop exits.
6. The node now sits at `F`. `W` and `X` are fully connectable, covered and heavier than `F`, but they are not candidates. New blocks `Z` on `Y` from the honest network DEFER at admission (their maturity window includes `Y`'s unreadable body), so they never pull the node back either. Without the reorg attempt, the node would have stayed at `Y` or at `X`.

Scenario B (restart):
1. The node is on `Y`. A reorg toward a heavier branch is in progress, or a reorg failed and the node is reconnecting the old branch.
2. The process crashes after some `DisconnectTip` commits. The committed tip is `W` (below `X`), or a connected prefix `B2` of a branch whose `B3` was marked failed.
3. At restart, never-connected blocks have no index rows (see `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart` for the row-writer inventory). `X` and `Y` have rows. `SeedCandidatesAfterRecovery` seeds `Y` (a leaf), and `B2` if its child `B3` is failed. It does not seed `X`.
4. `Y` is not on the recovered active chain, so it is not in `m_coverage_latched` and is re-gated. If `Y` is uncovered at restart, or TORN/DEFER as in scenario A, selection removes or skips `Y`. The node stays at `W` or `B2`, although `X` is eligible and heavier.

**Attack Requirements and Assumptions:**
- A non-MATCH verdict (or a coverage withhold) at the leaf. In scenario A this needs a local body fault on the leaf (the environment adversary). In scenario B it needs either that, or a coverage regression across restart for a block that is not on the recovered active chain.
- For scenario A, a miner who can produce a branch heavier than the honest tip from the fork point that fails at connect. This needs real proof of work, which is in the threat model. Alternatively a crash mid-reorg (scenario B).
- The outcome is a node that sits on a lower-work tip than its own rules select. Its derived coin, bridge and history state are consistent with that lower tip. No state is silently corrupted. Fork choice, a listed piece of derived state, diverges from what an identically-fed node without the event would select.

## Impact on Users

The affected node stays on the fork point (or on the valid prefix of an attacker's failed branch) instead of the heavier honest chain. It serves that state to light clients and RPC users, and builds templates on it. It does not recover by itself: honest blocks built on the skipped leaf keep DEFERring. The operator sees no fatal error or warning that says fork choice is stalled. The rate-limited DEFER warning names an unreadable ancestor body, but nothing says that eligible heavier blocks are missing from the candidate set.

## Technical Details / Code Analysis

Re-add sites when the tip moves down (`chainstate_manager.cpp`):

```cpp
// 418-419 (FAILED-tip rollback): parent only
active_tip_candidates_.Remove(failed_tip);
if (failed_tip->pprev) AddTipCandidate(failed_tip->pprev);

// 653 (reorg): old tip only
if (is_reorg) AddTipCandidate(const_cast<::CBlockIndex*>(pindexOldTip));

// 595 (connect INVALID): parent of the failed block only (the current tip)
if (pindex->pprev) TryAddBlockIndexCandidate(pindex->pprev);
```

Pruning removes every block with less work than the tip once the tip advances (lines 1336-1342, `RemoveWorseThan`). So after the forward connect of `W → X → Y`, `W` and `X` are no longer candidates, and nothing puts them back when the tip drops below them.

Coverage arm (lines 1314-1326): with `pindexNew == pindexTest == Y`, the loop body `for (pindexFailed = pindexNew; pindexFailed != pindexTest; ...)` does not execute. Only `Y` is inserted into `m_coverage_pending`, and `ReconsiderCoverage` re-offers only `Y`.

By comparison, upstream Bitcoin keeps every block with `HaveNumChainTxs` and work at least the tip's in `setBlockIndexCandidates` at load (`LoadBlockIndex` inserts all of them, not only leaves). Upstream's old-tip re-add is enough there only because a previously connected block cannot later fail selection for a local reason. Specie adds local, pass-local skips (TORN/DEFER), coverage and session-scoped latches, so that premise no longer holds.

## Reproduction

None (no build tools in this container). Suggested unit test in `csm_candidate_tests` / `reorg_sim_tests`:
1. Build chain `G..F..W..X..Y` as the recovered active chain (`SeedCandidatesAfterRecovery`). Use a stub sink whose `VerifyRootsForAdmission` returns `TORN` for `Y` and `MATCH` otherwise, and whose `OnConnect` returns `REJECT_INVALID` for `B1`.
2. Add a heavier branch `F → B1..Bk` with bodies and call `ActivateBestChain`.
3. Assert that the tip ends at `X` (expected). The current code leaves it at `F`. Calling `SetCheckBlockIndex(true)` with the default test sink (`HasConnectableBody` true) makes the fork-choice-stall assertion fire on `W`/`X`.

For scenario B, `crash_matrix_test` with a crash point after the second `DisconnectTip` commit in a reorg, followed by a restart with a gate stub that reports `Y` uncovered, should show the tip held at `W`.

## Recommendations

When the tip retreats below a previously active branch, re-offer that branch's interior. Either:
- in `TrySwitchToNewTip`, call `TryAddBlockIndexCandidate` on every block between the fork and the old tip, not just `AddTipCandidate(oldTip)`; or
- in `SeedCandidatesAfterRecovery`, offer every non-failed block with a connectable body and work at least the tip's (as upstream `LoadBlockIndex` does), not only leaves.

`PruneCandidates` will remove the extras on the next forward step. In `FindMostWorkCandidate`'s skip and coverage-removal arms, also re-offer `pindexTest->pprev` (or every block from `pindexTest->pprev` down to the active chain) through the door, so a skipped or withheld leaf never hides its eligible ancestors. Update CSM-STATE-MACHINE.md §6's leaf-seeding argument to cover blockers at the leaf.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
