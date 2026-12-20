# Trailing replicas revert blocks without comparing the reverted root to the header, and can keep serving if the follow-up apply is blocked

**Severity**: Info
**Impact**: After a reorganization, the membership follower (and the producer's trailing replica) can be left at a reverted coin state that was never compared to any header `stateRoot`, while reporting itself healthy and serving membership proofs or witnesses from it. Every other revert path (main `Disconnect`, startup recovery, projection rollback) checks the reverted root against an authoritative value.
**Validation Status**: Plausible
**Location**: `node/src/node/frontier_state.hpp:87-152` (`OnTipAdvanced`, `OnReorg`), `:254-272` (`RevertOne`), `:72` (`CanServe`); `node/src/node/producer_trailing.hpp:61-120` (`CatchUpTo`, `OnReorg`), `:170-188` (`RevertOne`); `node/src/node/frontier_follower.cpp:169-174`
**Found by agent:** sub-property-auditor, batch = security-properties.md#the-checked-object-is-the-object-used
**Violates security property:** `security-properties.md#the-checked-object-is-the-object-used/agreement-checked-against-the-authoritative-value` (also `#light-client-served-state-matches-the-active-chain/membership-and-confirmation-data`)
**In scope of audit?** Yes

## Description

The sibling revert paths all compare the reverted coin-state root with an authoritative value:
- `BlockCommit::Disconnect`: `RevertPlaced` then `if (!RootEq(computed, parent_state_root32)) return STATE_MISMATCH;` (`block_commit.cpp:306-309`).
- `RecoverCoinState` → `ApplyJournalIs(..., revert=true)`: compares with the tip pointer root, which `RebuildBlockTreeFromSubstrate` ties to the index `stateRoot` (`state_recovery.cpp:55-58`, `chain_persistence_graft.cpp:~131`).
- `ProjectPlacedStateRoot`'s guard: `back == expected_back` (`node_context.cpp:5550`).

The trailing replicas discard the root:

```
// node/src/node/frontier_state.hpp:254-272   (producer_trailing.hpp:170-188 is identical)
  bool RevertOne() {
    std::vector<uint8_t> record;
    if (!m_blocks.GetRevertJournal(m_height, m_cur_hash, record)) { m_health = Health::Stalled; return false; }
    Word reverted_root{};
    if (m_trailing.RevertPlaced(record, reverted_root) != CoinStateStatus::OK) { m_health = Health::Stalled; return false; }
    uint256 parent;
    if (m_height > 1 && !m_blocks.GetParentHash(m_cur_hash, parent)) { ... }
    m_cur_hash = parent;
    --m_height;
    return true;            // reverted_root never compared
  }
```

`OnReorg` reverts to the fork height and checkpoints with no root check (`frontier_state.hpp:137-152`, `producer_trailing.hpp:103-120`). The only later check is the tail of `OnTipAdvanced` / `CatchUpTo`:

```
// frontier_state.hpp:105-133
    while (m_height < target) {
      if (!ApplyOne())
        return false;          // blocked input: returns WITHOUT setting Stalled and WITHOUT the root check below
      ...
    }
    ...
    if (m_height > 0) {
      Word header_root{};
      if (m_chain.GetStateRoot(m_height, header_root) && m_trailing.Root() != header_root) {   // skipped if unreadable
        m_health = Health::Stalled;
        return false;
      }
    }
```

`ApplyOne` returns false with health still `Ok` when the next block's state root, hash or placed block is not yet readable (`frontier_state.hpp:221-235`: it only records `m_blocked_at`). `FrontierFollower::OnReorg` runs `OnReorg` then `OnTipAdvanced` (`frontier_follower.cpp:169-174`). If the first forward apply after the reorg is blocked, the replica stays at the reverted height. `CanServe()` is true and `Prove` serves membership proofs from a state that no check has compared to `stateRoot` at that height.

What does bind the revert: `validate_placed_undo` (`indexed_engine_inc.hpp:340-399`) checks that every `Created` entry's commitment sits at its index, that every `Freed` index is empty and canonical, and that the allocator journal regenerates exactly. It does not bind the value of a `Freed` commitment, which is re-inserted from the journal. The journal record is a re-read of the same BlockDB value that the main chain's `Disconnect` already checked, protected by LevelDB checksums (`dbwrapper.cpp:248-249`). A wrong reverted state therefore needs a journal value that changed after the main chain verified it, or a replica whose pre-revert state was already wrong.

## Attack Scenario and Steps

No adversary-driven path identified. Environmental scenario:
1. The main chain reorganizes from branch A to B at fork height F. Main `Disconnect` verifies each A-block's journal against the parent root.
2. The follower's `OnReorg(F)` re-reads the same journals and reverts. Suppose a `Freed` commitment differs from what main verified (a journal value rewritten or rotted between the two reads in a way LevelDB's CRC does not catch, or the replica was already off). The replica reaches a state whose root ≠ `stateRoot(F)`.
3. `OnReorg` checkpoints it (`on_checkpoint` persists the cursor). `OnTipAdvanced` then hits a blocked `ApplyOne` (for example, the new branch's placed block is not yet readable) and returns early without the root check.
4. `getmembershipproof` serves proofs from the unchecked state until the next successful drive.

**Attack Requirements and Assumptions:**
- Needs an environmental fault after the main chain's check, or pre-existing replica divergence. Low likelihood.
- Light clients are told to verify proofs against an aggregate-attested root (`frontier_state.hpp:6-9`), which limits harm to served-data integrity.

## Impact on Users

Low or none in practice. The node may serve membership proofs, or build producer witnesses, from a replica state that no check has authenticated. Clients that verify against the aggregate reject them. The fold rejects a wrong witness. Restart's `Reconcile` catches the divergence (root vs header at the persisted height → `NeedRebuild`). It is recorded because it is the one revert path that skips the root comparison its siblings make.

## Technical Details / Code Analysis

See the Description. Note also that `OnTipAdvanced`'s final check is conditioned on `GetStateRoot` succeeding (`&&`), so an unreadable header root skips it instead of stalling.

## Reproduction

None. Confirming test (unit, against `FrontierState` with fake `IConfirmedChain` / `IDurableBlockSource`): build heights 1..5, apply to 5, then hand `RevertOne` a journal for height 5 whose single `Freed` entry has a different canonical commitment. Make `PlacedBlockByHash(h=5')` return false, then call `OnReorg(4)` + `OnTipAdvanced()`. Assert `CanServe()` is true while `Root() != stateRoot(4)`.

## Recommendations

In `RevertOne`, compare `reverted_root` with the parent's header state root (`m_chain.GetStateRoot(m_height - 1, ...)` / `m_data.StateRootByHash(parent, ...)`) and latch `Stalled` on mismatch or an unreadable root, as `ApplyOne` does for applies. Alternatively, run the root check unconditionally at the end of `OnReorg`, before the checkpoint.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
