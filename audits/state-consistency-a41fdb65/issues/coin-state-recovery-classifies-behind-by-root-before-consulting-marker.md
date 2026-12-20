# Coin-state recovery picks the "behind" case by root equality before consulting the pending-connect marker

**Severity**: Info
**Impact**: An ordinary C4→C5 crash can be misclassified as "one behind" when the surplus block leaves the coin-state root equal to the grandparent's root. A miner can construct such a block. Recovery then replays the wrong journal and fails closed (LAST_RESORT, startup refused) instead of rolling back the surplus block named by the marker. This is fail-closed, not divergence. It is a verification gap in the "position identified by block identity" leaf.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/state_recovery.cpp` (`RecoverCoinState` lines 66-128 of the file)
**Found by agent:** sub-property-auditor, batch = security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed
**Violates security property:** `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/per-store-reconciliation-at-startup/coin-state-roll-to-committed-tip/position-identified-by-block-identity`
**In scope of audit?** Yes (crash at any point; recovery must restore or fail closed). The outcome is fail-closed, hence Info.

## Description

`RecoverCoinState` tests, in this order:
1. in sync: `Re == P.root`;
2. behind: `Re == parent(P).stateRoot`, then roll P's journal forward;
3. ahead: the marker names `(P.height+1, hash)`, then revert that block's journal.

Step 2 runs whenever the root matches the grandparent root, even when a pending-connect marker for `P.height+1` exists. When the marker is present, the disconnect protocol cannot produce that durable state: `Disconnect` never writes a marker, and `CommitConnect` erases it atomically. Step 2 also returns LAST_RESORT on failure without trying step 3.

So if a surplus block C on P satisfies `root(C) == root(parent(P))` and a crash lands between C4 and C5, recovery takes the behind branch. It applies P's journal forward onto state(C). `forward_placed` regenerates the allocator journal and compares it with the recorded one (`AllocJournalEq`). Because state(C)'s allocator differs (for example, the slot P allocated fresh is now on the free list), the comparison fails → CORRUPT → LAST_RESORT. The node refuses to start, although the marker identified the correct one-step rollback.

Reaching `root(C) == root(parent(P))` with a non-empty C requires C to undo P's tree changes exactly. For example, P spends a at slot i and creates b at slot j, and C spends b and re-creates a commitment equal to a at slot i. Before coinbase maturity no matured inserts move the root, so a miner holding the keys could do this. I did not confirm that the ledger accepts re-creating a previously spent commitment. If it does not, the case is unreachable.

The in-sync case (`root(C) == root(P)`) for empty blocks is safe. An empty block changes neither the tree nor the allocator (pending frees are promoted at the end of the block that freed them), so IN_SYNC is exact.

## Attack Scenario and Steps

1. A miner mines P (spends a, creates b) and then C (spends b, re-creates a at its old slot). Both are valid.
2. The victim node crashes after C's coin-state checkpoint (C4) and before the tip batch (C5).
3. On restart, recovery goes to the behind branch, the forward replay fails the allocator-journal equality, and the result is LAST_RESORT. The node refuses to start until the operator resyncs.

**Attack Requirements and Assumptions:** an environmental crash in a narrow window, plus a crafted block pair. Ledger acceptance of re-created commitments is unverified.

## Impact on Users

Startup refusal after an ordinary crash (liveness). There is no silent divergence: the deep check runs before replay, and the forward replay is journal-equality checked.

## Technical Details / Code Analysis

`node/src/chainstate/state_recovery.cpp` (file lines 101-126):

```cpp
  if (P.height > 0 && haveH && !hH.hashPrevBlock.IsNull()) {
    CBlockHeader hParent;
    if (ReadHeader(db, hH.hashPrevBlock, hParent) && Eq48(Re, hParent.stateRoot.data())) {
      if (ApplyJournalIs(db, eng, P.height, H.data(), P.root.data(), false)) { ... return REPAIRED_BEHIND; }
      return RecoveryResult::LAST_RESORT;
    }
  }
  uint64_t pc_height = 0;
  std::array<uint8_t, 32> pc_hash{};
  if (db.ReadPendingConnect(pc_height, pc_hash) && pc_height == P.height + 1) {
```

## Reproduction

None. Suggested `state_recovery_tests` case: build P and C as above on a durable `CoinState`, checkpoint at C, commit the tip at P with marker (P.h+1, C), and run `RecoverCoinState`. The expected result is REPAIRED_AHEAD.

## Recommendations

Consult the marker first. If a marker for `P.height+1` exists, attempt the ahead rollback. Use the behind branch only when no marker exists, because a disconnect never leaves one.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
