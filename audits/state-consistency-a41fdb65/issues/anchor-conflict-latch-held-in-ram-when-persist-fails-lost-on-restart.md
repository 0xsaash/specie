# A failed anchor-conflict persist is only logged and the latch stays RAM-only, so a restart silently drops it

**Severity**: Low
**Impact**: After a storage fault while latching an anchor conflict (a Bitcoin-confirmed anchor contradicting this node's block), the node reports the conflict for the rest of the session but forgets it after a restart. Its finality-contest state then differs from the recorded inputs, and an operator alert that the node may be on a minority fork disappears silently.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` `NodeContext::RecordAnchorConflict()` lines 1387-1408; `NodeContext::Startup()` lines 696-705; `node/src/storage/block_db.cpp` `BlockDB::WriteAnchorConflicts()` lines 455-481
**Found by agent:** sub-property-auditor, batch = security-properties.md#consumption-of-the-anchoring-finality-floor
**Violates security property:** `security-properties.md#consumption-of-the-anchoring-finality-floor/floor-raise-preconditions` ("anchor conflicts are durably latched"); also `#durable-write-ordering-across-stores/durability-discipline-across-all-writes/relied-upon-writes-not-silently-dropped`
**In scope of audit?** Yes

## Description

The property paragraph lists "anchor-conflict latches" among the non-chain state that must be "a deterministic function of the active chain and those records, identical across restart". `RecordAnchorConflict` does three things in this order:

1. Appends the conflict to the in-RAM list `m_anchor_conflicts`.
2. Writes the whole list with `WriteAnchorConflicts`.
3. If that write fails, only logs an error.

RAM then holds a latch that disk does not. Two things keep the gap open:
- A later resubmission of the same anchor hits the dedupe check at the top of `RecordAnchorConflict` and returns before writing, so it never retries the persist.
- `Startup()` rebuilds `m_anchor_conflicts` from disk only.

So after a restart the latch is gone. `getfinalityinfo` reports `finality_contested=false`, and the `BuildWarnings` alert disappears.

The sibling `ClearAnchorConflict` uses the opposite and correct order: it writes to disk first and changes RAM only on success, returning a storage-error outcome otherwise. Floor raises also persist before changing RAM (`RaiseFinalityFloorLocked`). The latch path is the only anchoring record that changes RAM before durability and never withdraws the change.

## Attack Scenario and Steps

1. Anyone publishes on Bitcoin an anchor committing a block id that differs from this node's validated block at some height `H` ≤ tip, with enough burial. Anchors are permissionless, so this could be a competing chain's anchor or evidence that this node is on a minority fork.
2. `submitanchor` (operator or sidecar) classifies it as `Conflict`. `RecordAnchorConflictIfStillConflicting` → `RecordAnchorConflict` appends it to RAM.
3. The `blockdb` write fails (disk full or EIO). These are environmental faults in the threat model. The node logs "durable persist FAILED … would be LOST on restart" and keeps running. `submitanchor` still returns `status: "conflict"`.
4. The node restarts (operator restart, crash, or power loss). `Startup()` reads the persisted conflicts, which do not include `H`, so the latch is gone.
5. Resubmitting the same evidence before the restart cannot repair this, because the dedupe check returns early.

**Attack Requirements and Assumptions:**
- A storage fault at the moment of latching. This is in scope (the environment adversary).
- No attacker control of the node is needed. The conflicting anchor is permissionless input.

## Impact on Users

Fork choice and the floor are not affected: conflicts only raise alerts. But the operator signal that the Bitcoin-anchored finality record contradicts this node's chain is lost across restart. The state the node reports differs between "before restart" and "after restart" for the same recorded inputs, which is the exact replay-equivalence the property requires for anchor-conflict latches. An operator who restarts the node (for example to clear the disk problem that caused the write failure) sees a clean `getfinalityinfo` and has no reason to run the conflict runbook.

## Technical Details / Code Analysis

`node/src/node/node_context.cpp` lines 1387-1408:
```cpp
void NodeContext::RecordAnchorConflict(const AnchorConflict& c) {
  static constexpr size_t kMaxConflicts = 256;
  std::lock_guard<std::mutex> acl(m_anchor_conflict_mu);
  for (const auto& existing : m_anchor_conflicts) {
    if (existing.height == c.height && existing.anchored_id == c.anchored_id && existing.btc_txid == c.btc_txid)
      return;                                   // dedupe: a re-submission never retries the persist
  }
  if (m_anchor_conflicts.size() >= kMaxConflicts)
    return;
  m_anchor_conflicts.push_back(c);              // RAM first
  if (m_db) {
    ...
    if (!m_db->WriteAnchorConflicts(to_write)) {
      LOG_ERROR("ANCHOR CONFLICT at Specie height {}: durable persist FAILED — the alert is retained in "
                "memory for this session but would be LOST on restart; investigate storage.",
                c.height);
    }                                           // no rollback, no retry, no degraded flag
  }
}
```

`node/src/node/node_context.cpp` lines 696-705 (`Startup`): `m_anchor_conflicts` is rebuilt only from `ReadAnchorConflicts`.

Compare `ClearAnchorConflict` (lines 1455-1484), which writes first and returns `{…, storage_error=true, …}` without touching RAM on failure.

## Reproduction

None yet (no compiler in this container). Confirming test using the existing seam `BlockDB::m_test_fail_writes` (`block_db.cpp` line 474), in a `node_context_tests` case:
1. Start a regtest `NodeContext`, configure the SPV chain, and call `RecordAnchorConflictIfStillConflicting` for a conflicting id at height ≤ tip (or call `RecordAnchorConflict` directly), with `m_test_fail_writes = true`.
2. Assert `GetAnchorConflicts()` contains it.
3. Restart the `NodeContext` on the same datadir and assert `GetAnchorConflicts()` is empty. The test passes today, which demonstrates the loss.
Also confirm that calling `RecordAnchorConflict` again with the same record and writes re-enabled does not persist it, because of the dedupe return.

## Recommendations

Persist before mutating RAM, mirroring `ClearAnchorConflict`. On write failure, either refuse to latch and return a storage-error outcome to `submitanchor`, or keep the RAM entry and mark it "unpersisted" so the next call (including a dedupe hit) retries the write. Optionally, escalate a persistent failure to a degraded or fatal state.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
