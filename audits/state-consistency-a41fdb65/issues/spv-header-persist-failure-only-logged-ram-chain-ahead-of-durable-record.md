# A failed SPV-header persist is only logged; the headers stay in RAM, and resubmitting them never retries the write

**Severity**: Info
**Impact**: After a storage write fault in `SubmitBtcHeaders`, the node's in-memory Bitcoin SPV chain runs ahead of its durable record for the rest of the session. Anchor depths, floor raises and conflict latching are decided against headers that a restart will not reproduce. Headers persisted later above the gap are unreachable on reload until the sidecar re-feeds the missing ones.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` `SubmitBtcHeaders()` lines 1559-1596; `node/src/storage/block_db.cpp` `WriteBtcSpvHeaders()` lines 552-569; `node/src/anchor/spv_chain.cpp` `AddHeader()` lines 95-97 (Duplicate); `node/src/node/node_context.cpp` `RestorePersistedBtcSpvLocked()` 1509-1530
**Found by agent:** sub-property-auditor, batch = security-properties.md "Durable write ordering across stores" children (C: Durability discipline across all writes)
**Violates security property:** `security-properties.md#durable-write-ordering-across-stores/durability-discipline-across-all-writes/relied-upon-writes-not-silently-dropped`
**In scope of audit?** Yes. The property lists the Bitcoin SPV header chain among the external inputs whose derived state "must be a deterministic function of the active chain and those records, identical across restart". The environment (IO errors, full disk) is in the adversary set.

## Description

`SubmitBtcHeaders` adds each header to the RAM SPV chain first and then persists the accepted ones in one batch. If the batch write fails, it only logs:

```cpp
// node_context.cpp:1559-1596 (abridged)
for (const auto& h : headers) {
  const auto acc = m_btc_spv->AddHeader(h, now);          // RAM mutation, not rolled back
  if (acc == Accepted) { ++accepted; ... to_persist.push_back(rec); continue; }
  if (acc == Duplicate) { ++accepted; continue; }          // never re-persisted
  break;
}
if (m_db && !to_persist.empty() && !m_db->WriteBtcSpvHeaders(to_persist)) {
  LOG_ERROR("Bitcoin-anchoring: failed to persist {} SPV header(s) to BlockDB", to_persist.size());
}
UpdateFloorBackingLocked();
return accepted;
```

`WriteBtcSpvHeaders` (block_db.cpp:552-569) catches `dbwrapper_error` and returns false. After a failure:

1. The RAM chain holds headers that are not on disk. `RecordAnchorConflict`'s sibling issue has the same shape for conflicts.
2. A resubmission of the same headers returns `Accept::Duplicate` (spv_chain.cpp:96-97), which is counted as accepted but not added to `to_persist`. The write is never retried in this session.
3. Later headers that build on the lost ones are persisted, keyed `'S'||height||hash`. On restart, `RestorePersistedBtcSpvLocked` replays in key order, and `AddHeader` rejects everything above the gap as an orphan. The durable record past the gap is unreachable.
4. In the meantime, `submitanchor` derives confirmation depth from the RAM chain. A floor raise justified by an undurable header can be persisted (`WriteFinalityFloorRecord` is a separate small write), and so can a conflict latch.

Which LevelDB failures leave the database writable:
- A sync failure is sticky: LevelDB records a background error, every later BlockDB write fails, and the next connect halts the node. That bounds the session window.
- A failure in `log_->AddRecord` is not sticky (db_impl.cc:1227-1243). Large SPV batches (up to thousands of 80-byte headers) exceed LevelDB's 64 KiB write buffer and are written unbuffered inside `AddRecord`, so ENOSPC on such a batch leaves the DB writable for the later small floor-record write once space frees.

## Attack Scenario and Steps

Environment fault plus the normal sidecar feed:

1. The disk is nearly full. The sidecar submits a large header batch through `submitbtcheaders`. `AddRecord` fails with ENOSPC (not sticky), and the node logs an error. The RAM SPV tip has advanced by k headers.
2. Space frees up (log rotation or another process). The sidecar submits the next headers. They are accepted on top of the RAM-only ones and persisted. The resubmitted overlap is `Duplicate` and is not persisted.
3. `submitanchor` for an anchor buried in the lost headers reaches the required depth on the RAM chain. The floor record (Specie height, block id, BTC block hash) is persisted.
4. The node restarts. Its SPV view is truncated at the gap. `UpdateFloorBackingLocked` returns early because the SPV tip is below the backing block plus `need`, so the floor is neither confirmed nor flagged unbacked. Anchor depths are computed against the shorter chain until the sidecar re-feeds from the gap.

**Attack Requirements and Assumptions:**
- Requires a non-sticky write fault on a BlockDB SPV batch. No adversary input is needed beyond normal header feeding.
- Self-heals once the sidecar re-feeds from the node's reported SPV tip after restart. The floor value itself is durably recorded and stays.

## Impact on Users

Before restart, the node's SPV view (and every depth decision based on it) is not a function of its durable records. After restart, it differs from what the node used before the restart until the sidecar re-feeds. Floor-backing evaluation is suspended during that time. There is no consensus state divergence. Info, as a sibling of `anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart` (Low).

## Technical Details / Code Analysis

See the excerpts above. The SPV view is RAM-first. The persist result is not propagated (the function returns the accepted count regardless). Dedupe at `AddHeader` prevents retrying the persist, and reload depends on parent linkage, which turns one lost batch into a truncated durable chain.

## Reproduction

None (no build environment). Suggested `node_context_tests` case:
1. Configure the SPV chain.
2. Set `BlockDB::m_test_fail_writes` and submit headers 1..10.
3. Clear the fault and submit headers 1..20.
4. Restart and assert the SPV tip. Expected today: the reloaded tip is at the checkpoint, because headers 11..20 are orphaned by the missing 1..10. The RAM tip before restart was 20.

## Recommendations

On a failed `WriteBtcSpvHeaders`, either:
- roll the accepted headers out of the RAM chain and return an error, so the sidecar retries; or
- latch an "SPV view not durable" state that blocks floor raises and conflict latching, and make `Duplicate` headers that are absent from the durable record eligible for re-persist.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
