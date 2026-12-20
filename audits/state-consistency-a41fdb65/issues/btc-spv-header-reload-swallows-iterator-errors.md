# Persisted Bitcoin SPV headers are reloaded with iterator errors and malformed records silently skipped

**Severity**: Low
**Impact**: A storage read fault or corruption in the `S` band of BlockDB makes the node restart with a silently truncated Bitcoin SPV view. Anchor depths, floor-backing status and future floor raises then differ from what the node's durable records imply, and nothing fails closed.
**Validation Status**: Plausible
**Location**: `node/src/storage/block_db.cpp` (`ReadBtcSpvHeaders` lines 571-595); `node/src/node/node_context.cpp` (`RestorePersistedBtcSpvLocked` lines 1509-1530, called from `Startup` line 716)
**Found by agent:** sub-property-auditor, batch = security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed
**Violates security property:** `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline/startup-ordering/fresh-versus-lost-store-distinction` (also `#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart`)
**In scope of audit?** Yes. The SPV headers are a recorded external input, and the property requires that non-chain state be a deterministic function of the chain plus durable records, identical across restart.

## Description

The other BlockDB scans used at startup report incomplete enumeration, and their callers refuse or warn:
- `ReadAllIndexEntries`: `complete=false` on `GetKey`/`GetValue` failure or `it->HasError()`, and the rebuild refuses.
- `ReadFailedMarks`: same flag; logged.
- `CheckFormatVersion`: StorageError, and startup refuses.

`ReadBtcSpvHeaders` has no completeness signal and never checks `it->HasError()`:
- an undecodable key is skipped with `continue`;
- a value that is not 80 bytes is skipped with `continue`;
- a LevelDB iterator error (I/O error, or a corrupted block under `paranoid_checks`) ends the loop silently.

`RestorePersistedBtcSpvLocked` then replays whatever was returned. Because `AddHeader` needs the parent, every header above the first missing one is rejected as an orphan. The node starts with an SPV tip below the one it had durably recorded, and it neither logs the loss nor refuses to start.

## Attack Scenario and Steps

1. The node has persisted SPV headers up to Bitcoin height H, and the floor was raised using an anchor at depth d on that chain.
2. Disk corruption or an I/O error hits the SST block that holds `S` keys between heights H-k and H.
3. On restart, `ReadBtcSpvHeaders` returns headers up to H-k-1 and ends without an error. `RestorePersistedBtcSpvLocked` replays them. `UpdateFloorBackingLocked` returns early because the SPV tip is below the backing anchor plus `need`. The floor stays as persisted, but its backing is unevaluated, and every anchor depth (`BtcAnchorDepth`, used by `submitanchor`) is computed against the truncated chain until the sidecar re-feeds the lost headers.

**Attack Requirements and Assumptions:** an environmental storage fault, which is in the property's adversary set. No remote control is needed.

## Impact on Users

The persisted floor is not lowered, so finality is not undone. However:
- floor-backing alerts and anchor-depth answers after restart differ from the pre-restart values;
- floor raises and conflict latches that depend on depth are delayed or evaluated differently, depending on when the sidecar resubmits headers.

This breaks the restart-determinism clause for recorded external inputs without any fail-closed signal.

## Technical Details / Code Analysis

`node/src/storage/block_db.cpp:571-595`:

```cpp
void BlockDB::ReadBtcSpvHeaders(std::vector<BtcSpvHeaderRecord>& out) const {
  out.clear();
  std::unique_ptr<CDBIterator> it(m_impl->db.NewIterator());
  ...
  for (; it->Valid(); it->Next()) {
    std::string k;
    if (!it->GetKey(k))
      continue;
    if (k.size() != 1 + 8 + 32 || k[0] != 'S')
      break;
    Bytes v;
    if (!it->GetValue(v) || v.size() != 80)
      continue;
    ...
  }
}
```

Compare `ReadAllIndexEntries` (lines 321-324) and `ReadFailedMarks` (lines 637-640), which both check `m_test_iter_read_fail || it->HasError()`.

## Reproduction

None (no build environment). Suggested test: persist SPV headers, then use `TestSetIteratorReadFail`-style injection (extend it to this scan) or a `leveldb::Env` fault seam on the SST read. Restart, and check that `Startup` either refuses or logs and marks the SPV view degraded instead of resuming at a lower tip.

## Recommendations

Give `ReadBtcSpvHeaders` a `complete` out-parameter that is set false on `GetKey`/`GetValue` failure, a wrong value size, or `it->HasError()`. On an incomplete read, `Startup` should refuse, or at least latch an "SPV view degraded" state that blocks floor raises and conflict latching until the view is rebuilt.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
