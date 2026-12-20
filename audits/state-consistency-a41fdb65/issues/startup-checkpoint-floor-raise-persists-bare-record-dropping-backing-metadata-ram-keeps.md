# The startup checkpoint floor raise writes a bare-height floor record, dropping the Bitcoin backing metadata that RAM keeps

**Severity**: Info
**Impact**: After a node restarts with a shipped weak-subjectivity checkpoint above its persisted, Bitcoin-anchored floor, the run reports the floor's Bitcoin backing (`floor_backing_status`, `floor_unbacked`, the FINALITY FLOOR UNBACKED warning) from the old anchor. The durable record no longer holds that anchor, so the next restart reports `"none"`. The floor height is the same in both runs.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` `Startup` 667-777 (reads the record at 669, loads the backing metadata into RAM at 709-717, writes `WriteFinalityFloor(floor0)` at 773); `node/src/storage/block_db.cpp` `WriteFinalityFloor` 438-442 and `WriteFinalityFloorRecord` 390-413; consumers `node/src/node/node_context.cpp` `UpdateFloorBackingLocked` 1484-1507 and `BtcFloorBackingStatus` 1640-1650, `node/src/rpc/node_rpc.cpp` 3046-3047 (`getfinalityinfo`) and 3565 (warnings)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Durability discipline across all writes" leaves (D: Paired records written atomically)
**Violates security property:** `security-properties.md#durable-write-ordering-across-stores/durability-discipline-across-all-writes/paired-records-written-atomically` ("floor and its backing metadata"); also `#determinism-and-replay-equivalence-of-derived-state/recorded-external-inputs-determine-non-chain-state` ("restart, recovery and rebuild reproduce the values the node acted on")
**In scope of audit?** Yes, as a hint-quality finding. The scope lists "the node's consumption of the anchoring/finality floor", and the property requires floor-derived state to be identical across restart. No fork-choice or floor decision reads the backing metadata today; only operator-facing status does.

## Description
The finality floor and the Bitcoin anchor that justified it are one 112-byte LevelDB record (`FinalityFloorRecord`: height, Specie block hash, BTC block height, BTC block hash, BTC txid). The anchored raise path `RaiseFinalityFloorLocked` writes the whole record before it updates RAM, as this sub-property requires.

`Startup` has a second writer. When the shipped checkpoint `nAnchorFloorHeight` (`ws_floor`) is above the persisted floor, it persists the higher floor through the legacy `WriteFinalityFloor(height)`. That call builds a `FinalityFloorRecord` with only `height` set, so the identity and every Bitcoin-anchor field are written as zero. Earlier in the same `Startup` block the code has already copied the old record's anchor into RAM (`m_floor_has_btc_anchor`, `m_floor_btc_block_height`, `m_floor_btc_block_hash`, `m_floor_btc_txid`) and has not cleared it.

The two copies of the pair now disagree:
- RAM: floor = `ws_floor`, backed by the old Bitcoin anchor (which justified a lower Specie height).
- Disk: floor = `ws_floor`, no anchor, no identity.

On the next restart `has_btc_anchor` reads false, so `m_floor_has_btc_anchor` stays false. `BtcFloorBackingStatus` then returns `"none"`, and `UpdateFloorBackingLocked` never evaluates the floor as unbacked. The node recorded no new external input between the two runs, yet the status changes.

## Attack Scenario and Steps
This needs no attacker: an operator upgrade and a restart are enough.
1. A node runs with no shipped checkpoint, or a low one. `submitanchor` (or the sidecar) raises its floor to height `F1` with Bitcoin anchor `A` (block hash `Hb`, txid `T`). The record `{F1, id, Hb, T}` is persisted.
2. The operator upgrades to a release whose `nAnchorFloorHeight = W > F1` and restarts.
3. `Startup` reads `{F1, ..., Hb, T}`, sets `m_floor_has_btc_anchor = true` and `m_floor_btc_block_hash = Hb`, computes `floor0 = W`, and writes `WriteFinalityFloor(W)`, i.e. `{W, 0, 0, 0, 0}`.
4. During this run, `getfinalityinfo` reports `floor_backing_status` as `backed`, `unbacked` or `awaiting-spv-catchup`, judged on `Hb`. If `Hb` is reorganized out on Bitcoin, the node logs FINALITY FLOOR UNBACKED and sets `floor_unbacked = true`, which `BuildWarnings` surfaces.
5. The operator restarts (no new anchors or headers). `Startup` reads `{W, 0, ...}`: `has_btc_anchor = false`. `getfinalityinfo` now reports `floor_backing_status = "none"` and `floor_unbacked = false`, and the warning disappears.

**Attack Requirements and Assumptions:**
- No adversary is needed. Raising the shipped checkpoint in a release is an expected operation.
- The divergence lasts until the next anchored floor raise, which writes a full record.
- If the bare-height write fails (it is log-only), the old record survives and the RAM and disk copies agree. The bug needs the write to succeed.

## Impact on Users
Operators who use the backing status or the warning to decide whether to investigate a Bitcoin reorganization under their floor get different answers before and after a restart with identical recorded inputs. An UNBACKED alert raised in one run silently disappears after a restart. Floor height, fork choice and block validity are unaffected, so the severity is Info.

## Technical Details / Code Analysis
`node/src/node/node_context.cpp` (Startup), lines 667-670, 707-717 and 770-777:
```cpp
  {
    specie::storage::BlockDB::FinalityFloorRecord persisted_rec;
    if (!m_db->ReadFinalityFloorRecord(persisted_rec) && m_db->HasFinalityFloorKey()) {
    ...
    {
      LOCK(::cs_main);
      if (persisted_rec.has_btc_anchor) {
        m_floor_has_btc_anchor = true;
        m_floor_btc_block_height = persisted_rec.btc_block_height;
        std::memcpy(m_floor_btc_block_hash.begin(), persisted_rec.btc_block_hash.data(), 32);
        std::memcpy(m_floor_btc_txid.begin(), persisted_rec.btc_txid.data(), 32);
        m_floor_btc_min_confs = IsRegtest() ? 1 : 6;
      }
      RestorePersistedBtcSpvLocked();
      UpdateFloorBackingLocked();
    }
    ...
    const uint64_t floor0 = persisted_floor > ws_floor ? persisted_floor : ws_floor;
    if (floor0 > 0) {
      m_chainstate->SetFinalityFloor(static_cast<int64_t>(floor0));
      if (floor0 > persisted_floor && !m_db->WriteFinalityFloor(floor0)) {
        LOG_WARN("could not persist the checkpoint-raised finality floor {} — ...", floor0);
      }
    }
```

`node/src/storage/block_db.cpp` lines 438-442 (the legacy writer zeroes everything but the height):
```cpp
bool BlockDB::WriteFinalityFloor(uint64_t height) {
  FinalityFloorRecord rec;
  rec.height = height;
  return WriteFinalityFloorRecord(rec);
}
```
`WriteFinalityFloorRecord` (390-413) writes `v(kRichFloorBytes, 0)` and copies the identity and anchor fields only when `has_identity` / `has_btc_anchor` are set. `ReadFinalityFloorRecord` derives `has_btc_anchor = !IsAllZero32(btc_block_hash)`, so the rewritten record reads back with no anchor.

Compare the anchored writer, `RaiseFinalityFloorLocked` (1293-1318). It persists the full record first, then sets the RAM floor and the RAM backing fields from the same values, so its RAM and disk copies always agree.

Consumers of the RAM pair: `UpdateFloorBackingLocked` (1484-1507) returns early with `m_floor_unbacked = false` when `!m_floor_has_btc_anchor`, otherwise checks `m_btc_spv->Depth(m_floor_btc_block_hash)`. `BtcFloorBackingStatus` (1640-1650) returns `"none"` when `!m_floor_has_btc_anchor`. Both are exposed by `getfinalityinfo` (node_rpc.cpp 3046-3047) and `BuildWarnings` (3565).

Production floor raises without an anchor (`RaiseFinalityFloorEx`) are reached only from the test harness `node_run_main.cpp`, so the startup checkpoint write is the only production writer that splits the pair.

## Reproduction
None (no toolchain in this container). To confirm with `node_context_tests`:
1. Start a regtest node with no checkpoint and raise the floor through `RaiseFinalityFloorForBtcAnchor` at height `F1` with a mock SPV chain.
2. Restart it with chain params where `nAnchorFloorHeight = W > F1` and `anchorFloorRoot = root_at(W)`.
3. Assert that `BtcFloorBackingStatus()` is not `"none"`.
4. Restart again with the same params and no new inputs. `BtcFloorBackingStatus()` returns `"none"`, and `ReadFinalityFloorRecord` shows `has_btc_anchor == false`.

## Recommendations
Make the two copies agree by choosing one policy and applying it to both:
- Either have the startup raise write a full `FinalityFloorRecord` that carries the persisted anchor fields forward (and the identity of the block at `floor0` when the tip covers it), so disk matches what RAM reports.
- Or clear the RAM backing fields whenever the floor is raised by a non-anchor source, so RAM matches the bare record.

Retiring the legacy `WriteFinalityFloor(height)` overload would stop it from silently zeroing the paired fields.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
