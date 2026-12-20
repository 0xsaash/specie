# After a Bitcoin reorganization moves the floor's anchor into another Bitcoin block, the node never records the new backing, so the floor stays "unbacked" despite valid evidence

**Severity**: Info
**Impact**: When the Bitcoin block behind the floor's anchor is reorganized out and the same anchor (or another matching anchor at the same Specie height) is confirmed in a different Bitcoin block, resubmitting it is answered `already-final` and changes nothing. The node keeps reporting FINALITY FLOOR UNBACKED and `floor_backing_status: "unbacked"` until some later anchor raises the floor, and its durable floor record keeps naming a Bitcoin block that is no longer on the Bitcoin chain. Floor height and fork choice are unaffected.
**Validation Status**: Plausible
**Location**: `node/src/anchor/anchor_watcher.cpp:61-70` (`AnchorState::Observe`: `H <= m_floor` returns `AlreadyFinal`); `node/src/rpc/node_rpc.cpp:2600-2650` (`submitanchor` acts only on `Advanced`/`Conflict`); `node/src/node/node_context.cpp:1270-1320` (`RaiseFinalityFloorLocked`: `height <= cur` returns `AlreadyFinal` before any record write), `1484-1507` (`UpdateFloorBackingLocked`); `node/src/storage/block_db.hpp` `FinalityFloorRecord`; `node/src/anchor/anchor_sync.cpp:171-175` (`IsAnchorSubmitTerminal` treats `already-final` as terminal)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart`
**Violates security property:** `security-properties.md#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart/bitcoin-reorganization-effects-on-anchoring-state` ("a Bitcoin reorganization that removes or un-buries an anchor re-evaluates pending anchors ... and leaves recorded evidence sufficient to reproduce every floor ... the node acted on")
**In scope of audit?** Yes, as a hint-quality finding. The floor's Bitcoin backing is anchoring state the node derives and reports. No fork-choice or floor-height decision reads it today.

## Description
A floor raise records a single Bitcoin backing in `FinalityFloorRecord` (Specie height and id, BTC block height, BTC block hash, txid). The RAM copies are `m_floor_btc_block_hash` and related fields. After every header batch, `UpdateFloorBackingLocked` checks whether that one block is still buried `need` deep on the SPV active chain. If it is not, the function sets `m_floor_unbacked = true` and logs `FINALITY FLOOR UNBACKED ... investigate`.

Only a successful raise to a strictly higher height replaces that backing. If the same anchor transaction is re-mined in the winning Bitcoin branch (the usual outcome of a Bitcoin reorganization: the transaction goes back to the mempool and is mined again), or another anchor for the same `(H, id_H)` is confirmed there:
- `NodeVerifyAnchors` builds `AnchorState{current_floor}`. In `Observe`, `H <= m_floor` with a matching id returns `Ingest::AlreadyFinal` (anchor_watcher.cpp 65-69).
- `submitanchor` calls `RaiseFinalityFloorForBtcAnchorEx` only for `Advanced` results, so the new Bitcoin block hash and txid are never recorded.
- Even a direct call would stop at `RaiseFinalityFloorLocked`'s `if (height <= cur) return AlreadyFinal;`, before it builds the record or touches `m_floor_btc_*`.
- The sidecar treats `already-final` as terminal (`IsAnchorSubmitTerminal`) and never retries.

The node holds valid, deeply buried evidence for the exact floor it enforces, yet it reports the floor as unbacked. Its durable record names a Bitcoin block that is gone, so the record does not show the evidence that actually backs the floor after the reorg.

## Attack Scenario and Steps
No attacker is needed. A natural Bitcoin reorganization is enough, and a Bitcoin miner can force one cheaply right after the raise.
1. The floor is raised to `H` from anchor transaction `T` in Bitcoin block `X` (depth ≥ 6). The record is `{H, id_H, h_X, X, T}`.
2. Bitcoin reorganizes: a heavier branch replaces `X`, and `T` is mined again in block `Y` on that branch.
3. On the next header feed, `UpdateFloorBackingLocked` finds `Depth(X)` empty and sets `m_floor_unbacked = true`. The node logs FINALITY FLOOR UNBACKED, `getfinalityinfo` reports `floor_backing_status: "unbacked"`, and every warnings-bearing RPC carries the warning.
4. The sidecar re-ingests `(Y, T)` and submits it once it is 6 deep. The node answers `already-final` and records nothing.
5. The alert persists until a later anchor raises the floor above `H`. On a network where anchors are infrequent, or where the reorged anchor was the most recent, this can take a long time. Across restarts the stale record reproduces the same "unbacked" verdict.

**Attack Requirements and Assumptions:**
- A Bitcoin reorganization that replaces the anchor's block after the floor was raised. A raise needs depth ≥ `min_confs` ≥ 6 off regtest, so the reorg must be at least 6 blocks deep. That is rare naturally but within the audit's adversary (Bitcoin miners who reorganize the Bitcoin chain). This is the same trigger under which the node's own unbacked alert is designed to fire.
- It has no effect on floor height, block validity or fork choice.

## Impact on Users
Operators are told to "investigate" an unbacked floor that is in fact backed. The node cannot clear the alert from evidence it was handed. The persisted record cannot show what actually backs the floor, which weakens the audit trail the property requires ("recorded evidence sufficient to reproduce every floor"). Severity is Info because the effect is limited to status and alerts.

## Technical Details / Code Analysis
`node/src/anchor/anchor_watcher.cpp` lines 61-70:
```cpp
Ingest AnchorState::Observe(const ObservedAnchor& o, const IdAtFn& id_at, uint64_t active_tip_height) {
  const uint64_t H = o.anchor.height;
  if (o.confirmations < m_min_confs)
    return Ingest::NotDeepEnough;
  if (H <= m_floor) {
    const std::optional<AnchorId> mine_f = id_at(H);
    if (mine_f.has_value() && *mine_f != o.anchor.id)
      return Ingest::Conflict;
    return Ingest::AlreadyFinal;
  }
```
`node/src/node/node_context.cpp` lines 1281-1282 (`RaiseFinalityFloorLocked`):
```cpp
  const int64_t cur = m_chainstate->FinalityFloor();
  if (static_cast<int64_t>(height) <= cur)
    return FloorRaiseResult::AlreadyFinal;
```
`node/src/node/node_context.cpp` lines 1491-1503 (`UpdateFloorBackingLocked`):
```cpp
  const int need = IsRegtest() ? std::max(1, m_floor_btc_min_confs) : std::max(6, m_floor_btc_min_confs);
  if (m_btc_spv->TipHeight() < m_floor_btc_block_height + need - 1)
    return;
  const auto d = m_btc_spv->Depth(m_floor_btc_block_hash);
  if (!d || *d < need) {
    ...
    m_floor_unbacked = true;
```
No other writer of `m_floor_btc_block_hash` exists apart from `Startup`, which restores it from the record. `UpdateFloorBackingLocked` only sets the flag.

## Reproduction
None yet (no compiler in this container). The existing unit test `node_context_tests::finality_floor_rejects_overflow_reconciles_identity_and_tracks_unbacked` (node/test/unit/chainstate/node_context_tests.cpp 2259-2304) already builds the setup: it raises the floor on `a1` and reorganizes to `b1..b3`, which sets `IsFloorUnbacked()`. To confirm, extend it: put a matching anchor for height 2 in a transaction whose Merkle root is committed by `b1` (or call `RaiseFinalityFloorForBtcAnchorEx(2, *id2, b1.Hash(), ...)` directly), then assert the result is `AlreadyFinal` and that `IsFloorUnbacked()` is still true. The finding is confirmed if the floor remains "unbacked" with depth(b1) ≥ need.

## Recommendations
When a verified anchor matches the active id at `H == F` (or `H <= F`) and the current backing is not buried on the SPV active chain, replace the backing fields in the durable record (write the record first, then RAM) and re-run `UpdateFloorBackingLocked`. Alternatively, record a set of backings per floor. Report a distinct status (for example `rebacked`) so the sidecar can treat it as terminal.

## Validation Information
