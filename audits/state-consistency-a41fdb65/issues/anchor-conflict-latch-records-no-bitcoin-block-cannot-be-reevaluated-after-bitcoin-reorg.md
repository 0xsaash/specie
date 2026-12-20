# The anchor-conflict latch records no Bitcoin block or depth, so a Bitcoin reorganization that removes the conflicting anchor cannot be detected or reproduced

**Severity**: Info
**Impact**: After a Bitcoin reorganization removes, or un-buries, the Bitcoin block that held a conflicting anchor, the node keeps reporting `finality_contested: true` and the ANCHOR CONFLICT warning as if the anchor were still Bitcoin-confirmed. The durable latch does not record which Bitcoin block or depth the latch decision rested on, so neither the node nor the operator can re-check it against the current Bitcoin chain. This differs from the floor, whose backing block is recorded and re-evaluated. Floor height and fork choice are unaffected.
**Validation Status**: Plausible
**Location**: `node/src/storage/block_db.hpp:116-121` (`AnchorConflictRecord`: height, our_id, anchored_id, btc_txid only); `node/src/node/node_context.cpp:1387-1441` (`RecordAnchorConflict`, `RecordAnchorConflictIfStillConflicting`, which checks `Depth(btc_block_hash) >= min_confs` and then discards `btc_block_hash` and `min_confs`), `1484-1507` (`UpdateFloorBackingLocked`, which re-evaluates only the floor's backing), `696-705` (Startup restores latches verbatim); `node/src/rpc/node_rpc.cpp:3020-3037` (`getfinalityinfo` conflict object), `3559-3564` (`BuildWarnings`); `docs/security/anchor-conflict-runbook.md` ("What it means")
**Found by agent:** sub-property-auditor, batch = `security-properties.md#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart`
**Violates security property:** `security-properties.md#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart/bitcoin-reorganization-effects-on-anchoring-state` ("... never ... silently drops a latched conflict, and leaves recorded evidence sufficient to reproduce every floor and latch the node acted on")
**In scope of audit?** Yes, as a hint-quality finding. Anchor-conflict latches are named in the property paragraph as external-input-derived state. The latch drives operator alerts, not fork choice.

## Description
`RecordAnchorConflictIfStillConflicting` latches a conflict only when the anchor's Bitcoin block is buried at least `min_confs` deep on the SPV active chain at that moment:
```cpp
// node/src/node/node_context.cpp 1418-1423
  if (!m_btc_spv)
    return false;
  const auto depth = m_btc_spv->Depth(btc_block_hash);
  if (!depth || *depth < static_cast<int64_t>(min_confs))
    return false;
```
The latch it then writes, and later persists under `AC`, keeps only `{height, our_id, anchored_id, btc_txid}` (`AnchorConflictRecord`, block_db.hpp 116-121). The Bitcoin block hash, its height and the `min_confs` the decision used are dropped.

The floor is handled differently. Its record keeps the BTC block hash and height, and `UpdateFloorBackingLocked` re-checks that block after every header batch and at startup. If the block leaves the SPV active chain, it raises FINALITY FLOOR UNBACKED. Nothing comparable exists for latches. No SPV path reads `m_anchor_conflicts`, and with no block hash recorded, nothing could.

The runbook tells the operator that the alert means "a Bitcoin-confirmed anchor (real PoW behind it, buried ≥6 Bitcoin confirmations on your node's own PoW-verified Bitcoin chain)". It then offers two diagnoses, the more serious of which (Step 2b) is to wipe and resync. After a Bitcoin reorganization that removes the anchor, that description is no longer true. The node has the SPV view to tell, but the record lacks the key it would need.

Latch retention itself is correct: the spec requires a "persistent operator alert", and the latch is never silently dropped. The gap is that the recorded evidence cannot reproduce or re-check the Bitcoin half of the decision.

## Attack Scenario and Steps
1. An adversary publishes a Bitcoin transaction anchoring `(H, id')` with `id' != id_H` for some `H` on the victim's active chain. Anchors are permissionless.
2. The transaction reaches depth 6 in Bitcoin block `X`. The sidecar submits it, and the node latches `{H, id_H, id', T}`.
3. A Bitcoin reorganization of 6 or more blocks removes `X`. The adversary can be a Bitcoin miner, or arrange this with a private branch, double-spending `T` out. `T` is not re-mined.
4. The node's SPV view no longer contains any confirmation of the conflicting anchor. Yet `getfinalityinfo` still reports `finality_contested: true` with `btc_txid = T`, and the warning persists across restarts. Nothing the node records lets it or the operator see that the conflict's Bitcoin backing is gone.

**Attack Requirements and Assumptions:**
- A Bitcoin reorganization of depth ≥ 6 (min_confs) that removes the anchor's block. This is within the audit's adversary (Bitcoin miners who can reorganize). The same alert can be raised without any reorg, for the cost of one Bitcoin transaction, so the reorg adds no new capability to raise alerts. What it adds is an alert whose stated premise is false and which cannot be checked.
- No effect on floor, fork choice or block validity.

## Impact on Users
An operator following the runbook acts on an alert whose Bitcoin evidence may have disappeared, and cannot verify it from node data. The audit trail cannot reproduce the Bitcoin-depth half of the latch decision. Severity is Info: the effect is limited to alert and status.

## Technical Details / Code Analysis
`node/src/storage/block_db.hpp` lines 116-121:
```cpp
  struct AnchorConflictRecord {
    uint64_t height{0};
    std::array<uint8_t, 32> our_id{};
    std::array<uint8_t, 32> anchored_id{};
    std::array<uint8_t, 32> btc_txid{};
  };
```
`node/src/node/node_context.cpp` lines 1434-1439:
```cpp
  AnchorConflict c;
  c.height = height;
  c.our_id = cur_id;
  c.anchored_id = anchored_id;
  std::memcpy(c.btc_txid.data(), btc_txid.begin(), 32);
  RecordAnchorConflict(c);
```
`UpdateFloorBackingLocked` (1484-1507) reads only `m_floor_btc_*`. `grep m_anchor_conflicts` shows writers only in Startup (701-703), `RecordAnchorConflict` (1396) and `ClearAnchorConflict` (1480).

## Reproduction
None (no compiler in this container). Suggested unit test, modelled on `node_context_tests.cpp` 2259-2304:
1. Mine `cp`, then `a1..a6`, with `a1` committing a transaction that carries a conflicting anchor for height 2.
2. Latch it via `RecordAnchorConflictIfStillConflicting(2, wrong_id, txid, a1.Hash(), 6)`.
3. Submit a heavier branch `b1..b7` from `cp`.
4. Observe that `GetAnchorConflicts()` is unchanged and that no API exposes the conflict's Bitcoin block or its loss of backing. The finding is confirmed if nothing in node state or RPC output changes.

## Recommendations
Add the BTC block hash, height and `min_confs` to `AnchorConflictRecord` (with a versioned encoding). Re-evaluate latches in `UpdateFloorBackingLocked`, or an equivalent hook, and report a per-conflict `backing_status` (`backed`, `unbacked`, `awaiting-spv-catchup`) without removing the latch. Update the runbook to tell operators to check that status before taking Step 2b.

## Validation Information
