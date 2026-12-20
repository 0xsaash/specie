# The confirmation depth a BTC-anchored floor was raised under is not persisted, so its "backed/unbacked" status is re-evaluated under a different threshold after restart

**Severity**: Info
**Impact**: A floor raised by `submitanchor` with `min_confirmations` above the default is judged against that higher depth while the node runs, but against the default 6 (1 on regtest) after a restart. The node's FINALITY FLOOR UNBACKED warning and `getfinalityinfo.floor_backing_status` can therefore differ before and after a restart with identical recorded inputs. The floor value itself is unaffected.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` `RaiseFinalityFloorLocked` 1309-1318 (sets `m_floor_btc_min_confs = min_confs`), `Startup` 707-717 (resets it to `IsRegtest() ? 1 : 6`), `UpdateFloorBackingLocked` 1484-1507, `BtcFloorBackingStatus` 1640-1650; `node/src/storage/block_db.hpp` `FinalityFloorRecord` 95-103 (no min-confs field); `node/src/rpc/node_rpc.cpp` `BuildWarnings` 3565-3570
**Found by agent:** sub-property-auditor, batch = security-properties.md "Consumption of the anchoring finality floor" (items A-D)
**Violates security property:** `security-properties.md#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart` (child "Bitcoin reorganization effects on anchoring state ... leaves recorded evidence sufficient to reproduce every floor and latch the node acted on"); `#determinism-and-replay-equivalence-of-derived-state/recorded-external-inputs-determine-non-chain-state` ("accepted anchors with their evaluation parameters")
**In scope of audit?** Yes, as a hint-quality finding. The backing status is derived from the anchoring inputs and surfaced to operators, but no fork-choice or floor decision consumes it today.

## Description
`RaiseFinalityFloorLocked` records the raise-time threshold in RAM only:
```cpp
// node/src/node/node_context.cpp 1311-1317
  if (btc_block_hash) {
    m_floor_has_btc_anchor = true;
    m_floor_btc_block_height = btc_block_height.value_or(0);
    m_floor_btc_block_hash = *btc_block_hash;
    m_floor_btc_txid = btc_txid.value_or(uint256{});
    m_floor_btc_min_confs = min_confs > 0 ? min_confs : (IsRegtest() ? 1 : 6);
    m_floor_unbacked = false;
  }
```
`FinalityFloorRecord` stores height, identity, and the BTC block height, hash and txid, but not `min_confs`. At startup:
```cpp
// node/src/node/node_context.cpp 707-717
      if (persisted_rec.has_btc_anchor) {
        m_floor_has_btc_anchor = true;
        ...
        m_floor_btc_min_confs = IsRegtest() ? 1 : 6;
      }
      RestorePersistedBtcSpvLocked();
      UpdateFloorBackingLocked();
```
`UpdateFloorBackingLocked` uses `need = max(6, m_floor_btc_min_confs)` both for the "awaiting-spv-catchup" cut-off (`TipHeight < btc_h + need - 1`) and for the "unbacked" test (`Depth < need`). With `submitanchor ... min_confirmations=10`, a backing block at depth 6-9, for example after a Bitcoin reorganization to a heavier but shorter branch or after a partially replayed SPV view, is "unbacked" before restart and "backed" after it. The awaiting/unbacked boundary moves in the same way.

## Attack Scenario and Steps
1. The operator or sidecar submits anchors with `min_confirmations` > 6 (allowed; only values < 6 are refused off regtest).
2. The floor is raised, and later the backing block's depth on the SPV active chain falls into [6, min_confs). The node warns FINALITY FLOOR UNBACKED.
3. The node restarts. With identical durable records, the warning disappears and the status reads "backed".

**Attack Requirements and Assumptions:**
- Needs a Bitcoin reorganization that reduces depth, or an SPV view difference. Status only.

## Impact on Users
Operator-facing finality health signals are not reproducible across restart. No floor or fork-choice impact.

## Technical Details / Code Analysis
See the snippets above. `RaiseFinalityFloorForBtcAnchor` (1379-1385) also passes a zero txid, so a floor raised through that wrapper persists an empty `btc_txid`. That wrapper has no production caller in the current tree.

## Reproduction
None yet. Unit-level: raise with `min_confs = 10` at SPV depth 10, reorganize the SPV chain so the backing block's depth is 7, and check `IsFloorUnbacked() == true`. Then destroy and recreate the `NodeContext` over the same datadir and check `IsFloorUnbacked() == false`.

## Recommendations
Persist `min_confs` (or the effective `need`) in `FinalityFloorRecord` and restore it at startup, or evaluate backing against one fixed network threshold regardless of the caller's `min_confirmations`.

## Validation Information
