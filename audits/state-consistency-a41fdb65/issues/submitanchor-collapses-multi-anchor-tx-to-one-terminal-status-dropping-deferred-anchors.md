# submitanchor collapses a multi-anchor transaction into one terminal status, so deferred sibling anchors are never reconsidered and the floor depends on submission timing

**Severity**: Low
**Impact**: For a Bitcoin transaction that carries several anchors, the floor the node ends up with depends on when the transaction was first submitted, not only on the set of anchors. If any one anchor advances the floor or latches a conflict, the RPC reports a terminal status for the whole transaction, so a higher anchor that was still waiting for successor depth or a settled chain is never re-submitted and never raises the floor, although the spec says it "remains eligible for later reconsideration".
**Validation Status**: Plausible
**Location**: `node/src/rpc/node_rpc.cpp` `submitanchor` handler lines 2601-2720 (per-anchor loop 2620-2650, primary/status reduction 2652-2706, `advanced` = any raise); `node/src/anchor/anchor_verify.cpp` `NodeVerifyAnchors` lines 193-249; `node/src/anchor/anchor_sync.cpp` `IsAnchorSubmitTerminal` lines 171-175 and `SubmitBatch` 179-211; `node/src/anchor/tool/anchord.cpp` submit lambda 290-324
**Found by agent:** sub-property-auditor, batch = security-properties.md "Consumption of the anchoring finality floor" (items A-D)
**Violates security property:** `security-properties.md#consumption-of-the-anchoring-finality-floor/anchor-outcome-independent-of-evidence-order`
**In scope of audit?** Yes. The property requires the floor to be a deterministic function of the active chain and recorded inputs, not of unrecorded arrival timing. The sub-property names "one transaction ... carries several anchors (matching, conflicting or at different heights)" explicitly. The defect is in the node's RPC contract. The sidecar's retry policy (out of scope as sidecar state) is the shipped consumer that turns it into a lost anchor.

## Description
The spec (`def:btcanchor`) says that when a Bitcoin transaction has several outputs matching the network magic, "every such output is evaluated", and that an anchor "awaiting the successor depth is reconsidered as the active chain advances". `rule:btcfinality` adds that "an anchor awaiting sync or depth remains eligible for later reconsideration".

The node keeps no pending-anchor set. Reconsideration happens only when the supplier calls `submitanchor` again. The node evaluates every anchor in the transaction (`NodeVerifyAnchors`), but it returns one `status` plus one `advanced` flag for the whole transaction:

- `advanced` is true if any anchor raised the floor;
- `status` is `"conflict"` if any anchor latched a conflict, otherwise that of the highest `Advanced` anchor, and so on.

The shipped sidecar treats `advanced == true` or `status == "conflict"` as terminal and drops the transaction from its retry queue (`IsAnchorSubmitTerminal`). Its de-duplication key is `(btc_block_hash, txid)`, so the transaction is submitted once per key, not once per anchor. Nothing in the RPC response tells the caller that another anchor in the same transaction is still `AwaitingSpecieDepth`, `AwaitingSync` or `reorg-raced` and should be retried.

As a result, for a transaction T carrying anchors (H_a, id_a) and (H_b, id_b) with H_a < H_b, both matching the node's chain:
- If T is first submitted when the tip is at least H_b + 6 and the settled-chain gates hold, the floor becomes H_b.
- If T is first submitted when the tip is between H_a + 6 and H_b + 5, H_a advances, `advanced = true`, the sidecar stops, and the floor stays at H_a indefinitely as far as T is concerned.

The same happens when one anchor in T latches a conflict and a sibling matching anchor got `AwaitingSync` / `RacedOrIneligible` from `RaiseFinalityFloorForBtcAnchorEx`: the response is `"conflict"`, which is terminal.

## Attack Scenario and Steps
This is mainly a determinism and liveness gap, not an adversarial floor manipulation.
1. An anchoring service batches several Specie heights into one Bitcoin transaction (allowed by the spec, and standard since Bitcoin Core's multi-OP_RETURN relay policy), for example H-6 … H for the current tip H. With 600 s Specie blocks and 6 Bitcoin confirmations, the newest of these heights is often still short of H+6 successors when the transaction becomes 6-deep.
2. The sidecar submits T. The oldest anchors advance the floor and the newest returns `AwaitingSpecieDepth`. The response is `advanced: true`.
3. The sidecar marks T terminal. The newest anchor is never re-submitted, so the node's floor stays below the height a later submission of the same evidence would have produced.
4. A second node whose sidecar first saw T a few blocks later raises to the higher height. Two honest nodes holding the same Bitcoin evidence and the same active chain keep different floors because of submission timing.

An adversary who publishes their own transaction can also mix a junk conflicting anchor with a matching one to make the matching anchor single-shot. This does not affect honest anchorers' transactions.

**Attack Requirements and Assumptions:**
- A Bitcoin transaction with two or more anchors at different heights. No special access is needed.
- The effect is a lower floor than the specified function of the evidence set, which weakens reorg protection. No state divergence on the active chain follows directly.

## Impact on Users
The finality floor can lag behind what the recorded anchor evidence justifies, and the lag differs between nodes depending on when each sidecar first submitted the transaction. Users relying on `getfinalityinfo` see different floors on different honest nodes for the same evidence.

## Technical Details / Code Analysis
`node/src/rpc/node_rpc.cpp` lines 2620-2650: each result is acted on, and `advanced` becomes true if any raise succeeded:
```cpp
          } else if (r.status == specie::anchor::IntakeStatus::Advanced) {
            ...
            const FR fr =
                node.RaiseFinalityFloorForBtcAnchorEx(r.anchor.height, r.anchor.id, hdr->Hash(), txid, min_confs);
            if (fr == FR::Raised) {
              any_advanced = true;
            } else if (fr == FR::AwaitingSync) {
              any_awaiting_sync = true;
            } ...
```
Lines 2652-2653 and 2697 make a conflict the primary status:
```cpp
        if (first_conflict) {
          primary = first_conflict;
        ...
        case S::Conflict:
          status = first_conflict ? "conflict" : "reorg-raced";
```
The response carries only `status`, `finality_floor`, `anchor_height`, `btc_txid` and `advanced` (2712-2719). It has no per-anchor results and no "some anchors still pending" flag.

`node/src/anchor/anchor_sync.cpp` lines 171-175:
```cpp
bool IsAnchorSubmitTerminal(const std::string& status, bool advanced) {
  return advanced || status == "already-final" || status == "no-anchor" || status == "conflict" ||
         status == "bad-pow" || status == "not-included";
}
```
`anchord.cpp` lines 301-305 feed the RPC's `status` and `advanced` straight into this predicate. `AnchorSyncer::Poll` emits each `(block_hash, txid)` once (`m_ingested` / `m_pending_keys`, anchor_sync.cpp 83-85, 98-103), so the transaction is not seen again unless `RequestReingest` is called. That happens only for anchors dropped from the retry backlog.

## Reproduction
None yet. Suggested functional test: on regtest, configure an SPV chain, mine Specie to height N, publish one Bitcoin transaction with anchors for N-7 and N-2 (both matching), bury it 1-deep (regtest min_confs 1), submit through `specie-anchord`, then mine 10 more Specie blocks. Expected per spec: floor = N-2. Predicted: floor = N-7, and the sidecar log shows a single terminal "advanced" line for the transaction.

## Recommendations
Return per-anchor outcomes from `submitanchor` (an array of `{anchor_height, status}`), or a `pending` flag that is true when any anchor in the transaction ended `AwaitingSpecieDepth`, `AwaitingSync`, `NotYetValidated` or `reorg-raced`. Make the sidecar's terminal predicate require every anchor in the transaction to be terminal. Alternatively, have the node durably record deferred anchors (with their evidence) and reconsider them itself as the chain advances, as `def:btcanchor` describes.

## Validation Information
