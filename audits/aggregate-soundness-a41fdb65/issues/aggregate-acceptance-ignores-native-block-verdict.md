# Peer aggregates are verified, stored as verified and adopted for any indexed header, including blocks the node has rejected natively or never validated

**Severity**: Low
**Impact**: A node accepts, marks verified, stores and serves (by hash) an aggregate covering a block that it has itself rejected at native connect (`BLOCK_FAILED_VALID`) or never validated (header only). So the node's set of "accepted aggregates" includes aggregates for blocks that fail native-only reject rules: payloadRoot and body/trace correspondence, body grammar, and the matured-position rule already filed in native-circuit.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` `VerifyStoreAggImpl` (4507-4610; ancestor lookup 4517, verify 4572, verified-set insert 4598, adoption 4599), `NoteAggregateAdopted` (4088-4113), `DeriveAggVerifyInputs` (4360-4378); `node/src/p2p/net_processing.cpp` AGGPROOF handler (3359-3407: peer-chosen `ancestor` at 3363, relay INV at 3406); `node/src/node/node_context.cpp` `HeldAggregateForBlockHex` (4309-4331) as the downstream consumer
**Found by agent:** sub-property-auditor, batch = `security-properties.md` l.71 (Aggregate statement binding / Block statement binding / Reject-rule correspondence)
**Violates security property:** `security-properties.md#aggregate-statement-binding/block-statement-binding/reject-rule-correspondence` ("every node reject rule for block validity is enforced either by a constraint the aggregate composes or by a native check on the acceptance path, so no block the node would reject has an accepted aggregate"); also bears on `.../header-field-binding/documented-non-binding-of-payloadroot`
**In scope of audit?** Yes. The property paragraph counts an accepted aggregate for a natively invalid block as a violation in its own right ("an accepted false aggregate is a violation even when native re-execution on a full node would reject the blocks it covers").

## Description

The aggregate does not encode every node reject rule. By design (`docs/reject-reasons.md`, "a rule enforced only by the node is checked by full nodes alone"; spec Remark "Proof coverage": aggregate verification "does not establish ASERT, MTP-11 or payloadRoot validity"), some rules are native-only. Header-level native rules (PoW, ASERT nBits, MTP, versions) are enforced before a header enters the block index (`ChainstateManager::AcceptBlockHeader`, `chainstate_manager.cpp:78-165`). Body-level native rules are enforced only at submit and connect: payloadRoot, body grammar and parse, and through payloadRoot the correspondence between the body and the proven trace.

For the sub-property to hold, the native half must run on the path where the node *accepts an aggregate*. It does not. `VerifyStoreAggImpl` resolves the peer-named ancestor with `LookupBlockIndex` and derives the verify inputs from the indexed header. It then verifies, stores, inserts the index into `m_agg_verified_ancestors` and calls `NoteAggregateAdopted`. At no point does it consult the block's native status:

- no check of `BLOCK_FAILED_VALID` / `BLOCK_FAILED_CHILD` (`IdxFailed`),
- no requirement that the block was ever connected or even has data (`BLOCK_HAVE_DATA`),
- no requirement that the ancestor equals the pull target the node asked for. The peer picks `ancestor` freely in the AGGPROOF message.

So a block the node has rejected, for a reason the circuit does not encode, can still have an aggregate the node accepts.

This is a different root cause from the already-filed `aggregate-serving-selects-by-store-presence-not-verification`. That issue is about bytes that were never verified. Here the bytes pass full verification. Serving only verified aggregates would not close this gap, because the acceptance decision itself ignores the node's own native verdict on the covered block.

## Attack Scenario and Steps

1. The attacker holds real hash power for one block. It builds a block-1 transition T on the honest tip with a valid proof, so state, ring, exec, bridge roots and base fee are all correct. It sets the header's `payloadRoot` to a value that commits to no body consistent with T: a random digest, or a body whose transactions differ from the proven trace. It mines header H.
2. H passes header acceptance (PoW, ASERT, MTP, versions) and is indexed by every node. When its body arrives, `SubmitBlock` rejects it on the payloadRoot or effect-root comparison and marks it failed. If no body arrives, it stays header-only.
3. The attacker folds T on the honest predecessor aggregate. The fold does not bind payloadRoot, so the aggregate verifies under the pinned fold VK for header H.
4. When a victim node sends a GETAGG pull (`m_agg_pull_outstanding`), the attacker answers with `AGGPROOF(ancestor = H, agg)`. `VerifyStoreAggImpl` verifies it (rc 0), writes it to the aggregate store, inserts H into `m_agg_verified_ancestors`, and adopts it as `m_agg_acquiring` when no conflicting acquisition is in progress. The handler logs "verified + adopted" and INV-announces H to every peer (net_processing.cpp:3406).
5. `GET /light/aggregate?hash=H` and `getaggregatebytes H` then return this aggregate. H has more cumulative work than the honest tip until the honest chain extends past it. A proof-trusting light client therefore sees an aggregate, accepted by a full node, for a block every full node rejects.

**Attack Requirements and Assumptions:**
- The attacker needs real proof of work for one header and the ability to prove a valid transition, both within the stated adversary. It also needs a peer connection to the victim with an outstanding pull, which honest nodes issue routinely.
- The light client's exposure is limited to the window before the honest chain overtakes H, as in any one-block SPV attack. The aggregate is cryptographically valid, so a light client that obtains the bytes elsewhere would accept them too. What this finding adds is that a full node vouches for and serves them.
- The node does not activate H. `ConnectTip` still requires `OnConnect` (native checks). Coverage on H's branch never activates an invalid block.

## Impact on Users

Full-node users are not affected. Light clients and bridge consumers that take an aggregate served by a full node as evidence of a valid block can be shown one for a block that full nodes reject. In the payloadRoot case, the transactions the client believes were included (the proven trace) are not in any block the network will build on. Through the matured-position rule (native-circuit `block-air-matured-insert-position-unconstrained-exec-root-off-p5`), the aggregate can attest an execution root no valid body produces. The same holds for any future native-only rule.

## Technical Details / Code Analysis

`node/src/node/node_context.cpp` 4507-4535: the ancestor is resolved from the index only, with no status check:

```cpp
int32_t NodeContext::VerifyStoreAggImpl(const uint256& ancestor,
                                        std::span<const uint8_t> agg,
                                        bool* out_local_unavail) {
  ...
    LOCK(::cs_main);
    const ::CBlockIndex* A = m_chainstate->LookupBlockIndex(ancestor);
    if (HasAggregate(ancestor)) {
      ...
    } else {
      if (!A)
        return specie::chainstate::AGG_UNKNOWN_ANCESTOR;
      in = DeriveAggVerifyInputs(A);
    }
```

4572-4600: on rc 0 the bytes are stored and the index is marked verified and adopted:

```cpp
  const int32_t rc = VerifyAggregateWithInputs(in, agg);
  ...
  if (rc == 0 && m_agg_store) {
    ...
    if (!HasAggregate(ancestor)) {
      if (!m_agg_store->Write(ancestor, agg)) { ... }
      adopt = true;
    }
    ...
    const ::CBlockIndex* adopted_idx = m_chainstate ? m_chainstate->LookupBlockIndex(ancestor) : nullptr;
    if (adopt && adopted_idx)
      m_agg_verified_ancestors.insert(adopted_idx);
    const bool advanced = adopt && NoteAggregateAdopted(adopted_idx);
```

`DeriveAggVerifyInputs` (4360-4378) reads only the indexed header, height, chain work and genesis id. Nothing body-related enters verification, which matches the fold's non-binding of payloadRoot.

`node/src/p2p/net_processing.cpp` 3359-3407: the peer chooses `ancestor` (`vRecv >> ancestor >> agg;`, 3363). After `VerifyStoreAndNoteAggRound` returns 0, the node relays `RelayAggregateExcept(ancestor, ...)` (3406). Fetching by GETDATA returns NOTFOUND (1996-1998) and GETAGGTIP serves only the active chain, so propagation of the bytes themselves is limited. The by-hash serving path is `HeldAggregateForBlockHex` (4309-4331), which any held entry reaches.

The `IdxFailed` helper exists (`chainstate_manager.cpp:41`) and is used by header acceptance, but the aggregate acceptance path does not use it. `SubmitBlock` does consult `BLOCK_FAILED_VALID` (node_context.cpp:2823, 2889).

How to confirm or rule out (no toolchain here):
- Unit test: index a header, mark it `BLOCK_FAILED_VALID` via `IdxMarkFailed`, then call `VerifyAndStoreAggregate(hash, kat_aggregate_for_that_header)` (the aggregate KAT headers in `conformance/*/aggregate_kats` can serve). Expect rc 0 today. `HasAggregate(hash)` should then be true and `getaggregatebytes <hash>` should return the bytes.
- Functional test variant in `node/test/functional/p2p_aggproof_consensus.py`: answer a pull with an aggregate for a sibling header that has a bad payloadRoot and check for the "verified + adopted" log line.

## Reproduction

None. No build toolchain in this container. The confirming tests are listed above.

## Recommendations

In `VerifyStoreAggImpl`, before verifying, refuse ancestors that are `IdxFailed` and ancestors whose block has not passed native connect (`BLOCK_VALID_SCRIPTS` or the Specie equivalent, or `BLOCK_HAVE_DATA` plus a successful native check). Alternatively, quarantine such aggregates outside the served and adopted set until the block connects. Mark aggregates covering not-yet-validated headers as "proof-verified only" and never serve them through the light-serve or RPC paths. Document in `docs/reject-reasons.md` which reject rules a served aggregate does not carry, and require light-serve responses to accompany the aggregate with the serving node's native verdict.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
