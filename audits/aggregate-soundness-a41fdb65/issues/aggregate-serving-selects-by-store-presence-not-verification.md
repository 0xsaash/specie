# Aggregates are served and relayed because they are in the store, not because they were verified

**Severity**: Low
**Impact**: A node serves aggregate bytes it never verified (or that failed verification) to light clients, RPC consumers and peers through `/light/aggregate`, `getaggregatebytes` and `GETAGGTIP`, and announces them as if verified. Any consumer that trusts the serving node's choice instead of verifying again gets an unverified, possibly false, aggregate. Honest peers that do verify punish the relaying node.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`ActiveAggregate` 4414, `ActiveAggregateBytes` 4333, `HeldAggregateForBlockHex` 4309, `CoverageHeight` 4448, `CommitAggregate` 4637, producer relay loop ~4900-4937, startup restore ~783-800); `node/src/p2p/net_processing.cpp` 3336-3357 (GETAGGTIP); `node/src/rpc/node_rpc.cpp` 391-437 (`getaggregatebytes`); `node/src/rpc/light_serve.cpp` 174-182 (`/light/aggregate`)
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-input-handling-and-node-acceptance (plus #proof-system-soundness, #aggregate-statement-binding, #verifier-designation-and-build-integrity)
**Violates security property:** `security-properties.md#verifier-input-handling-and-node-acceptance/external-aggregate-verifier-binding/light-serving-verification` (also `.../check-use-identity-across-copies/verified-bytes-identity`)
**In scope of audit?** Yes

## Description

The aggregate store (`AggregateStore`) holds bytes from two kinds of source:

1. Peer aggregates, written by `VerifyStoreAggImpl` only after `VerifyAggregateWithInputs(...) == 0` (node_context.cpp ~4566-4585).
2. The node's own producer output, written by `CommitAggregate` (node_context.cpp 4637-4662) **with no verification**. `CommitAggregate` also clears `m_agg_verified_ancestors` for that block, which confirms the bytes it writes are unverified.

Bytes can also stay in the store after they fail verification. On restart (node_context.cpp ~783-800) a stored aggregate that does not verify is only logged ("did NOT verify on restart … trying an older one") and is not erased. That happens, for example, after a fold-VK change such as the pending rebake. A lazy erase happens only when the gate path `AggproofVerdict(..., erase_bad=true)` happens to reach that height.

The code paths that serve or announce aggregates choose bytes by **presence in the store**, not by a verified flag or a fresh verification:

- `ActiveAggregate` (4414-4436), used by P2P `GETAGGTIP` (net_processing.cpp 3349), returns the first stored aggregate found walking down from the active tip.
- `ActiveAggregateBytes` (4333-4357), used by `getaggregatebytes` with no argument and by `/light/aggregate`, reads the store at `CoverageHeight()`. `CoverageHeight()` (4448-4471) is the highest height on the active chain with `m_agg_store->Has(...)`, which is store presence, not `m_agg_active`.
- `HeldAggregateForBlockHex` (4309-4331), used by `getaggregatebytes <hash>` and `/light/aggregate?hash=`, returns stored bytes for **any** known block index, on any branch, with no verification or branch check.
- The producer loop (~4900-4937) verifies only the top newly folded aggregate (`top_verified`). It then calls `RelayAgg(id)` for **every** height `old_cov+1..new_cov` (and for each parent), whether or not `top_verified` is true. Peers that receive the INV pull with `GETAGGTIP`, which is served from the store as described above.

Compare the sibling path for history receipts. `LatestAggregateTip` (5197-5223) re-verifies each stored candidate (`VerifyAggregateWithInputs(c.inputs, agg) == 0`) before serving a receipt against it. Receipt verification (`VerifyHistoryReceiptForTip`) also re-verifies the aggregate in full inside `specie_verify_history_receipt`. Aggregate serving has no equivalent step.

`getaggregatebytes` tells consumers to "export it to a light client, bridge, or explorer to verify or forward the point-in-time attestation for that height". `getaggproofstatus` documents `blocking_coverage_height` as "deepest height with a held+valid aggregate", but it is partly computed from `CoverageHeight()` (store presence).

## Attack Scenario and Steps

Scenario A, a bad producer output being served:
1. A node runs with `-prove`. Its owned `specie-proverd` returns aggregate bytes that do not verify against the node's chain. Causes include a daemon bug, a daemon/cache mismatch that still passes the startup VK preflight, or a deliberately substituted binary at the `SPECIE_PROVERD`/profile-table path.
2. `DriveToTarget` → `NodeProducerEnv::Commit` → `CommitAggregate` stores the bytes unverified. Producer `Cov()` (node_producer_env.hpp:69) counts stored heights, so `new_cov > old_cov`.
3. The node relays INVs for all new heights. A peer pulls with `GETAGGTIP` and gets the unverified bytes from `ActiveAggregate`. A light client calling `/light/aggregate` gets the same bytes from `ActiveAggregateBytes`, because `CoverageHeight()` counts them.
4. A consumer that relies on the serving node's selection (for example a light client or bridge consumer that trusts its own node and does not re-run full verification with pins and initial-PI checks) accepts an aggregate that never passed verification.

Scenario B, stale entries after a VK change:
1. The node upgrades across a fold-VK change (the pending rebake). On restart every stored aggregate fails `VerifyAggregateForAncestor`. None is erased.
2. `/light/aggregate` and `GETAGGTIP` keep serving the highest stored, now invalid, aggregate. Upgraded peers verify it, get rc=4 and call `Misbehaving(peer, "invalid aggproof aggregate")` against this node.

**Attack Requirements and Assumptions:**
- Scenario A needs the local prover daemon to emit bad bytes. The daemon is spawned by the node (connect-mode is refused), but the audit scope names the prover-daemon client as a verifier of untrusted output, and the node itself treats daemon output as untrusted: it clears the verified flag and verifies before adopting.
- Scenario B needs only a VK change across a restart, which the operator note says is pending.
- Harm through acceptance requires a downstream consumer that does not re-verify. The light-client code is not in the tree (see missing.md), so this cannot be confirmed either way. Honest verifying peers are not fooled.

## Impact on Users

No honest verifying node accepts a false aggregate because of this. What breaks is the property that a node serves and relays only aggregates that passed full verification on its active chain. Light clients and bridge consumers that treat "the node served it" as "the node verified it" can be given an unverified aggregate. In Scenario B, and in Scenario A against honest peers, the serving node is also penalised and disconnected (liveness).

## Technical Details / Code Analysis

`node/src/node/node_context.cpp:4414-4436`, GETAGGTIP source (store presence only):
```cpp
bool NodeContext::ActiveAggregate(uint256& ancestor, std::vector<uint8_t>& out) const {
  ...
  for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
    if (m_agg_store->Read(idx->GetBlockHash(), out)) {
      ancestor = idx->GetBlockHash();
      return true;
    }
  }
```

`node/src/node/node_context.cpp:4448-4465`, `CoverageHeight` (used by `ActiveAggregateBytes`, status and episode accounting):
```cpp
  for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
    if (m_agg_store->Has(idx->GetBlockHash())) {
      result = idx->nHeight;
      break;
```

`node/src/node/node_context.cpp:4637-4662`, `CommitAggregate` writes producer bytes unverified and clears the verified flag:
```cpp
    if (const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(id)) {
      m_agg_verified_ancestors.erase(idx);
      ...
  if (!m_agg_store->Write(id, agg))
```

`node/src/node/node_context.cpp:~4917-4936`: the relay happens regardless of `top_verified`:
```cpp
    const bool top_verified = have_top && VerifyAggregateWithInputs(top_in, top_agg) == 0;
    LOCK(::cs_main);
    if (top_verified) { ... m_agg_verified_ancestors.insert(idx); NoteAggregateAdopted(idx); }
    ...
    for (int64_t h = old_cov + 1; h <= new_cov; ++h) {
      uint256 id;
      if (!ActiveBlockId(h, id)) continue;
      RelayAgg(id);
```

`node/src/node/node_context.cpp:~788-797`: the restart restore does not erase entries that fail:
```cpp
      const int32_t rc = VerifyAggregateForAncestor(idx, agg);
      if (rc == 0) { ... break; }
      LOG_WARN("aggproof: stored aggregate at height {} did NOT verify on restart (rc={}) — trying an older one", ...);
```

Sibling that does it right, `node/src/node/node_context.cpp:5216-5220`:
```cpp
  for (const Cand& c : cands) {
    if (!m_agg_store->Read(c.hash, agg)) continue;
    if (VerifyAggregateWithInputs(c.inputs, agg) == 0)
      return std::make_pair(c.hash.ToString(), c.height + 1);
  }
```

The connect gate is not affected. `AggproofVerdict` uses `CoverageForBranch` (`m_agg_active`/`m_agg_acquiring`, set only after verification) and re-verifies any stored candidate it is not already sure of.

## Reproduction

None. No toolchain is available in this container. A functional test would confirm it:
1. Regtest with `-prove` and a test fold client (or `IStatelessFold` stub) whose `Prove` returns an aggregate that verifies for a different header. Mine past `AGG_LAG`.
2. Call `getaggregatebytes` with no argument, then `/light/aggregate`. Both return the stub bytes, and `getaggproofstatus.coverage_height` counts them.
3. Connect a second verifying node. It logs `invalid aggproof aggregate` and penalises the first.

For Scenario B: write a valid aggregate to the store, restart with a different VK pin (or corrupt the stored bytes), and check that `getaggregatebytes` still returns them.

## Recommendations

Serve and relay only aggregates the node has verified on its active chain:
- `ActiveAggregate` and `ActiveAggregateBytes`: serve from `m_agg_active` (verified), or require `m_agg_verified_ancestors.count(idx)`, or re-verify the way `LatestAggregateTip` does.
- `HeldAggregateForBlockHex`: require that the block is on the active chain and has a verified flag, or re-verify before serving.
- Producer loop: verify each committed height before `RelayAgg` (or relay only `top_folded_id` when `top_verified`).
- Startup restore: erase (or quarantine) stored aggregates that fail re-verification.
- Make `CoverageHeight()` reflect verified coverage, or rename and redocument the status field.

## Validation Information

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
