# Each fold VK's baked genesis table admits networks of the other ring depth, so a pinned key attests chains whose ring depth contradicts their genesis

**Severity**: Info
**Impact**: The regtest (depth-3) fold VK accepts aggregates that claim the testnet genesis and network id (and, after launch, the depth-7 key accepts the regtest genesis). The aggregate attests a "testnet" chain that runs an 8-slot coinbase ring from a ring root other than the one in the testnet genesis header. Only the verifier's choice of key by its own ring depth rejects it; nothing in the circuit or in `specie_verify_aggregate` does.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/canonicity.rs` `c_pin_network_from_genesis` (56-100) and `build_cyclic_ivc_canonicity_classed` (q_initial pin 975-985, network pin 1065); `prover/fold/specie-fold/src/network_pins.rs` `genesis_network_table`; `prover/fold/specie-fold/src/abi.rs` `verify_aggregate_impl` (network check)
**Found by agent:** sub-property-auditor, batch = security-properties.md#chain-identity-and-genesis-pinning
**Violates security property:** `security-properties.md#aggregate-statement-binding/chain-identity-and-genesis-pinning/ring-depth-key-correspondence`
**In scope of audit?** Yes

## Description

The fold circuit is built per ring depth (`build_cyclic_ivc_canonicity_classed(..., ring_depth, ...)`, called from `vk.rs:337`), and two keys are pinned: depth 7 (`FOLD_VK`, mainnet/testnet) and depth 3 (`FOLD_VK_REGTEST`). The ring depth fixes `q_initial` to the constant `ring_w24::q_genesis_at(&c24, ring_depth)` and the ring path length.

The chain identity is fixed by `c_pin_network_from_genesis`. It constrains `id_initial` to equal one row of `genesis_network_table()` and derives the network pair from that row. The table is not filtered by ring depth. Every key's table holds both the testnet genesis (network 2, a depth-7 network) and the regtest genesis (network 3, a depth-3 network). `docs/spec/verifier-profile.json` `baked_genesis_network_bindings` lists `{2, 3}` once for the fold, not per key.

The genesis header itself fixes the ring depth: `CreateGenesisBlock` writes `ringRoot = RingGenesisRoot(1 << ring_depth)`, so testnet's genesis id commits to the depth-7 ring root. The fold never ties `q_initial` to the genesis header's ringRoot; it pins only `id_initial`. So under the depth-3 key, the base step `cond = 0, id_initial = testnet genesis, network = 2, q_initial = Q_genesis(depth 3)` is satisfiable. The resulting aggregate verifies under a pinned key and states: "a chain of valid blocks from the testnet genesis on network testnet", with ring transitions over an 8-slot ring. That chain is not valid testnet (maturity 128, depth 7).

Spec: "A network definition MUST fix the exact genesis header and identifier, the exact MAX_TARGET ..., ring depth and profile-designated verifier-key bytes and digests ... Different ring depths require their corresponding network keys" (spec.tex l.2392-2396). The pairing (genesis, ring depth, key) is therefore part of the pin. The circuit enforces (genesis, network) but not (genesis, ring depth).

`specie_verify_aggregate` does not close this either. It checks `pis[id_genesis] == gid` and `network == network_of_genesis(gid)`, but it takes the key as a parameter and never checks that the key's ring depth matches the network of `gid`. The binding holds in-tree only because the node calls `FoldVkFor(rules_version, m_ring_depth)` with its own chainparams depth and passes its own genesis id.

## Attack Scenario and Steps

1. The attacker builds a regtest-style fold prover (depth 3) and starts from `id_initial = TESTNET_GENESIS_ID`. Block 1's hashPrev is the testnet genesis id and its signing network is 2. Coinbase outputs mature after 8 blocks instead of 128.
2. They fold N blocks with the depth-3 circuit. The proof verifies under `conformance/regtest/fold_vk.bin`, which is a profile-designated key.
3. A proof-only consumer that accepts any profile-listed fold key and checks `id_genesis == testnet genesis`, `network == 2`, the anchor and the cyclic VD accepts a chain that testnet nodes would reject (ring depth, maturity).

**Attack Requirements and Assumptions:**
- Needs a consumer that does not select the key by the claimed network's ring depth. Every in-tree path (`FoldVerifier`, prover-daemon client, light-serve, history receipts) selects by the node's own depth, so it is unaffected. Light-client code is not in the targets (missing.md).
- The regtest key is weaker in other respects too (regtest MAX_TARGET is about 2^255, though the circuit does not bound MAX_TARGET at all; see the companion issue `fold-nbits-decode-omits-max-target-bound`).

## Impact on Users

No in-tree impact. For external verifiers, the network/genesis binding in the aggregate's public inputs looks complete, yet it does not identify which key is correct for it. A verifier must also pin the key from a network → ring-depth table outside the proof. A key that should be unable to speak for testnet can.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/canonicity.rs` 56-78 (table rows, no ring-depth filter):
```rust
let rows: Vec<(u32, [KoalaBear; 16])> = crate::network_pins::genesis_network_table()
    .into_iter()
    .filter_map(|(n, h)| { let id = ...dehex(h?)...; Some((n.network_id(), crate::pipeline::id_groups_kb(&id))) })
    .collect();
...
for (net_id, gid) in &rows {
    let sel = builder.add_virtual_bool_target_safe();
    for g in 0..gid.len() { ... builder.assert_zero(sel * (id_initial[g] - gid[g])); }
    ...
}
```
`canonicity.rs` 975-985 (ring genesis is a function of the build's ring depth only):
```rust
let q_genesis = specie_prover::ring_w24::q_genesis_at(&c24, ring_depth);
for i in 0..RW { ... builder.assert_zero(q_initial[i] - q_genesis[i]); }
```
`network_pins.rs`: `genesis_network_table()` returns Mainnet None, Testnet `TESTNET_GENESIS_ID_HEX`, Regtest `REGTEST_GENESIS_ID_HEX`, with no ring depth.
`node/src/consensus/fold/fold_vk.hpp` `FoldVkFor(rules_version, ring_depth)`: the only place where depth selects the key, from the node's own chainparams.

## Reproduction

None (no toolchain). To confirm: in a throwaway copy, build the depth-3 classed fold (dev FRI) and prove a one-block step with `id_initial` and hashPrev set to the testnet genesis id, network 2, and a depth-3 ring witness. Expect the circuit to be satisfiable, and `verify_aggregate_authenticated_pis(regtest_vk, header, 1, cum, R_genesis, testnet_gid, agg)` to return Ok.

## Recommendations

Filter the baked genesis table by the build's ring depth, so each key admits only the networks configured with that depth. Alternatively, pin `q_initial` jointly with `id_initial` per row (select `Q_genesis` by `net_sel`). In addition, `verify_aggregate_impl` could reject when the key's ring depth (or digest) is not the one designated for `network_of_genesis(gid)`.

## Validation Information
