# The genesis state root is not pinned in the fold circuit; only the external verifier ties it to R_genesis

**Severity**: Info
**Impact**: An aggregate that verifies under the pinned fold VK can attest a chain whose entering coin state at height 1 is any root the prover picks. Only verifiers that separately compare public inputs 0..12 with R_genesis reject it. The node's native verifier does that; any proof-only consumer that omits it would accept, for the real genesis id and network, a chain built on a fabricated coin state.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/canonicity.rs` `build_cyclic_ivc_canonicity_classed` (initial_root registration ~962-964 and the base-case weld ~1036-1042); `prover/fold/specie-fold/src/abi.rs` `verify_aggregate_impl` (~139-141); `prover/fold/specie-fold/src/prove.rs` 462/712 and `fold_core.rs` ~675-703 (R_genesis supplied as a prover input)
**Found by agent:** sub-property-auditor, batch = security-properties.md#aggregate-statement-binding
**Violates security property:** `security-properties.md#aggregate-statement-binding/chain-identity-and-genesis-pinning/genesis-base-case-pins` (also `security-properties.md#verifier-input-handling-and-node-acceptance/external-aggregate-verifier-binding/proof-only-consumer-sufficiency`)
**In scope of audit?** Yes

## Description

The classed cyclic fold pins every genesis value of the base case as a circuit constant except the coin-state root:
- `q_initial` is constrained equal to `ring_w24::q_genesis_at(&c24, ring_depth)`, a constant.
- `reg_initial` and `null_initial` are constrained to `reg_genesis` / `null_genesis` constants (`gadgets.rs` `c_bridge_fold_weld`, `assert_zero(initial - genesis)`).
- `id_initial` is forced to be one of the pinned genesis ids by `c_pin_network_from_genesis` (one selector, `sel * (id_initial - gid) == 0`).
- The parent base fee, payload length and load at the base step are the constants `BASE_FEE_GENESIS`, 0 and 0.
- `initial_root` (public inputs 0..12) is **only** `register_public_inputs`'d. In the base case (`condition = 0`), `r_in = initial_root` must equal the block's entering root `old_root`, so the entering state of block 1 equals whatever `initial_root` the prover chose. No circuit constant fixes it. On the prover side `R_genesis` is a runtime input (`FoldProver.genesis_root` / `r_genesis: Option<Word12>`).

So the statement the pinned VK certifies is: "there is a valid chain from **some** state root `initial_root`, starting at the pinned genesis id". Binding to the real genesis state depends entirely on each external verifier checking `pis[0..12] == R_genesis`. `verify_aggregate_impl` does this (`word_bytes12_kb(&pis[0..RW]) != *groot_arr → Err(5)`), with `groot` coming from the node constant `RGenesisStateRootBytes()`.

Today this holds for every in-tree verifier, because they all go through `verify_aggregate_impl`. It is still a dependence on an undocumented external check, and it is inconsistent with the sibling genesis values that are pinned in-circuit. The node presents served aggregates as self-contained ("all public inputs are self-contained inside the envelope", `getaggregatebytes` help), and per the audit property the aggregate is an object in its own right that is served to light clients and bridge consumers. A consumer that verifies under the VK and checks `id_initial`/`id_latest`/height but not `initial_root` would accept a chain whose first block spends from a fabricated state (for example a state tree in which the prover holds an arbitrary balance).

## Attack Scenario and Steps

1. The attacker builds a state tree `R*` that contains a coin they own with a large amount.
2. They build block 1 with `hashPrev = id_genesis` (the real pinned genesis id) and a valid transition from `R*`, and fold it with the real fold circuit, supplying `r_genesis = R*`. The circuit accepts, because nothing pins `initial_root`.
3. They continue folding. Each later fold carries `initial_root = R*` unchanged.
4. Every in-tree verifier rejects with rc=5 at the `pis[0..12]` check. A light client, bridge consumer or third-party verifier that implements the profile's entry points but skips this check (it is not part of the plonky2 proof check) accepts the false aggregate.

**Attack Requirements and Assumptions:**
- Needs a consumer that does not compare `initial_root` with R_genesis. None exists in-tree. Light-client code is missing from the targets (missing.md), so this is a verification gap and a fragility, not a demonstrated exploit.

## Impact on Users

No in-tree verifier is affected. The risk is to external consumers, who must re-implement the R_genesis comparison exactly. The soundness of the aggregate as a standalone object depends on a check outside the proof, unlike every other genesis value.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/canonicity.rs` (classed fold):
```rust
let initial_root: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
builder.register_public_inputs(&initial_root);
...
let q_initial: Vec<Target> = (0..RW).map(|_| builder.add_virtual_target()).collect();
builder.register_public_inputs(&q_initial);
{
    let q_genesis = specie_prover::ring_w24::q_genesis_at(&c24, ring_depth);
    for i in 0..RW {
        let g = builder.constant(q_genesis[i]);
        let d = builder.sub(q_initial[i], g);
        builder.assert_zero(d);
    }
}
...
for i in 0..RW {
    builder.connect(initial_root[i], inner_initial[i]);
    let diff = builder.sub(inner_latest[i], initial_root[i]);
    let r_in = builder.mul_add(condition.target, diff, initial_root[i]);
    let delta = builder.sub(r_in, old_root[i]);
    builder.assert_zero(delta);
}
```
No constant constraint on `initial_root` follows. Compare `gadgets.rs` `c_bridge_fold_weld`: `let gc = b.constant(genesis[i]); let d0 = b.sub(initial[i], gc); b.assert_zero(d0);`.

`prover/fold/specie-fold/src/abi.rs` `verify_aggregate_impl`, where the external binding is done:
```rust
if word_bytes12_kb(&pis[0..RW]) != *groot_arr {
    return Err(5);
}
```

## Reproduction

None (no toolchain). To confirm: in a Rust test with the regtest fold, call `fold` with `r_genesis = Some(R*)` for a state tree `R* != R_genesis` that contains a test-owned coin, and prove block 1 spending it. Check that `vk.verify(proof)` succeeds, and that `specie_verify_aggregate` with the real `groot` returns 5. This shows that only the ABI check binds R_genesis.

## Recommendations

Pin `initial_root` to the per-ring-depth/network `R_genesis` constant in-circuit, the same way `q_initial`, `reg_initial` and `null_initial` are pinned. If one VK must serve several networks with different genesis states, select it through the same genesis-table selector used for the network id. At minimum, document in the verifier profile and the light-serve/RPC documentation that `pis[0..12] == R_genesis` is a mandatory external check, and add a negative vector for it.

## Validation Information

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
