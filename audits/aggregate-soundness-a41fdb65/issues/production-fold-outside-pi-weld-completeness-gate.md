# The production classed fold is outside the generic public-input weld gate, and its 54 unread block-proof inputs are waived only implicitly

**Severity**: Info
**Impact**: No false aggregate is accepted today. However, the structural guard the project relies on against a component public input that is "welded to nothing" never runs on the production fold circuit, so a future change that stops reading a block-proof public input the aggregate needs would not be caught by that guard.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/canonicity.rs` (`build_cyclic_ivc_canonicity_classed`, l.676-1206); `prover/fold/specie-fold/src/testkit.rs` (`PI_WELD_WAIVERS`, `finish_composition*`, `pi_weld_unbound`, l.1853-2030); `prover/fold/specie-fold/tests/fold_step_pi_weld_gate.rs`; `prover/fold/vendor/PLONKY2-MODIFICATIONS.md` #6; `formal/docs/raw-witness-inventory.md` l.11-16
**Found by agent:** sub-property-auditor, batch = Aggregate statement binding / Cyclic IVC fold soundness / Public-input weld completeness
**Violates security property:** `security-properties.md#aggregate-statement-binding/cyclic-ivc-fold-soundness/public-input-weld-completeness` (verification gap; no current exploit)
**In scope of audit?** Yes

## Description

`PLONKY2-MODIFICATIONS.md` #6 (l.85-92) adds read-only builder inspection, and describes its purpose as follows: compositions use it "to assert that every public input of every verified component is welded …, exposed … or explicitly waived. This is the structural fix for the class of defect where a component's selector public input is welded to nothing." The gate is `finish_composition` / `pi_weld_unbound` in `testkit.rs`, with the waiver table `PI_WELD_WAIVERS` (l.1897-1937).

The gate is invoked only from test-kit compositions (`wrap_composed_credit`, `_debit`, `_lock_with_opfold_slot`, `_insert`, `_release*`, `_register`, `wrap_bridge_*`, `wrap_uniform_op`). These are the call sites at `testkit.rs` l.2131-4376. The production fold builder `build_cyclic_ivc_canonicity_classed` never calls `track_component` or `finish_composition`, and `PI_WELD_WAIVERS` has no entry for it. The production bridge stage circuits (`pipeline.rs` `bridge_block_uniform_circuit`, `bridge_block_compressed_circuit`) are not covered either.

The production fold has its own test, `tests/fold_step_pi_weld_gate.rs`. It is a *positive manifest* of source substrings: it checks that listed `connect` fragments are still present. It cannot report a component public input that is not in the manifest, so it is not a completeness check.

The classed fold verifies one block-wrapper proof `p` with 174 public inputs (block AIR `NUM_PIS` = 166, plus 8 preprocessed-commitment limbs). It reads the following ranges, all through selector-weighted sums over `class_blocks` (canonicity.rs l.711-847, 920-927, 1066-1072, 1112-1148):

- [0,24) roots
- [26,38) ccb
- [42,54) op digest
- [90,94) base fee
- [106,118) matured leaf
- [118,120) height
- [120,132) bridge-op digest
- [132,158) ccb1, has2, mcb1, has2mat
- [158,164) payload length, load and parent triple
- [164,166) network
- [166,174) preprocessed commitment

It does **not** read these 54 inputs:

| Block PI range | Content (`block_tx24.rs` `public_inputs_fee_msgs_active_slots`) | Why leaving it unread is sound today |
|---|---|---|
| [24,26) | emission lo/hi | Derived in-AIR from the welded height through the `ERA2` one-hot (`block_tx24.rs` l.3922-3934, 4362-4383), under `economics && derive_emission`, both of which are `true` in the class AIR (`pipeline.rs` `wots_chain_air_ntx`) |
| [38,42) | AIN / AOUT block sums | Pure outputs: last-row equalities to accumulators (l.3770-3773). Conservation is enforced per transaction through IAMT/OSUM, not through these sums |
| [54,66) | owner digest | Intra-proof weld: the block side binds the `OWD` accumulator to it (l.3877-3883), and `BlockWotsAir` binds the XMSS root set to the same PI (`block_wots24.rs` l.372-381, `XMSS_CONSTRAIN = true`) |
| [66,78) | spent_cin | Output: `scin·ia·(oo − spent_cin)` (l.3898-3900) and zero when there is no delete (l.4496) |
| [78,90) | message digest | Intra-proof weld: `MSGD` accumulator (l.3886-3893) and the WOTS batch's message-set digest (`mb::eval_embedded(…, &msd)`) |
| [94,106) | fee digest | Output: `FEED` accumulator last-row equality (l.3863-3871) |

So the argument closes by reading the AIR (see the run log). The waiver set for the production circuit, however, exists nowhere in code or as a reviewed table:

- The documented classification in `formal/docs/raw-witness-inventory.md` l.15-16 disagrees with the code. It lists emission, `AIN` and `AOUT` as **ConsensusValue**, "values the fold consumes as consensus facts", but the fold consumes none of the three. It lists owner and message digests as "Commitment" without saying that the fold leaves them unread.
- The gate's own criterion is also weaker than its description. In `pi_weld_unbound`, a component PI counts as bound if its copy-constraint class contains any non-PI target (`f.non_pi`). A PI that only feeds an arithmetic gate whose output is discarded therefore passes. The classed builder contains such a gate (`builder.mul(hb, tb)` with the result discarded, canonicity.rs l.949), so this is not hypothetical. A selector-weighted read `mul_add(s, p.pi[j], acc)` whose `acc` is never used would also pass. Failure mode l.192 names exactly this weakness.

## Attack Scenario and Steps

There is no attack on the current code. The regression scenario that the guard exists to catch is the following:

1. A circuit change drops one of the fold's reads, for example the `PI_NETWORK` mux at canonicity.rs l.1066-1072, or the `has2` read that masks `ccb1`. Alternatively, a block-AIR change adds a new *input-class* PI (one the AIR treats as an authenticated input, like `PI_PARENT_BF` or `PI_HEIGHT`) and forgets the fold weld.
2. `tests/fold_step_pi_weld_gate.rs` does not fail for a new PI it does not list. A removed fragment is caught only if it is in the manifest. The generic weld gate never runs on this builder.
3. The rebaked fold VK is pinned, and the block AIR then proves statements whose input-class PI is a free witness. A prover chooses it, for example a parent base fee or a network id, and an aggregate of a false block statement is accepted.

**Attack Requirements and Assumptions:**
- Requires a future circuit or AIR change that introduces the missing weld. This is a verification gap, not a live exploit.

## Impact on Users

None today. The finding is about evidence: the project's stated structural defence against "a component public input welded to nothing" does not cover the one circuit whose VK is consensus. The documented PI classification for that circuit is also inaccurate.

## Technical Details / Code Analysis

`testkit.rs` l.1942-1960: the gate runs over components that were registered with `track_component` on the same builder.

```rust
pub fn finish_composition(func: &'static str, b: &CircuitBuilder<KoalaBear, D, NHO>) {
    finish_composition_with_waivers(func, b, &[])
}
...
    let unbound = pi_weld_unbound(func, b, &comps, extra_waivers);
```

`testkit.rs` l.2010-2016: the binding criterion.

```rust
            if let Some(&ix) = index.get(t) {
                let f = facts[find(&mut parent, ix) as usize];
                if f.exposed || f.non_pi || (f.owners & !(1u64 << k)) != 0 { continue; }
            }
```

`canonicity.rs` l.700-705: the production class slot is verified with a plain `verify_proof`. It is not tracked, and no `finish_composition` call follows in the builder.

```rust
        class_sel.extend((0..class_commons.len()).map(|_| builder.add_virtual_bool_target_safe()));
        let chosen = lab_selected_block_key(&mut builder, &class_sel, &class_set.block_wrap_vds);
        let p = builder.add_virtual_proof_with_pis(&class_commons[0]);
        builder.verify_proof::<C>(&p, &chosen, &class_commons[0]);
        class_blocks.resize(class_commons.len(), p);
```

`grep -rn "track_component\|finish_composition" prover/fold/specie-fold/src` matches only `testkit.rs`.

## Reproduction

None (no toolchain in this container). The following test would confirm the gap and, once added, guard against it. In a test, rebuild the classed fold with `track_component(&builder, "block", &p.public_inputs, span0)` after the class `verify_proof`, call `finish_composition_with_waivers("build_cyclic_ivc_canonicity_classed", …)`, and expect exactly the 54 indices in the table above to be reported. Then add them as explicit waivers with the reasons given. Two mutation checks follow:
(a) Delete the `PI_NETWORK` read loop (canonicity.rs l.1066-1072). The tracked gate should report PIs 164-165, and `fold_step_pi_weld_gate.rs` should also fail, because that fragment is in its manifest.
(b) Replace the `has2` read with a discarded `mul_add`. Today's `non_pi` criterion would pass it, which demonstrates the criterion weakness.

## Recommendations

- Run the generic weld gate on the production builders: `build_cyclic_ivc_canonicity_classed`, `bridge_block_uniform_circuit` and `bridge_block_compressed_circuit`. Give the six unread block-PI ranges explicit waivers with the reasons above.
- Tighten `pi_weld_unbound` so that a binding must reach a constrained use (a `connect` to a constant, an exposed PI, another component's PI, or an `assert_zero`/`connect` result), rather than any non-PI wire.
- Correct `formal/docs/raw-witness-inventory.md` so that emission, `AIN` and `AOUT` are classed as in-AIR-derived outputs that the fold does not consume.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
