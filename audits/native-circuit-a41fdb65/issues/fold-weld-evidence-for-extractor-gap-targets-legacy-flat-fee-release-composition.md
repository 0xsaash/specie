# Evidence for the Lean extractor's fold connect/split gap covers a retired flat-fee, single-burn release composition, not the production batched bridge-block fold

**Severity**: Info
**Impact**: The formal development does not extract the fold's `connect`/`split_le` calls. It covers that gap with a binding table and marker-checked tests. Those tests, and the Lean seam they back, describe a release composition that hard-wires `gross = net + F_FEE` and verifies one burn proof with per-release PIs. Production folds releases through the batched bridge-block circuit with the ad-valorem release fee. A drift in the production fold's release welds would get past every artifact cited for this gap. No verdict disagreement is shown.
**Validation Status**: Plausible
**Location**: `formal/docs/bridge-fold-bindings.md:1-27`; `ci/check_fold_weld_faithfulness.sh:1-40`; `prover/fold/specie-fold/tests/release_bridged_component.rs:1-9, 30-60, 195-230`; `prover/fold/specie-fold/src/testkit.rs:2928-3040` (`wrap_composed_release_bridged`), `3078-3110`; `prover/fold/specie-fold/src/sample_cache.rs:44-60` (`load_bridge`, no callers); `formal/Specie/Block/BridgeReleaseSeam.lean:1-12, 55-80`; production path `prover/fold/specie-fold/src/pipeline.rs:578-1110` (batch burn and bridge-block circuits)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/lean-model-and-premise-inventory`
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/lean-model-and-premise-inventory` ("the Lean model, its NativeChecks premises and extractor coverage (including fold connect/split gaps) correspond to the production node and circuit"); more specifically its child "Extracted gate coverage". This is a verification gap.
**In scope of audit?** Yes. The scope lists "components that claim to mirror one side (the Lean `formal/` model ...)". Failure modes: "Circuit components never extracted into the model (recursive fold or aggregate circuit, wrapper, connect and split calls), so the model's claims about them are assumptions" and "Proof targets a hand-copied, restructured or probe twin of the production code".

## Description
`formal/docs/bridge-fold-bindings.md` opens: "The Lean extractor reads the constraints in component `eval` functions, but not the fold's `connect` and `split_le` calls. The bridge conditions those calls enforce are listed here, each with the production check and the test that covers it." For releases it states: "The gross reserve debit is `gross = net + F_FEE`". Its table cites `release_bridged_component` ("sub-floor case", and "carry case (`net = 65535`, `gross = 65537`)") and `release_bridged_effect_binding`. `ci/check_fold_weld_faithfulness.sh` passes when those tests contain marker strings such as `"gross=net+F_FEE crosses the 2^16 limb boundary + proves"`.

These tests build `testkit::wrap_composed_release_bridged`. The test header claims it is "the component the per-block bridge aggregate folds". The composition:
- verifies a single burn proof with the legacy per-release PI layout (`PI_AMOUNT`, `PI_DEST`, `PI_NF`, `PI_CHAIN`; `D_release` at `bridge_verify::NUM_PIS = 84`);
- constrains `debit.gross == coin.net + F_FEE` as circuit constraints (`testkit.rs`: `sum_lo = co.pi[0] + ffee; ... b.connect(dw.public_inputs[36], gross_lo); ... b.connect(dw.public_inputs[37], gross_hi)`).

Production does not fold this composition:
- `sample_cache::load_bridge(BridgeSample::Release)`, the only path that turns `make_one_composed_release24_bridged` into a verifier sample, has no callers.
- Production releases go through the batch burn wrap (57 PIs, batch digest) and the batched bridge-block circuit (`pipeline.rs: make_batch_burn_bundle`, `bridge_block_uniform_circuit`, `bridge_block_compressed_circuit`).
- In production the fee is ad valorem: `net = gross - max(F_FEE, floor(2*r_bps*gross/10^4))` (Def. release; block AIR RELF; `state_machine::check_release_amount`). Under the testkit relation, `gross - net` is always 2. No production release at or above the 21016-unit minimum satisfies that (fee >= 16).

The Lean side matches the legacy object:
- `BridgeReleaseSeam.lean` describes "the light-client release (`wrap_composed_release_bridged`)".
- Its `NodeReleaseValidFull` has no field tying `net` to `gross` through the release fee, and no `MAX_RELEASE_AMOUNT` field.
- So `release_provable_implies_node_valid` does not cover the fee relation or the cap the node enforces. Separately, NativeChecks `release_amounts` assumes both.

Net effect: for the part of the circuit the extractor cannot see (the fold welds), the cited evidence (doc table, marker gate, tests, Lean seam) all point at a retired composition. The production bridge-block fold's release welds have no counterpart in this correspondence.

Related, not duplicated: `lean-release-accept-evidence-targets-legacy-single-release-gate.md` covers the Lean accept KATs exported from `screen::accept_release_stateless`. `production-fold-compositions-outside-graph-pi-weld-gate.md` covers the PI-weld graph gate. This issue concerns the fold-weld correspondence evidence for the extractor gap.

## Attack Scenario and Steps
Verification gap, no direct attack:
1. A change to the production bridge-block circuit drops or mis-wires a release weld, for example the binding of the released coin's net to `gross - release_fee`, or of burn dest/nf to the released coin.
2. `ci/check_fold_weld_faithfulness.sh` still passes, because the markers live in tests of the testkit composition. The `release_bridged_*` tests still pass. The Lean seam is unaffected.
3. The production fold would then accept a release whose effects differ from the node's. That would be a native/circuit disagreement, and the formal evidence cited for this gap would not catch it.

**Attack Requirements and Assumptions:**
- A future regression in the production fold, which this evidence would not catch. Today's production welds were not shown to be wrong here. Other runs argued the release binding children directly.

## Impact on Users
Assurance only. Readers of `bridge-fold-bindings.md` and the gate output would believe the release fold welds are correspondence-checked against the Lean seam when they are not.

## Technical Details / Code Analysis
`prover/fold/specie-fold/src/testkit.rs` (`wrap_composed_release_bridged`):
```rust
    let ffee = b.constant(KoalaBear::from_canonical_u32(specie_prover::state_machine::F_FEE as u32));
    let sum_lo = b.add(co.public_inputs[0], ffee);
    let bits = b.split_le(sum_lo, 17);
    let gross_lo = b.le_sum(bits[0..16].iter());
    b.connect(dw.public_inputs[36], gross_lo);
    let gross_hi = b.add(co.public_inputs[1], bits[16].target);
    b.connect(dw.public_inputs[37], gross_hi);
    ...
        b.connect(bp.public_inputs[specie_prover::bridge_verify::NUM_PIS + k], want);
    ...
    b.connect(bp.public_inputs[PI_AMOUNT], gross_lo);
```
`prover/fold/specie-fold/src/sample_cache.rs:44-60` defines `BridgeSample::{Lock, Release, Register}` and `load_bridge`. A grep for `load_bridge`/`BridgeSample` outside that file finds no callers.

`formal/docs/bridge-fold-bindings.md:24`: "| gross carry | `gross = net + F_FEE` across the 16-bit limb boundary | `release_bridged_component`, carry case (`net = 65535`, `gross = 65537`) |".

## Reproduction
None run. Static evidence: the grep results above. To confirm, delete `wrap_composed_release_bridged` and `load_bridge` and check that the production node/prover builds still link, and that `cargo test -p specie-fold --test release_bridged_aggregate` still covers production releases.

## Recommendations
- Re-target `bridge-fold-bindings.md` and the marker gate at the production bridge-block and batch-burn welds, with tests that build those circuits. Use ad-valorem cases, including the carry case at `gross` near a 2^16 boundary with `fee >= 16`.
- Add the fee relation and `MAX_RELEASE_AMOUNT` to `NodeReleaseValidFull`, or point the seam at the batch path.
- Retire or clearly label the legacy testkit composition, and the test-header claim that it is what the bridge aggregate folds.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
