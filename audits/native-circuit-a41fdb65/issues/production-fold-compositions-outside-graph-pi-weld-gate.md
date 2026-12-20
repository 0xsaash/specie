# The graph-based PI-weld gate does not cover the production fold compositions, and their substring manifest misses live welds

**Severity**: Info
**Impact**: No exploit today. Every component public input of the production compositions is welded, re-exposed, or bound inside its own AIR (checked by hand below). The automated evidence, however, would not catch a dropped weld for the parent base-fee triple, the history frontier, or the bridge aggregate's network and height. Such a drop would let the prover choose those values freely. Nothing records which component PIs the classed fold leaves unconsumed or why.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/testkit.rs:1848-2035` (`track_component`, `finish_composition`, `pi_weld_unbound`); `prover/fold/specie-fold/src/canonicity.rs:676-1206` (`build_cyclic_ivc_canonicity_classed`); `prover/fold/specie-fold/src/pipeline.rs:839-920` (`bridge_block_uniform_circuit`), `1030-1045` (`bridge_block_compressed_circuit`); `prover/fold/specie-fold/tests/fold_step_pi_weld_gate.rs:44-83, 206-242`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#soundness-circuit-acceptance-implies-node-acceptance/public-input-completeness`
**Violates security property:** `security-properties.md#soundness-circuit-acceptance-implies-node-acceptance/public-input-completeness/component-public-input-weld-completeness` ("in every fold composition, each public input of each verified component proof is copy-constrained to its consumer, re-exposed as a public input, or explicitly waived"). This is a verification gap. The "explicitly waived" half does not hold for the production classed fold, and the automated check runs only on test-kit compositions.
**In scope of audit?** Yes. The scope names "the recursive fold / aggregate circuit, and the public-input layout the node checks against its own chain (`prover/fold/`)". Failure mode `failure-modes.md` "Component public-input weld check incomplete: ... runs only on a test or testkit composition rather than the production builder, or waives a value the node relies on".

## Description

The fold crate has a real graph-based public-input weld gate: `pi_weld_unbound` in `testkit.rs`.

- **What it does.** It takes the union-find closure of the builder's copy constraints. It then requires every public input of every *tracked* component to meet one of these conditions:
  - It is joined to a target outside its component.
  - It is exposed.
  - It is listed in `PI_WELD_WAIVERS` with a reason.
- **Where it runs.** Components are tracked only by `track_component`, and the gate runs only from `finish_composition*`. Both are called only inside the `testkit.rs` `wrap_composed_*` / `wrap_uniform_op` / `wrap_bridge_aggregate_uniform` builders (`testkit.rs:2131…4376`).
- **What it misses.** Nothing in `canonicity.rs` or `pipeline.rs` calls `track_component` or `finish_composition`. The gate therefore never sees the three compositions that production actually proves and the node verifies:
  1. **The classed fold step** (`build_cyclic_ivc_canonicity_classed`). It verifies one class block-wrap proof, the compressed bridge aggregate and the inner cyclic proof.
  2. **The stage-2 uniform bridge circuit** (`bridge_block_uniform_circuit`). It verifies the stage-1 bridge-block wrap and four batch release proofs.
  3. **The compressed bridge wrap** (`bridge_block_compressed_circuit`).

For the classed fold, the only automated check is `tests/fold_step_pi_weld_gate.rs`. By its own description it is "registered-tier" evidence: it checks that listed source substrings are present (`CONNECTS`, `HELPER_WELDS`). It does not enumerate component PIs, so it cannot report an unwelded one. Its manifest also omits several welds that production relies on:

| Production weld (canonicity.rs) | What a silent drop would free | In manifest? |
|---|---|---|
| `builder.connect(blk_parent_bf_lo, par_lo)` … `blk_parent_ld` (1173-1176) | the parent (baseFee, payload_len, load) triple from which the block AIR derives `PI_FEE` | no |
| `builder.connect(pl_latest, blk_payload_len)`, `load_latest`, `bf_lo_latest` / `bf_hi_latest` (1179-1182) | the carried triple the next step's parent weld reads | no |
| `hist_peaks_latest` ← `c_hist_append` exit, `hist_anchor` ← derived (1100, 1104) | the history frontier the node checks receipts against (`verify_history_receipt_against_pis`) | no |
| `c_bind_bridge_domain(&agg.public_inputs, &network, h_lo, h_hi, …)` (1149) | the bridge aggregate's network and height (release-domain binding) | no (neither in `CONNECTS` nor in `HELPER_WELDS`) |
| `ccb1_masked = has2 · ccb1`, `mcb1_masked = has2_mat · mcb1` (877, 881) | the second coinbase / second matured lane of the ring leaves | only indirectly (`ring_leaf_new/old` connects) |

The classed fold also leaves seven groups of block-wrap PIs neither welded nor exposed, and no waiver list records them:

- emission limbs (PI 24-25)
- `AIN` / `AOUT` (38-41)
- owner digest (54-65)
- `spent_cin` (66-77)
- message digest (78-89)
- fee digest (94-105)

I checked each group by hand, and each is safe today:

- **Bound inside the block AIR.**
  - Emission is derived from the height-bound `ERA2` one-hot (`block_tx24.rs:3922-3934`).
  - `AIN`/`AOUT` are fixed by the final accumulators (3770-3773).
  - The fee digest is fixed by `FEED` (3870), and `spent_cin` by `scin` (3899).
  - Both the block part (`OWD`/`MSGD`, 3882 and 3892) and the embedded WOTS/XMSS part (`block_wots24.rs:373-380`) constrain the owner and message digests to the same PI.
- **Not relied on by the node.** The node reads none of these PIs.

Nothing records that reasoning. `formal/docs/raw-witness-inventory.md` even classifies emission, `AIN` and `AOUT` as "ConsensusValue — values the fold consumes as consensus facts". The production fold does not consume them. A future AIR change that made one of them free would therefore not be caught.

## Attack Scenario and Steps

There is no attack on the current code. The failure this evidence gap would hide:
1. A refactor of `build_cyclic_ivc_canonicity_classed` drops `builder.connect(blk_parent_pl, par_pl)` (or reorders it into a helper with a different spelling).
2. `fold_step_pi_weld_gate` stays green, because that connect is not in `CONNECTS`. `pi_weld_unbound` never runs on this builder.
3. The block AIR's `PI_PARENT_PL` is now free. The prover chooses the parent payload length, and with it the derived `PI_FEE`, inside the clamp. `PI_FEE` is welded to the header `baseFee`, so the header still carries the prover's choice.
4. A node that connects natively still rejects the header via `RequiredBaseFee`. An aggregate can now attest a chain whose base-fee sequence no node computes, and the aggregate's carried "next base fee" no longer equals the node's. A dropped `c_bind_bridge_domain` would likewise free the release domain (network, height) of the bridge aggregate.

**Attack Requirements and Assumptions:**
- A future code change, not an attacker action, has to remove the weld. The finding is about the evidence that would catch that change.
- After such a change, any prover can exploit the freed PI.

## Impact on Users

None today. Light clients and external verifiers rely on the aggregate alone, and these three compositions are what they trust. For them the protection against a dropped weld is weaker than the fold crate's own bridge test-kit compositions get.

## Technical Details / Code Analysis

The tracking that drives the graph gate is in `testkit.rs:1848-1851`:
```rust
pub fn track_component(b: &CircuitBuilder<KoalaBear, D, NHO>, name: &'static str, pis: &[Target], span0: usize) {
    let span1 = b.num_copy_constraints();
    TRACKED_COMPONENTS.with(|t| t.borrow_mut().push(TrackedComponent { builder: builder_id(b), name, pis: pis.to_vec(), span: (span0, span1) }));
}
```
`grep -n 'track_component\|finish_composition' src/*.rs` finds call sites only in `testkit.rs`.

The production classed fold verifies its class proof with no tracking (`canonicity.rs:697-705`):
```rust
let chosen = lab_selected_block_key(&mut builder, &class_sel, &class_set.block_wrap_vds);
let p = builder.add_virtual_proof_with_pis(&class_commons[0]);
builder.verify_proof::<C>(&p, &chosen, &class_commons[0]);
class_blocks.resize(class_commons.len(), p);
```
The stage-2 bridge circuit does the same for stage 1 and the four batch proofs (`pipeline.rs:862-899`), and so does the compressed wrap (`pipeline.rs:1036-1041`).

The substring gate checks only fixed fragments (`tests/fold_step_pi_weld_gate.rs:211-215`):
```rust
for (substr, desc) in CONNECTS {
    if !body.contains(substr) {
        missing.push(format!("CONNECT `{substr}` — {desc}"));
    }
}
```
`CONNECTS` (lines 44-83) and `HELPER_WELDS` (85-146) contain no fragment for `blk_parent_*`, `pl_latest` / `load_latest` / `bf_*_latest`, `hist_peaks_latest` / `hist_anchor`, or `c_bind_bridge_domain`.

## Reproduction

None. Static finding. To confirm, either:
- Delete `builder.connect(blk_parent_pl, par_pl);` (canonicity.rs:1175) in a throwaway copy and run `cargo test -p specie-fold --test fold_step_pi_weld_gate`. It is expected to pass.
- Add `track_component` calls for `p`, `agg` and `inner` in a copy of `build_cyclic_ivc_canonicity_classed`, then call `finish_composition("build_cyclic_ivc_canonicity_classed", &builder)` before `try_build_with_options`. It is expected to report the seven block-wrap PI groups and the inner hist anchor as unbound.

## Recommendations

- Track the three production compositions' component proofs and run `pi_weld_unbound` on them in a bake-time or CI test.
- Add explicit `PI_WELD_WAIVERS` rows, each with its in-AIR binding reason, for the unconsumed block-wrap PIs (emission, `AIN`/`AOUT`, owner/message digests, `spent_cin`, fee digest) and for the inner proof's history anchor.
- Until then, add the parent-triple, carried-triple, history and `c_bind_bridge_domain` welds to `CONNECTS` / `HELPER_WELDS`.
- Correct the "ConsensusValue" classification in `formal/docs/raw-witness-inventory.md`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
