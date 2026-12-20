# Wrap-circuit builder skips the native verifier's row-width and quotient-chunk-count checks; only the class-VD pin keeps the in-circuit Merkle and quotient checks bound to the AIR shape

**Severity**: Info
**Impact**: No current attack. The in-circuit inner-STARK verifier ties authenticated leaf rows to the claimed opened values, and the claimed quotient chunks to the AIR's quotient degree, only because the honest class sample it was baked from already had matching shapes. The native verifier enforces both relations explicitly.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/wrap.rs` `verify_membership_block_proof_with_pi` (lines 268-287, 339-347, 402-412, 431-434, 453-458, 495-514, 626-655); compare `prover/validity/vendor/plonky3/fri/src/two_adic_pcs.rs` `verify` (lines 385-399, 431-439), `prover/validity/vendor/plonky3/merkle-tree/src/mmcs.rs` `verify_batch` (lines 125-130), `prover/validity/vendor/p3-uni-stark/src/verifier.rs` `verify_inner` (lines 110-133)
**Found by agent:** sub-property-auditor, batch = security-properties.md#proof-system-soundness/inner-block-stark-verification-soundness/{constraint-and-quotient-identity-check, pcs-opening-batching-soundness, fri-verification-correctness, merkle-mmcs-opening-binding}
**Violates security property:** `security-properties.md#proof-system-soundness/inner-block-stark-verification-soundness/merkle-mmcs-opening-binding` (also bears on `.../constraint-and-quotient-identity-check`)
**In scope of audit?** Yes

## Description

This is a sibling of `wrap-builder-emits-vacuous-fri-for-zero-round-inner-proof` and has the same root cause: the wrap builder takes its shape from the bundle it is handed and asserts nothing but the query count. That issue covers `degree_bits`, the number of commit-phase rounds, the `ro_add` schedule and path lengths. This one covers two more shape relations that the native verifier checks and the builder does not.

1. **Authenticated row width vs claimed opened-value width (Merkle/MMCS binding, GHSA-3g92 class).** Natively, `verify_inner` pins `trace_local/next.len()` to the AIR width and `preprocessed_local/next.len()` to the preprocessed width (verifier.rs 122-125). `Pcs::verify` then requires each opened row to have the same length as the claimed values (two_adic_pcs.rs 393-396). It passes that width as `Dimensions.width` to `verify_batch`, which returns `WrongWidth` on a mismatch (mmcs.rs 126-130). In-circuit, the leaf rows `trace_row_t`, `preproc_row_t` and `quot_row_t` (wrap.rs 402-412, 431-434, 453-458) take their lengths from `input_proof[k].opened_values`. The claimed-value targets `trace_local_t`, …, `quotient_chunks_t` (268-287) take theirs from `proof.opened_values`. The `ro_ranges` α-power layout (341-371) is sized by the claimed values. The per-query Horner sums `h_trace/h_pre/h_quot` (495-503) are sized by the leaf rows. Nothing checks that these lengths agree, or that either equals the AIR width the symbolic constraints index.
2. **Quotient chunk count vs AIR quotient degree.** Natively, `opened_values.quotient_chunks.len() == quotient_degree` and every chunk has length `D` (verifier.rs 126-130). In-circuit, `zps_t` has `qd.chunk_shifts.len() = 2^log_quotient_degree` entries, from the AIR (626-646). The recombination loop runs over `quotient_chunks_t`, from the bundle (648-655). A bundle with fewer chunks silently drops terms from the recombination. A bundle with more chunks panics at build time.

## Attack Scenario and Steps

There is no production attack. Every production wrap is proved under a circuit whose verifier data equals a baked class VD (`lab_selected_block_key`, constant one-hot mux in `canonicity.rs`). That VD was built from an honest class sample that `verify_for_fold` accepted natively, so the sample's shapes satisfy both relations. A circuit built from a bundle with mismatched widths or chunk count has a different structure and digest, and the fold cannot verify it.

Under a mismatched circuit, the consequences we could work out are limited:
- If the leaf row is shorter than the claims, the extra claims enter the reduced opening as `-α^i c_i/(X-z)`. That term is not low-degree, so FRI forces those claims to 0 with high probability.
- If the chunk count is too low, the quotient degree bound becomes stricter.
- A leaf row longer than the claims shifts α-powers between ranges. We did not find a concrete forgery from this.

The finding is a native-vs-circuit divergence and a fragility: soundness rests entirely on the VD pin plus the honesty of the bake input.

**Attack Requirements and Assumptions:**
- The attacker would need the fold to accept a wrap circuit built from a malformed bundle. That requires breaking the class-VD pin or the bake-input integrity (separate sub-properties).

## Impact on Users

None today. If the class-VD pin or bake inputs were ever weakened, the in-circuit verifier would not catch a shape mismatch that the native verifier rejects. The Merkle-width binding that the GHSA-3g92 disposition (PATCHES.md) relies on would also not hold in-circuit.

## Technical Details / Code Analysis

Native shape checks (`prover/validity/vendor/plonky3/fri/src/two_adic_pcs.rs` 393-396):
```rust
for (row, (_, points)) in batch.opened_values.iter().zip_eq(mats) {
    if points.iter().any(|(_, values)| values.len() != row.len()) {
        return Err(FriError::InvalidProofShape);
    }
}
```
`prover/validity/vendor/p3-uni-stark/src/verifier.rs` 122-130 pins the claimed widths to the AIR and `quotient_chunks.len() == quotient_degree`.

In-circuit (`prover/fold/specie-fold/src/wrap.rs`), the leaf row is sized by the proof's opened row:
```rust
402  let trace_row_t: Vec<Target> = input_proof[0].opened_values[0]
...
501  let h_trace = horner(builder, &trace_row_t);
...
509  for (r, h_m) in [h_trace, h_trace, h_pre, h_pre, h_quot].into_iter().enumerate() {
510      let num = builder.sub_subext::<D_INNER>(h_m, ro_s_zeta[r]);
```
`ro_s_zeta[r]` is a Horner sum over the claimed values (`ro_ranges`, 341-358). The quotient recombination indexes AIR-sized `zps_t` by bundle-sized chunk index:
```rust
626  let num_chunks = qd.chunk_shifts.len();
...
648  for (ch_i, ch_t) in quotient_chunks_t.iter().enumerate() {
649      for (e_i, &c_t) in ch_t.iter().enumerate() {
651          let t1 = builder.mul_subext::<D_INNER>(zps_t[ch_i], mono);
```
The only builder assertions on shape are the PI arity (216) and the query count (218-222).

## Reproduction

None (no toolchain in this container). To confirm, build a wrap circuit with `verify_membership_block_proof_with_pi` over a bundle in which one entry was dropped from `query_proofs[*].input_proof[0].opened_values[0]` for every query, with commitments and paths recomputed for the narrower tree. The builder should produce a circuit without error, while `p3_uni_stark::verify` on the same proof returns `InvalidOpeningArgument(InvalidProofShape)`. A second case: drop one quotient chunk from `opened_values.quotient_chunks`. The builder should complete, while `verify_inner` returns `InvalidProofShape`.

## Recommendations

In `verify_membership_block_proof_with_pi`, assert at build time that `trace_local.len() == trace_next.len() == input_proof[0].opened_values[0].len()`. Assert the same for preprocessed. Assert `quotient_chunks.len() == 1 << ai.log_quotient_degree`, every chunk has length `D_INNER`, and `input_proof[2].opened_values[i].len() == D_INNER` for each chunk. Ideally, check all of these against per-class constants (AIR width, preprocessed width, quotient degree) rather than values read from the bundle. Fold these into the shape assertions recommended in `wrap-builder-emits-vacuous-fri-for-zero-round-inner-proof`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
