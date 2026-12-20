# Wrap-circuit builder emits a vacuous FRI check for a height-1 (zero commit-phase) inner proof; only the class-VD pin keeps it out of aggregates

**Severity**: Info
**Impact**: No current attack. The in-circuit inner-STARK verifier, built from a `degree_bits = 0` bundle, has no low-degree test, so any statement is provable under that circuit. Production aggregates are safe only because the fold accepts nothing but the baked class wrapper keys. This check is the only thing that stops it, and the native verifier it mirrors rejects the same input.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/wrap.rs` `verify_membership_block_proof_with_pi` (lines 215, 300-306, 336, 399-400, 519-578); `prover/fold/specie-fold/src/native.rs` `native_fri_query` (lines 250-259); compare `prover/validity/vendor/plonky3/fri/src/verifier.rs` `verify_query` (lines 110, 117, 148)
**Found by agent:** sub-property-auditor, batch = security-properties.md#proof-system-soundness/inner-block-stark-verification-soundness/{transcript, shape, preprocessed-pin, trace-degree-bounds}
**Violates security property:** `security-properties.md#proof-system-soundness/inner-block-stark-verification-soundness/trace-degree-bounds` (also bears on `.../inner-proof-shape-validation`)
**In scope of audit?** Yes

## Description

The wrap circuit is the in-circuit replay of the inner p3 uni-STARK verifier. Its builder takes every shape value from the bundle it is handed: `degree_bits`, the number of commit-phase rounds, the Merkle path lengths, the opened-value counts and the `ro_add` schedule. It asserts only one of them, the query count (`wrap.rs` 218-222). Nothing in the builder requires `degree_bits >= 1` or that a FRI layer adds the reduced opening.

For a bundle with `degree_bits = 0` and no commit-phase commitments:

- `log_max_height = 0 + log_blowup = trace_log_height`. The prover-side guard in `native_fri_query` (`ro_desc.len() == 1 && ro_desc[0].0 == log_max_height`, native.rs 252-255) passes.
- `num_layers = 0`, so the per-query layer loop (wrap.rs 520-577) never runs. The reduced opening `ro` computed at wrap.rs 508-516 feeds no constraint. The only FRI constraint left is `connect_subext(zero_ext, final_poly_t)` (wrap.rs 578).
- The opened values at zeta and zeta·g are therefore not tied to the committed polynomials. Only the queried rows are Merkle-authenticated. The prover can choose `trace_local/next` and `quotient_chunks` to satisfy the OOD identity for any public inputs, and the native OOD pre-check (`native OOD must hold`, wrap.rs 231-235) passes for those chosen values.

The native verifier rejects the same input. `verify_query` requires the single reduced opening to be consumed inside the fold loop: with zero rounds, `ro_iter.next().is_some()` (verifier.rs 148) returns `InvalidProofShape`. PLONKY3-MODIFICATIONS #4 calls a height-1 trace a vacuous low-degree test and refuses it only in the prover.

## Attack Scenario and Steps

There is no production attack. The fold (`canonicity.rs` `build_cyclic_ivc_canonicity_classed`, 698-704) verifies the block wrap under `lab_selected_block_key`, a one-hot mux over the baked class VDs. A wrap built from a `degree_bits = 0` bundle has a different constant `degree_bits`, a different layer count and different path lengths, so its circuit digest differs from every baked class VD. The fold cannot verify it. The cached production path (`try_wrap_real_wots24_ntx_cached`) proves under the baked circuit, whose structure comes from the honest class sample.

The finding becomes exploitable only if a future consumer accepts a wrap whose verifier data is derived from the inner bundle being verified rather than pinned. Examples: a new component stage, a re-bake from an untrusted sample, or a test-only fold builder such as `build_cyclic_ivc_canonicity_direct`, which takes `block_vd` as a virtual target, reaching a shipped path.

**Attack Requirements and Assumptions:**
- A verifier path that accepts a block or component wrap under verifier data not pinned to the honest-sample circuit. None exists in production today.

## Impact on Users

None today. The concern is fragility: the soundness of the in-circuit low-degree test at degenerate shapes rests on a single pin, not on the verifier logic. The native and in-circuit verifiers diverge on this input (AUDIT-GUIDE §7).

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/native.rs` 250-259:
```rust
    assert!(
        ro_desc.len() == 1 && ro_desc[0].0 == log_max_height,
        "GHSA-f69f: single-AIR native_fri_query expects exactly one reduced opening at log_max_height"
    );
    let mut ro_iter = ro_desc.iter().copied().peekable();
    let mut traces = Vec::new();
    let num_layers = tr.betas.len();
    for (li, log_folded_height) in (0..log_max_height).rev().take(num_layers).enumerate() {
```
With `num_layers = 0`, no layer has `ro_add = true`, and no check fires if the reduced opening is never consumed. The native p3 `verify_query` has such a check.

`prover/fold/specie-fold/src/wrap.rs` 519-578: `folded_eval_t` starts at zero, and `ro_target_by_lh` is read only inside `if layer.ro_add`. With no layers, `builder.connect_subext(folded_eval_t /* = 0 */, final_poly_t)` is the whole FRI check.

`prover/validity/vendor/plonky3/fri/src/verifier.rs` 148 (native):
```rust
    if index >= config.blowup() || ro_iter.next().is_some() {
        return Err(FriError::InvalidProofShape);
    }
```

The anchor that saves production is `canonicity.rs` 649-674 (`lab_selected_block_key`: constant class VDs, `add_virtual_bool_target_safe` selectors, Σ = 1 at 705-709) and `fold_core.rs` 250-258 (class VDs from `sample_cache::load_class` → `fresh`, an honest `make_real_wots_chain24_ntx` block that is natively verified at pipeline.rs 1415).

## Reproduction

None (no toolchain in the container). To confirm: in a throwaway copy, build `verify_membership_block_proof_with_pi` over a hand-made `MembershipBundle` with `degree_bits = 0`, empty `commit_phase_commits`, `final_poly = 0`, quotient chunks solved for the OOD identity, and arbitrary public inputs. The wrap should build, prove and verify (`data.verify`). Running `p3_uni_stark::verify` on the same inner proof should return `InvalidOpeningArgument(InvalidProofShape)`. Then check that `lab_selected_block_key` rejects the resulting VD.

## Recommendations

In `verify_membership_block_proof_with_pi`, assert the inner shape invariants: `degree_bits >= 1`, `commit_phase_commits.len() == degree_bits`, exactly one layer with `ro_add` and that it is layer 0, and that the input-opening path lengths equal `trace_log_height`. Better still, assert them against per-class constants, not values read from the bundle. In `native_fri_query`, also assert that the reduced opening was consumed (`ro_iter.next().is_none()`), matching p3 `verify_query`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
