# The native cyclic verifier-data pin check in the aggregate verifier has no rejecting test or mutation row, so deleting it passes every guard

**Severity**: Info
**Impact**: If `check_cyclic_proof_verifier_data` were removed from or weakened in `verify_aggregate_impl`, every gate, KAT, mutation matrix and release-record lane would still pass. A node built from that tree would accept aggregates whose predecessor chain was verified under prover-chosen verifier data, i.e. false aggregates, and nothing in the assurance chain would flag it before it ships.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/abi.rs:127-133` (the check); `prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/cyclic_recursion.rs:120-176, 211-232`; tests in `prover/fold/specie-fold/tests/` (`aggregate_kats.rs`, `aggregate_fixture_pins.rs`, `consensus_gate.rs::specie_verify_aggregate_abi`, `history_classed_abi.rs`, `aggproof_rule_e2e.rs`), `node/test/consensus/fold_aggregate_kat_test.cpp`, `node/test/functional/p2p_aggproof_consensus.py`; `ci/mutants_*.py`, `ci/binding_coverage.tsv`, `conformance/{mainnet,regtest}/aggregate_kats/vectors.json`
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-designation-and-build-integrity/soundness-regression-guards-fail-closed
**Violates security property:** `security-properties.md#verifier-designation-and-build-integrity/soundness-regression-guards-fail-closed` (child `.../negative-evidence-per-check-class`)
**In scope of audit?** Yes. The scope covers "every native and C-ABI verifier path that accepts untrusted proofs" and the guards relied on to catch a weakened verifier.

## Description

The fold is a cyclic proof. In-circuit, it verifies its predecessor under the verifier data carried in its own public inputs (PI[451..587]: circuit digest, then constants/sigmas cap). That verifier data is a witness. The vendored plonky2 code says so explicitly (`cyclic_recursion.rs:120-126`):

```rust
/// Note that this does not enforce that the inner circuit uses the correct verification key.
/// This is not possible to check in this recursive circuit, since we do not know the
/// verification key until after we build it. Verifiers must separately call
/// `check_cyclic_proof_verifier_data`, in addition to verifying a recursive proof, to check
/// that the verification key matches.
```

The fold-prover interface spec (§6.2, `#fpi-consumers-pin-fold-vk`) says the same: "A circuit that verified a fold proof without that native check would accept any cyclic circuit of the same shape." The consensus spec (`#chainagg-pi-count-and-vk-pin`) makes it normative: "The final digest and cap, in cap-index order, MUST equal those of the pinned verifying key, in addition to successful proof verification."

The production native verifier implements this at `abi.rs:127-133`:

```rust
let verified = catch_unwind(AssertUnwindSafe(|| {
    check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common).is_ok()
        && vk.verify(proof.clone()).is_ok()
}));
if !matches!(verified, Ok(true)) {
    return Err(4);
}
```

This one line is what anchors cyclic soundness for every consumer: in-process `FoldVerifier`, the daemon's `serve_verify` (which calls the same C ABI), and `specie_verify_history_receipt`.

No negative evidence exercises this check. I enumerated every test that calls `specie_verify_aggregate` / `verify_aggregate_authenticated_pis` or replays the aggregate KATs:
- `conformance/*/aggregate_kats/vectors.json` cases: `valid`, `flipped_agg_byte` (rc 4 from `vk.verify`), `wrong_stateroot`, `wrong_height` (rc 5), `truncated_vk` (rc 2), `bad_magic` (rc 3).
- `node/test/consensus/fold_aggregate_kat_test.cpp` adds every header field, `wrong_cum_work`, `wrong_genesis_root`, `wrong_genesis_id`, `padded_agg`, `non_canonical_agg_field` and short-input cases. All of these fail at decode or at the PI comparisons, regardless of the VD check.
- `consensus_gate.rs::specie_verify_aggregate_abi`, `aggregate_fixture_pins.rs`, `history_classed_abi.rs`, `aggproof_rule_e2e.rs`, `canonicity_varying_difficulty.rs`: the same classes (tamper → rc 3/4, PI mismatches → rc 5).
- Every other call of `check_cyclic_proof_verifier_data` in tests (`consensus_gate.rs` lines 551-1970, `history_fold.rs:91`, `testkit.rs:3928`) is a positive `.unwrap()` on an honest proof.
- `vd_pinning_adversarial.rs` tests the *wrap* VD pin (in-circuit constants), not the fold's native cyclic check.
- `p2p_aggproof_consensus.py` sends garbage SAGG bytes, which fail decode.

No mutation runner covers the check either. `ci/mutants_fold_release.py` mutates `abi.rs`, but only its release-screen code. `fold_step`/`fold_wrap`/`fold_bridge` mutate `canonicity.rs` and the wrap. `ci/binding_coverage.tsv` has no row for the native cyclic VD pin or the external aggregate PI binding.

So the mutant "replace `check_cyclic_proof_verifier_data(...).is_ok() && vk.verify(...)` with `vk.verify(...)`" survives:
- every gate test (honest proofs still verify; every negative still fails for its own reason);
- the full-tier `fold_vk_pin` (the circuit and VK are unchanged);
- the release record's required mutation matrices (none targets it);
- the node KAT and functional tests.

## Attack Scenario and Steps

This is a regression-guard gap, not a live attack on the current code:
1. A refactor of `verify_aggregate_impl` drops or weakens the cyclic VD check. Examples: the check is moved behind a feature flag like the history anchor already is; it is reordered so a panic in `from_slice` is caught as success; or `&&` becomes `||`.
2. `ci/gate.sh` in the full tier, `ci/release.sh` and the release record all report green. The release ships.
3. A prover now builds a base-step proof (cond = 0, height 1) of the honest fold circuit whose VD tail is the verifier data of a different cyclic circuit with the same common data. This is possible because at cond = 0 the predecessor slot is the dummy branch. Its verifier data is a free witness (`dummy_proof_and_vk` → `add_virtual_verifier_data`, `dummy_circuit.rs:147-156`), and the VD tail is only connected to the (unverified) cyclic-proof target (`cyclic_recursion.rs:155-164`).
4. At height 2 the honest circuit verifies that "predecessor" under the foreign verifier data taken from its own public inputs. Whatever the foreign circuit proves becomes the carried state, so a false aggregate is accepted.

**Attack Requirements and Assumptions:**
- Requires the regression to be introduced first (developer error). The adversary then only needs prover compute.
- Realistic because the check is a single expression with no test that fails when it is removed. The adjacent history-anchor check already sits under `#[cfg(feature = "history")]`, which shows these checks do get conditionalised.

## Impact on Users

Today, none: the check is present. The impact is on assurance. A soundness-critical native check that the spec calls out by name ("verifiers MUST …", "in addition to successful proof verification") has no rejecting evidence, and is exactly the kind of check a cleanup could drop silently. If it were dropped, nodes, the daemon and the history-receipt path would accept false aggregates, and these would be relayed, served to light clients and used as fold predecessors.

## Technical Details / Code Analysis

`check_cyclic_proof_verifier_data` (`cyclic_recursion.rs:211-232`) reads the VD tail with `VerifierOnlyCircuitData::from_slice(&proof.public_inputs, common_data)` and requires both cap and digest to equal the pinned key's:

```rust
let pis = VerifierOnlyCircuitData::<C, D, NUM_HASH_OUT_ELTS>::from_slice(
    &proof.public_inputs,
    common_data,
)?;
ensure!(verifier_data.constants_sigmas_cap == pis.constants_sigmas_cap);
ensure!(verifier_data.circuit_digest == pis.circuit_digest);
```

`vk.verify(proof)` alone authenticates that the *outer* proof is a proof of the pinned circuit. It says nothing about which verifier data that circuit used for its in-circuit predecessor verification. The in-circuit tie (`connect_hashes` / `connect_merkle_caps` at `cyclic_recursion.rs:155-164`) only makes the VD tail equal to the inner cyclic target's VD tail. At the base step that target is not verified. So without the native check, the VD tail is anchored to nothing (AUDIT-GUIDE §8: a set of values tied only to each other floats).

Why the existing negatives do not cover it: each one fails at a different, earlier or independent step. A flipped proof byte fails `vk.verify` (the PIs are absorbed into the transcript). PI mismatches fail at lines 135-192. Decode failures fail at lines 115-125. None constructs a proof that passes `vk.verify` with a VD tail ≠ the pinned key, which is the only input on which the check is decisive.

## Reproduction

None executed (no cargo in this container). Two ways to confirm:
- **Mutation:** in a throwaway copy, change `abi.rs:128-129` to `vk.verify(proof.clone()).is_ok()` and run `ci/gate.sh` with `GATE_TIER=full GATE_HEAVY=1`, `node/test/consensus/fold_aggregate_kat_test` and every `ci/mutants_*.py`. Expected: all green, which confirms the gap.
- **Missing negative (to add):** in `consensus_gate.rs`, build the production classed fold, prove a base step with `pw.set_verifier_data_target(&verifier_data_target, &foreign_vo)`. Here `foreign_vo` is `cyc.verifier_only` with one cap element changed, and the dummy comes from `cyclic_base_proof(&cyc.common, &foreign_vo, …)`. Then assert that `specie_verify_aggregate` returns 4 on the result while `vk.verify` alone returns `Ok`. With the mutation above, the new test must fail.

## Recommendations

- Add the negative above (base-step proof with a foreign VD tail → rc 4, and `vk.verify` alone accepts it) to the fold consensus lane. Add the same vector to `conformance/*/aggregate_kats/vectors.json` so the node KAT consumer replays it.
- Add a `mutants_fold_abi` runner (or rows in an existing runner) for each check in `verify_aggregate_impl`: the cyclic VD check, the genesis root/id, cum-work, height, network and history-anchor comparisons. Register them in `ci/binding_coverage.tsv` so the release record's matrix requirement covers the native verifier as well as the circuits.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
