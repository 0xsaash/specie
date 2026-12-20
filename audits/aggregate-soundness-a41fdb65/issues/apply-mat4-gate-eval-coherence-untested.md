# No test checks that ApplyMat4Gate's native and in-circuit evaluations agree; its `eval_fns` test runs on ArithmeticGate

**Severity**: Info
**Impact**: Verification gap only. No forged aggregate is possible today: a static reading finds that `ApplyMat4Gate::eval_unfiltered` and `eval_unfiltered_circuit` compute the same constraints in the same order. But nothing would catch a future edit that weakens the in-circuit evaluation. Such an edit would still compile, prove and verify honest folds, while the cyclic fold's in-circuit check of its predecessor would enforce less than the native verifier does.
**Validation Status**: Plausible
**Location**: `prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/apply_mat4.rs` (evals at 82-111, 140-189; tests at 292-320); `plonky2/src/gates/poseidon2_koalabear.rs` 862-905 (`apply_mat4_circuit`, `USE_EXTERNAL_PERMUTATION_GATE = true` at 48); `plonky2/src/gates/add_many.rs` 234-268; `prover/fold/specie-fold/tests/poseidon2_koalabear_gate.rs`; `ci/prover-gate.sh` 365-366
**Found by agent:** sub-property-auditor, batch = security-properties.md#recursive-plonky2-goldibear-verification-soundness/{recursive-fiat-shamir-transcript-completeness-and-order, plonk-permutation-argument-soundness, gate-constraint-combination-soundness, lookup-argument-soundness-or-absence}
**Violates security property:** `security-properties.md#gate-constraint-combination-soundness` ("every gate's native and in-circuit evaluation agree"); this is a gap in the evidence, not a known violation.
**In scope of audit?** Yes

## Description

`ApplyMat4Gate` (the 4x4 Poseidon2 external MDS block) is a GoldiBear-fork gate, not an upstream plonky2 gate. It is in the production fold circuit's gate set. Decoding `conformance/{mainnet,regtest}/fold_vk.bin` with the `SpecieGateSerializer` tag order gives `ApplyMat4 (num_ops = 1)` as the third of 16 gates. It gets there because `Poseidon2KoalaBearGate::eval_unfiltered_circuit` routes every external-layer 4x4 block through an `ApplyMat4Gate` slot (`apply_mat4_circuit`, `USE_EXTERNAL_PERMUTATION_GATE = true`). So every circuit that verifies a Poseidon2-KoalaBear-using proof in-circuit contains ApplyMat4 rows, and that includes the fold, which verifies its own predecessor. The fold's own in-circuit verification of the previous fold proof then evaluates the ApplyMat4 constraints through `ApplyMat4Gate::eval_unfiltered_circuit`.

The project's own records say a native/in-circuit divergence in a gate "compiles, proves and verifies" and must be caught by an eval-coherence test (`PLONKY2-MODIFICATIONS.md` #10; header of `specie-fold/tests/poseidon2_koalabear_gate.rs`). The project wrote such tests at the deployed degree (`D = 8`, `NHO = 8`) for `Poseidon2KoalaBearGate`, `ArithmeticSubextGate` and `MulSubextGate`, and runs them in `ci/prover-gate.sh`. ApplyMat4Gate has no such test:

- The `tests` module in `apply_mat4.rs` (lines 292-320) builds `ArithmeticGate::new_from_config(..)` in both `low_degree` and `eval_fns`. It never instantiates `ApplyMat4Gate`, so the test named for this gate checks a different gate. It is also a BabyBear/Goldilocks-config test. As the specie-fold test header notes, the vendored crate's internal `#[cfg(test)]` modules do not run in any CI lane anyway.
- `poseidon2_koalabear_gate.rs` checks `Poseidon2KoalaBearGate`'s native evaluation against its circuit evaluation. That circuit builds and proves ApplyMat4 rows, so it exercises ApplyMat4's native evaluation and base evaluation as an outer gate. It never calls `ApplyMat4Gate::eval_unfiltered_circuit`.
- `AddManyGate`, also a fork gate in the fold, is tested only on Goldilocks at `D = 2`. Its circuit evaluation is a plain sum, so the risk there is small.

## Attack Scenario and Steps

There is no attack against the current code. Read side by side, `eval_unfiltered` (82-111), `eval_unfiltered_base_one` (113-138) and `eval_unfiltered_circuit` (140-189) all compute `t01 = x0+x1`, `t23 = x2+x3`, `t0123`, `t01123`, `t01233`, `x3 = t01233 + 2*x0`, `x1 = t01123 + 2*x2`, `x0 = t01123 + t01`, `x2 = t01233 + t23`. They emit `out_i - x_i` for i = 0..3, each as D extension-valued components, in the same order. In the circuit version, multiplying by `constant_ext_algebra(from_base(2))` equals `scalar_mul(2)`, because the algebra element has a single non-zero coefficient at index 0.

The failure this gap leaves open: a later edit to `eval_unfiltered_circuit` that drops or weakens a component, say one that emits only the first coefficient. Honest fold proofs still verify natively and recursively. But a predecessor fold proof whose ApplyMat4 rows violate the dropped components would pass the in-circuit check, and those rows are what the predecessor's in-circuit Poseidon2 evaluations depend on. A prover could then present wrong Poseidon2 outputs inside a predecessor's recursive verification: wrong transcript challenges or Merkle roots for the proof it verified. Nothing in CI would flag it.

**Attack Requirements and Assumptions:**
- Requires a future code change to `apply_mat4.rs` (or a re-vendor that alters it). No attack exists today.

## Impact on Users

None today. It weakens the assurance argument for the gate-agreement sub-property on a gate the fold verifier relies on.

## Technical Details / Code Analysis

`apply_mat4.rs` 296-320 (test module):
```rust
    #[test]
    fn low_degree() {
        let gate = ArithmeticGate::new_from_config(&CircuitConfig::standard_recursion_config_gl());
        test_low_degree::<BabyBear, _, BABYBEAR_EXTENSION_FIELD_DEGREE, BABYBEAR_NUM_HASH_OUT_ELTS>(
            gate,
        );
    }

    #[test]
    fn eval_fns() -> Result<()> {
        ...
        let gate = ArithmeticGate::new_from_config(&CircuitConfig::standard_recursion_config_gl());
        test_eval_fns::<F, C, _, D, NUM_HASH_OUT_ELTS>(gate)
    }
```

`poseidon2_koalabear.rs` 862-885 (production in-circuit path that instantiates the gate):
```rust
fn apply_mat4_circuit<...>(builder, x: &mut [ExtensionTarget<D>; 4]) {
    if USE_EXTERNAL_PERMUTATION_GATE {
        let gate = super::apply_mat4::ApplyMat4Gate::<F, D>::new_from_config(&builder.config);
        let (row, op) = builder.find_slot(gate, &[], &[]);
        ... connect inputs, read outputs from the gate's output wires ...
```

Gate list decoded from `conformance/mainnet/fold_vk.bin` (stale pre-raise VK, known; the gate set is unaffected by the pending rebake): Noop, AddMany(23,2), ApplyMat4(1), Constant(2), PublicInput, BaseSum<2>(30), ReducingExtension(5), Reducing(17), ArithmeticExtension(2), Arithmetic(16), MulExtension(2), Poseidon2KoalaBear, RandomAccess(2,10,2), CosetInterpolation(2,4), Exponentiation(62), RandomAccess(4,3,2).

## Reproduction

None (no toolchain in this container). Confirming test, to add under `prover/fold/specie-fold/tests/` next to `poseidon2_koalabear_gate.rs` and list in `ci/prover-gate.sh`: build `ApplyMat4Gate::<KoalaBear, 8>::new_from_config(&CircuitConfig::standard_recursion_config_kb())` and run `test_eval_fns::<KoalaBear, Poseidon2KoalaBearConfig, _, 8, 8>` and `test_low_degree` on it. Mutation check: drop one coefficient from the circuit version's `flat_map`; the test must fail.

## Recommendations

Replace the copy-pasted `ArithmeticGate` in `apply_mat4.rs`'s test module with `ApplyMat4Gate`. Add a deployed-degree (`D = 8`, KoalaBear) eval-coherence test for `ApplyMat4Gate` and `AddManyGate` in `specie-fold/tests/` and run it in `ci/prover-gate.sh`, as was done for the Poseidon2 and subextension gates. More generally, have the gate-set test cover every gate tag that appears in a baked VK.

## Validation Information
