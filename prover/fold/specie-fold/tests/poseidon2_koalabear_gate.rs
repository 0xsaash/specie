//! Runs the production `Poseidon2KoalaBearGate` through plonky2's degree and
//! evaluation-coherence checks at the deployed extension degree (`D = 8`, `NHO = 8`).
//!
//! These tests live in `specie-fold/tests/` (and are named in `ci/prover-gate.sh`) because the
//! vendored `plonky2` crate is excluded from the `prover/fold` workspace's test targets, so its
//! internal `#[cfg(test)]` modules never run in any CI lane. A divergence between `eval_unfiltered`
//! and `eval_unfiltered_circuit` compiles, proves, and verifies while weakening in-circuit recursive
//! verification; this test catches it directly at the deployed degree.

use p3_field::extension::BinomialExtensionField;
use p3_field::{AbstractExtensionField, AbstractField};
use p3_koala_bear::KoalaBear;
use plonky2::gates::gate::Gate;
use plonky2::gates::gate_testing::test_low_degree;
use plonky2::gates::poseidon2_koalabear::Poseidon2KoalaBearGate;
use plonky2::hash::hash_types::HashOut;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::plonk::config::Poseidon2KoalaBearConfig;
use plonky2::plonk::vars::{EvaluationTargets, EvaluationVars};

const DO: usize = 8;
const NHO: usize = 8;

fn gate() -> Poseidon2KoalaBearGate<KoalaBear, DO> {
    Poseidon2KoalaBearGate::<KoalaBear, DO>::new(&CircuitConfig::standard_recursion_config_kb())
}

#[test]
fn poseidon2_koalabear_gate_declared_degree_bounds_constraints() {
    test_low_degree::<KoalaBear, Poseidon2KoalaBearGate<KoalaBear, DO>, DO, NHO>(gate());
}

#[test]
fn poseidon2_koalabear_gate_eval_unfiltered_matches_circuit_at_degree_8() {
    type Ext = BinomialExtensionField<KoalaBear, DO>;

    let g = gate();
    let num_wires = Gate::<KoalaBear, DO, NHO>::num_wires(&g);
    let num_consts = Gate::<KoalaBear, DO, NHO>::num_constants(&g);

    // Populate every extension lane with distinct non-zero base elements so degree-8 extension
    // arithmetic is genuinely exercised rather than collapsing to base-field lifts.
    let mk = |i: usize| -> Ext {
        let coeffs: [KoalaBear; DO] = std::array::from_fn(|k| {
            KoalaBear::from_canonical_usize(7 + 13 * i + 29 * k)
        });
        <Ext as AbstractExtensionField<KoalaBear>>::from_base_slice(&coeffs)
    };
    let wires: Vec<Ext> = (0..num_wires).map(mk).collect();
    let constants: Vec<Ext> = (0..num_consts).map(|i| mk(1_000 + i)).collect();
    let pi_hash = HashOut::<KoalaBear, NHO>::from_partial(&[KoalaBear::zero()]);

    let mut builder =
        CircuitBuilder::<KoalaBear, DO, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut pw = PartialWitness::new();
    let wires_t = builder.add_virtual_extension_targets(wires.len());
    let constants_t = builder.add_virtual_extension_targets(constants.len());
    pw.set_extension_targets(&wires_t, &wires);
    pw.set_extension_targets(&constants_t, &constants);
    let pi_hash_t = builder.add_virtual_hash();
    pw.set_hash_target(pi_hash_t, pi_hash);

    let evals = Gate::<KoalaBear, DO, NHO>::eval_unfiltered(
        &g,
        EvaluationVars {
            local_constants: &constants,
            local_wires: &wires,
            public_inputs_hash: &pi_hash,
        },
    );
    let evals_t = Gate::<KoalaBear, DO, NHO>::eval_unfiltered_circuit(
        &g,
        &mut builder,
        EvaluationTargets {
            local_constants: &constants_t,
            local_wires: &wires_t,
            public_inputs_hash: &pi_hash_t,
        },
    );
    assert_eq!(
        evals.len(),
        evals_t.len(),
        "Poseidon2KoalaBearGate constraint counts differ between native and circuit evaluation"
    );
    pw.set_extension_targets(&evals_t, &evals);

    let data = builder.build::<Poseidon2KoalaBearConfig>();
    data.prove(pw).expect(
        "Poseidon2KoalaBearGate eval_unfiltered and eval_unfiltered_circuit disagree at degree 8",
    );
}
