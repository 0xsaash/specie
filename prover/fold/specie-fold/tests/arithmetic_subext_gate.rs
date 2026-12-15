//! Runs `ArithmeticSubextGate` through plonky2's gate harnesses at the target shape:
//! degree-4 arithmetic inside a degree-8 circuit.
//! These tests live here because only the `prover/fold` workspace applies the `[patch]` that gives
//! KoalaBear its degree-8 extension.
//! The coherence test is the important one: it checks that `eval_unfiltered` and
//! `eval_unfiltered_circuit` agree, a divergence that is a soundness bug no other test detects.
//! The low-degree test checks the declared `degree()` against the constraints actually produced.

use plonky2::gates::arithmetic_subext::ArithmeticSubextGate;
use plonky2::gates::multiplication_subext::MulSubextGate;
use plonky2::gates::gate_testing::{test_eval_fns, test_low_degree};
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::plonk::config::Poseidon2KoalaBearConfig;
use p3_koala_bear::KoalaBear;

const DO: usize = 8;
const DS: usize = 4;
const NHO: usize = 8;

fn gate() -> ArithmeticSubextGate<DS> {
    ArithmeticSubextGate::<DS>::new_from_config(&CircuitConfig::standard_recursion_config_kb())
}

#[test]
fn the_declared_degree_bounds_the_constraints() {
    test_low_degree::<KoalaBear, ArithmeticSubextGate<DS>, DO, NHO>(gate())
}

#[test]
fn native_and_in_circuit_evaluation_are_coherent() {
    coherence_check(gate());
}

fn coherence_check<G: plonky2::gates::gate::Gate<KoalaBear, DO, NHO>>(g: G) {
    use p3_field::extension::BinomialExtensionField;
    use plonky2::hash::hash_types::HashOut;
    use plonky2::iop::witness::{PartialWitness, WitnessWrite};
    use plonky2::plonk::circuit_builder::CircuitBuilder;
    use plonky2::plonk::vars::{EvaluationTargets, EvaluationVars};
    use plonky2::gates::gate::Gate;
    use p3_field::AbstractField;

    type Ext = BinomialExtensionField<KoalaBear, DO>;
    let num_wires = Gate::<KoalaBear, DO, NHO>::num_wires(&g);
    let num_consts = Gate::<KoalaBear, DO, NHO>::num_constants(&g);

    let mk = |i: usize| -> Ext {
        <Ext as p3_field::AbstractExtensionField<KoalaBear>>::from_base(
            KoalaBear::from_canonical_usize(7 + 13 * i),
        )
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
        EvaluationVars { local_constants: &constants, local_wires: &wires, public_inputs_hash: &pi_hash },
    );
    let evals_t = Gate::<KoalaBear, DO, NHO>::eval_unfiltered_circuit(
        &g,
        &mut builder,
        EvaluationTargets { local_constants: &constants_t, local_wires: &wires_t, public_inputs_hash: &pi_hash_t },
    );
    assert_eq!(evals.len(), evals_t.len(), "constraint counts differ between the two evaluations");
    pw.set_extension_targets(&evals_t, &evals);

    let data = builder.build::<Poseidon2KoalaBearConfig>();
    data.prove(pw).expect(
        "eval_unfiltered and eval_unfiltered_circuit disagree: a divergence here is a soundness \
         bug that still compiles, proves and verifies",
    );
}

#[test]
fn eval_fns_via_the_generic_harness() {
    test_eval_fns::<KoalaBear, Poseidon2KoalaBearConfig, ArithmeticSubextGate<DS>, DO, NHO>(gate())
        .expect("arithmetic gate: generic harness");
    test_eval_fns::<KoalaBear, Poseidon2KoalaBearConfig, MulSubextGate<DS>, DO, NHO>(mul_gate())
        .expect("mul gate: generic harness");
}

#[test]
fn packs_four_operations_per_row_independently_of_the_circuit_degree() {
    let cfg = CircuitConfig::standard_recursion_config_kb();
    assert_eq!(cfg.num_routed_wires, 64, "profile changed; revisit the arithmetic below");
    let g = gate();
    assert_eq!(g.num_ops, 64 / (4 * DS), "operations per row");
    assert_eq!(g.num_ops, 4, "4 ops/row, matching the degree-4-in-degree-4 baseline");
    assert_eq!(64 / (4 * DO), 2, "a degree-8 gate would manage only 2 ops/row");
}


fn mul_gate() -> MulSubextGate<DS> {
    MulSubextGate::<DS>::new_from_config(&CircuitConfig::standard_recursion_config_kb())
}

#[test]
fn mul_declared_degree_bounds_the_constraints() {
    test_low_degree::<KoalaBear, MulSubextGate<DS>, DO, NHO>(mul_gate())
}

#[test]
fn mul_packs_five_operations_per_row() {
    let g = mul_gate();
    assert_eq!(g.num_ops, 64 / (3 * DS), "operations per row");
    assert_eq!(g.num_ops, 5, "5 ops/row, against the arithmetic gate's 4");
}

#[test]
fn mul_native_and_in_circuit_evaluation_are_coherent() {
    coherence_check(mul_gate());
}


#[test]
fn a_caller_can_multiply_at_degree_4_inside_a_degree_8_circuit_and_prove_it() {
    use p3_field::extension::BinomialExtensionField;
    use p3_field::{AbstractExtensionField, AbstractField};
    use plonky2::field::extension_algebra::SubextAlgebra;
    use plonky2::iop::ext_target::SubextTarget;
    use plonky2::iop::witness::{PartialWitness, WitnessWrite};
    use plonky2::plonk::circuit_builder::CircuitBuilder;

    type Outer = BinomialExtensionField<KoalaBear, DO>;
    let kb = KoalaBear::from_canonical_u32;
    let a_base = [kb(7), kb(1_234_567), kb(0), kb(2_130_706_000)];
    let b_base = [kb(89), kb(3), kb(999_999_937), kb(1)];

    let lift = |v: KoalaBear| <Outer as AbstractExtensionField<KoalaBear>>::from_base(v);
    let sa = SubextAlgebra::<KoalaBear, DO, DS>::from_coeffs(a_base.map(lift));
    let sb = SubextAlgebra::<KoalaBear, DO, DS>::from_coeffs(b_base.map(lift));
    let want = (sa * sb).to_coeffs();

    let mut builder =
        CircuitBuilder::<KoalaBear, DO, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut pw = PartialWitness::new();

    let mut wit_base = |b: &mut CircuitBuilder<KoalaBear, DO, NHO>,
                        pw: &mut PartialWitness<KoalaBear>,
                        v: KoalaBear| {
        let t = b.add_virtual_target();
        pw.set_target(t, v);
        t
    };
    let at = SubextTarget::<DS>(a_base.map(|v| wit_base(&mut builder, &mut pw, v)));
    let bt = SubextTarget::<DS>(b_base.map(|v| wit_base(&mut builder, &mut pw, v)));

    let got = builder.mul_subext::<DS>(at, bt);

    for i in 0..DS {
        let coeff = <Outer as AbstractExtensionField<KoalaBear>>::as_base_slice(&want[i])[0];
        let expected = builder.constant(coeff);
        builder.connect(got.0[i], expected);
    }

    let data = builder.build::<Poseidon2KoalaBearConfig>();
    let proof = data
        .prove(pw)
        .expect("the gate, its generator and the call-site wiring must agree");
    data.verify(proof).expect("and the proof must verify");
}

#[test]
fn division_and_inversion_at_degree_4_inside_a_degree_8_circuit() {
    use p3_field::extension::BinomialExtensionField;
    use p3_field::{AbstractExtensionField, AbstractField, Field};
    use plonky2::iop::ext_target::SubextTarget;
    use plonky2::iop::witness::{PartialWitness, WitnessWrite};
    use plonky2::plonk::circuit_builder::CircuitBuilder;

    type Inner = BinomialExtensionField<KoalaBear, DS>;
    let kb = KoalaBear::from_canonical_u32;
    let x_base = [kb(5), kb(0), kb(77), kb(2)];
    let y_base = [kb(3), kb(11), kb(0), kb(1)];

    let as_inner = |c: [KoalaBear; DS]| <Inner as AbstractExtensionField<KoalaBear>>::from_base_slice(&c);
    let x = as_inner(x_base);
    let y = as_inner(y_base);
    let want_quot = x * y.inverse();
    let want_inv = y.inverse();

    let mut builder =
        CircuitBuilder::<KoalaBear, DO, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut pw = PartialWitness::new();
    let wit = |b: &mut CircuitBuilder<KoalaBear, DO, NHO>,
                   pw: &mut PartialWitness<KoalaBear>,
                   v: KoalaBear| {
        let t = b.add_virtual_target();
        pw.set_target(t, v);
        t
    };
    let xt = SubextTarget::<DS>(x_base.map(|v| wit(&mut builder, &mut pw, v)));
    let yt = SubextTarget::<DS>(y_base.map(|v| wit(&mut builder, &mut pw, v)));

    let quot = builder.div_subext::<DS>(xt, yt);
    let inv = builder.inverse_subext::<DS>(yt);

    for (got, want) in [(quot, want_quot), (inv, want_inv)] {
        let coeffs = <Inner as AbstractExtensionField<KoalaBear>>::as_base_slice(&want);
        for i in 0..DS {
            let expected = builder.constant(coeffs[i]);
            builder.connect(got.0[i], expected);
        }
    }

    let data = builder.build::<Poseidon2KoalaBearConfig>();
    let proof = data.prove(pw).expect("the witnessed quotient must satisfy its constraint");
    data.verify(proof).expect("and the proof must verify");
}

fn multiply_and_prove_at<const DSX: usize>()
where
    KoalaBear: p3_field::extension::BinomiallyExtendable<DSX>,
{
    use p3_field::extension::BinomialExtensionField;
    use p3_field::{AbstractExtensionField, AbstractField};
    use plonky2::field::extension_algebra::SubextAlgebra;
    use plonky2::iop::ext_target::SubextTarget;
    use plonky2::iop::witness::{PartialWitness, WitnessWrite};
    use plonky2::plonk::circuit_builder::CircuitBuilder;

    type Outer = BinomialExtensionField<KoalaBear, DO>;
    let kb = KoalaBear::from_canonical_u32;
    let a_base: [KoalaBear; DSX] = core::array::from_fn(|i| kb(7 + 1_234_567 * (i as u32 + 1)));
    let b_base: [KoalaBear; DSX] = core::array::from_fn(|i| kb(89 + 7_654_321 * (i as u32 + 1)));

    let lift = |v: KoalaBear| <Outer as AbstractExtensionField<KoalaBear>>::from_base(v);
    let sa = SubextAlgebra::<KoalaBear, DO, DSX>::from_coeffs(a_base.map(lift));
    let sb = SubextAlgebra::<KoalaBear, DO, DSX>::from_coeffs(b_base.map(lift));
    let want = (sa * sb).to_coeffs();

    let mut builder =
        CircuitBuilder::<KoalaBear, DO, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut pw = PartialWitness::new();
    let mut wit = |b: &mut CircuitBuilder<KoalaBear, DO, NHO>,
                   pw: &mut PartialWitness<KoalaBear>,
                   v: KoalaBear| {
        let t = b.add_virtual_target();
        pw.set_target(t, v);
        t
    };
    let at = SubextTarget::<DSX>(a_base.map(|v| wit(&mut builder, &mut pw, v)));
    let bt = SubextTarget::<DSX>(b_base.map(|v| wit(&mut builder, &mut pw, v)));
    let got = builder.mul_subext::<DSX>(at, bt);

    for i in 0..DSX {
        let coeff = <Outer as AbstractExtensionField<KoalaBear>>::as_base_slice(&want[i])[0];
        let expected = builder.constant(coeff);
        builder.connect(got.0[i], expected);
    }

    let data = builder.build::<Poseidon2KoalaBearConfig>();
    let proof = data.prove(pw).unwrap_or_else(|e| {
        panic!("DS={DSX} inside D={DO}: gate, generator and wiring must agree, got {e:?}")
    });
    data.verify(proof).expect("and the proof must verify");
}

#[test]
fn multiply_and_prove_at_degree_4_inside_8() {
    multiply_and_prove_at::<4>();
}

#[test]
fn multiply_and_prove_at_degree_8_inside_8() {
    multiply_and_prove_at::<8>();
}
