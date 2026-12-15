//! Differential test: the hand-rolled in-circuit Poseidon2 width-24 permutation (c_perm24) against
//! the native poseidon2_w24::perm_block.
//! c_perm24 is the hash used for every Merkle node, the challenger and the fold in the recursion,
//! and is not plonky2's built-in gate. A divergence on an input no end-to-end test hits would be a
//! silent soundness hole. This runs the actual gadget in a circuit on edge cases and fuzzed inputs
//! and requires a bit-exact match with native.
//! A negative control replays the gadget with a wrong internal-layer sum coefficient and requires
//! a mismatch, so the positive leg cannot pass vacuously.

use p3_field::AbstractField;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::iop::target::Target;
use specie_fold::gadgets::{c_cube, c_ext_layer24, c_perm24};
use specie_fold::{C, D, NHO};
use specie_prover::poseidon2_w24::{internal_diag_u32, perm_block, Consts24, F, INTERNAL_SUM_COEFF24};

const KOALA_ORDER: u32 = 2_130_706_433;

fn next_f(s: &mut u64) -> F {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    F::from_canonical_u32(((*s >> 33) as u32) % KOALA_ORDER)
}

#[test]
fn c_perm24_gadget_matches_native_poseidon2_w24() {
    let c = Consts24::frozen();

    let mut b = CircuitBuilder::<F, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let inp: [_; 24] = core::array::from_fn(|_| b.add_virtual_target());
    let out = c_perm24(&mut b, &c, inp);
    assert_eq!(out.len(), 12);
    for t in &out {
        b.register_public_input(*t);
    }
    let data = b.build::<C>();

    let mut cases: Vec<[F; 24]> = vec![
        [F::zero(); 24],
        [F::one(); 24],
        core::array::from_fn(|i| F::from_canonical_u32(i as u32)),
    ];
    let mut seed = 0xC0FFEE_D00D_u64;
    for _ in 0..12 {
        cases.push(core::array::from_fn(|_| next_f(&mut seed)));
    }

    for input in &cases {
        let mut pw = PartialWitness::new();
        for i in 0..24 {
            pw.set_target(inp[i], input[i]);
        }
        let proof = data.prove(pw).expect("c_perm24 gadget proves");
        let got: [F; 12] = core::array::from_fn(|i| proof.public_inputs[i]);
        let native = perm_block(&c, input).1;
        assert_eq!(
            got, native,
            "c_perm24 in-circuit output != native poseidon2_w24::perm_block — the hand-rolled recursion hash \
             DIVERGES from native (silent soundness hole). input = {input:?}",
        );
    }
}

fn c_perm24_with_sum_coeff(
    b: &mut CircuitBuilder<F, D, NHO>,
    c24: &Consts24,
    input: [Target; 24],
    sum_coeff: u32,
) -> [Target; 12] {
    let coeff = F::from_canonical_u32(sum_coeff);
    let diag = internal_diag_u32();
    let int_layer = |b: &mut CircuitBuilder<F, D, NHO>, st: &mut [Target; 24]| {
        let full = b.add_many(st.iter().copied());
        let scaled = b.mul_const(coeff, full);
        for i in 0..24 {
            st[i] = b.mul_const_add(F::from_canonical_u32(diag[i]), st[i], scaled);
        }
    };
    let mut st = input;
    c_ext_layer24(b, &mut st);
    for k in 0..4 {
        for i in 0..24 {
            let xc = b.add_const(st[i], c24.beg[k][i]);
            st[i] = c_cube(b, xc);
        }
        c_ext_layer24(b, &mut st);
    }
    for k in 0..23 {
        let xc = b.add_const(st[0], c24.part[k]);
        st[0] = c_cube(b, xc);
        int_layer(b, &mut st);
    }
    for k in 0..4 {
        for i in 0..24 {
            let xc = b.add_const(st[i], c24.end[k][i]);
            st[i] = c_cube(b, xc);
        }
        c_ext_layer24(b, &mut st);
    }
    core::array::from_fn(|i| st[i])
}

#[test]
fn c_int_layer24_sum_coefficient_is_load_bearing() {
    let c = Consts24::frozen();
    let input: [F; 24] = core::array::from_fn(|i| F::from_canonical_u32((i as u32) * 7 + 3));
    let native = perm_block(&c, &input).1;

    for (coeff, must_match) in [
        (INTERNAL_SUM_COEFF24, true),
        (1u32, false),
        (0u32, false),
        (INTERNAL_SUM_COEFF24 + 1, false),
    ] {
        let mut b = CircuitBuilder::<F, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let inp: [_; 24] = core::array::from_fn(|_| b.add_virtual_target());
        let out = c_perm24_with_sum_coeff(&mut b, &c, inp, coeff);
        for t in &out {
            b.register_public_input(*t);
        }
        let data = b.build::<C>();

        let mut pw = PartialWitness::new();
        for i in 0..24 {
            pw.set_target(inp[i], input[i]);
        }
        let proof = data.prove(pw).expect("replay gadget proves");
        let got: [F; 12] = core::array::from_fn(|i| proof.public_inputs[i]);
        if must_match {
            assert_eq!(got, native, "the live sum coefficient must reproduce native perm_block");
        } else {
            assert_ne!(
                got, native,
                "sum coefficient {coeff} must NOT reproduce native perm_block — the coefficient would not be load-bearing, so the positive differential would prove nothing about it"
            );
        }
    }
}
