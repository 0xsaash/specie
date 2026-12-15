//! Tests for `SubextAlgebra`: degree-DS arithmetic with degree-D coefficients.
//! They live here because only the `prover/fold` workspace patches p3 to the vendored copy that
//! provides the degree-8 extension of KoalaBear; elsewhere these tests do not compile.
//! They check agreement with p3's own degree-4 field, a mutation control for folding at the wrong
//! degree, ring identities, and that native and in-circuit multiplication agree inside a real degree-8
//! circuit, since a gate whose two evaluations diverge would still produce verifying proofs.

use plonky2::field::extension_algebra::SubextAlgebra;


use p3_field::extension::BinomialExtensionField;
use p3_field::{AbstractExtensionField, AbstractField};
use p3_koala_bear::KoalaBear;


type Deg4 = BinomialExtensionField<KoalaBear, 4>;
type Deg8 = BinomialExtensionField<KoalaBear, 8>;
type Sub = SubextAlgebra<KoalaBear, 8, 4>;

fn kb(v: u32) -> KoalaBear {
    KoalaBear::from_canonical_u32(v)
}
fn lift(v: u32) -> Deg8 {
    <Deg8 as AbstractExtensionField<KoalaBear>>::from_base(kb(v))
}

#[test]
fn agrees_with_p3_degree_4_multiplication() {
    let a = [3u32, 1_000_003, 7, 2_130_706_432];
    let b = [11u32, 5, 999_983, 1];

    let sa = Sub::from_coeffs([lift(a[0]), lift(a[1]), lift(a[2]), lift(a[3])]);
    let sb = Sub::from_coeffs([lift(b[0]), lift(b[1]), lift(b[2]), lift(b[3])]);
    let got = (sa * sb).to_coeffs();

    let da = <Deg4 as AbstractExtensionField<KoalaBear>>::from_base_slice(
        &a.iter().map(|&v| kb(v)).collect::<Vec<_>>());
    let db = <Deg4 as AbstractExtensionField<KoalaBear>>::from_base_slice(
        &b.iter().map(|&v| kb(v)).collect::<Vec<_>>());
    let want = (da * db).as_base_slice().to_vec();

    for i in 0..4 {
        assert_eq!(
            got[i],
            <Deg8 as AbstractExtensionField<KoalaBear>>::from_base(want[i]),
            "coefficient {i} disagrees with p3's degree-4 multiplication",
        );
    }
}

#[test]
fn folding_at_the_wrong_degree_is_detected() {
    let a = [lift(3), lift(1_000_003), lift(7), lift(2_130_706_432)];
    let b = [lift(11), lift(5), lift(999_983), lift(1)];
    let correct = (Sub::from_coeffs(a) * Sub::from_coeffs(b)).to_coeffs();

    let mut wrong = [<Deg8 as AbstractField>::zero(); 4];
    let w = <Deg8 as AbstractExtensionField<KoalaBear>>::from_base(
        <KoalaBear as p3_field::extension::BinomiallyExtendable<4>>::w());
    for i in 0..4 {
        for j in 0..4 {
            let idx = (i + j) % 8;
            if idx < 4 {
                wrong[idx] += if i + j < 4 { a[i] * b[j] } else { w * a[i] * b[j] };
            }
        }
    }
    assert_ne!(
        correct, wrong,
        "folding at the wrong degree produced the same result, so the agreement test \
         above cannot distinguish a correct reduction from an incorrect one"
    );
}

#[test]
fn the_binomial_constant_coincides_so_a_wrong_degree_w_is_not_covered() {
    let w4 = <KoalaBear as p3_field::extension::BinomiallyExtendable<4>>::w();
    let w8 = <KoalaBear as p3_field::extension::BinomiallyExtendable<8>>::w();
    assert_eq!(
        w4, w8,
        "the degrees now disagree on W, so a wrong-degree W became detectable -- add a \
         mutation control for it, and remove this test"
    );
}

#[test]
fn one_is_the_identity_and_multiplication_distributes() {
    let a = Sub::from_coeffs([lift(5), lift(0), lift(17), lift(2)]);
    let b = Sub::from_coeffs([lift(1), lift(9), lift(0), lift(4)]);
    let c = Sub::from_coeffs([lift(6), lift(6), lift(6), lift(6)]);
    assert_eq!((a * Sub::one()).to_coeffs(), a.to_coeffs(), "one is not the identity");
    let lhs = (a * (b + c)).to_coeffs();
    let rhs = ((a * b) + (a * c)).to_coeffs();
    assert_eq!(lhs, rhs, "multiplication does not distribute over addition");
}


use plonky2::iop::ext_target::SubextAlgebraTarget;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::plonk::config::Poseidon2KoalaBearConfig;

#[test]
fn in_circuit_multiplication_matches_the_native_one_at_degree_4_inside_8() {
    const DO: usize = 8;
    const DS: usize = 4;
    const NHO: usize = 8;
    type Cfg = Poseidon2KoalaBearConfig;
    type Outer = BinomialExtensionField<KoalaBear, DO>;
    type SubNative = SubextAlgebra<KoalaBear, DO, DS>;

    let lift = |v: u32| {
        <Outer as AbstractExtensionField<KoalaBear>>::from_base(KoalaBear::from_canonical_u32(v))
    };
    let a_vals = [lift(7), lift(1_234_567), lift(0), lift(2_130_706_000)];
    let b_vals = [lift(89), lift(3), lift(999_999_937), lift(1)];

    let want = (SubNative::from_coeffs(a_vals) * SubNative::from_coeffs(b_vals)).to_coeffs();

    let mut builder =
        CircuitBuilder::<KoalaBear, DO, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut pw = PartialWitness::new();
    let mut wit = |b: &mut CircuitBuilder<KoalaBear, DO, NHO>,
                   pw: &mut PartialWitness<KoalaBear>,
                   v: Outer| {
        let t = b.add_virtual_extension_target();
        pw.set_extension_target(t, v);
        t
    };
    let at = SubextAlgebraTarget::<DO, DS>([
        wit(&mut builder, &mut pw, a_vals[0]),
        wit(&mut builder, &mut pw, a_vals[1]),
        wit(&mut builder, &mut pw, a_vals[2]),
        wit(&mut builder, &mut pw, a_vals[3]),
    ]);
    let bt = SubextAlgebraTarget::<DO, DS>([
        wit(&mut builder, &mut pw, b_vals[0]),
        wit(&mut builder, &mut pw, b_vals[1]),
        wit(&mut builder, &mut pw, b_vals[2]),
        wit(&mut builder, &mut pw, b_vals[3]),
    ]);
    let got = builder.mul_subext_algebra::<DS>(at, bt);

    for i in 0..DS {
        let expected = builder.constant_extension(want[i]);
        builder.connect_extension(got.0[i], expected);
    }

    let data = builder.build::<Cfg>();
    let proof = data.prove(pw).expect(
        "in-circuit degree-4 multiplication diverged from the native one: the constraint \
         asserting their equality is unsatisfiable",
    );
    data.verify(proof).expect("the equivalence proof must verify");
}
