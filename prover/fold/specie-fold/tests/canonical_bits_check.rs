//! Tests the recursive verifier's canonical bit-decomposition check (assert_canonical_bits), used by
//! low_bits on the wrap circuit's grinding challenge and FRI query index.
//! KoalaBear's order is 2^31 - 2^24 + 1, so every x < 2^24 - 1 has two 31-bit decompositions, x and
//! x + ORDER. The check must reject the alias form and accept every canonical form.
//! Negatives drive the check on free boolean targets, since low_bits' own generator always writes
//! canonical bits. The alias patterns prove if the check's sign is wrong, so these tests guard against
//! a vacuous check. Run with --release.

use p3_field::{AbstractField, PrimeField64};
use p3_koala_bear::KoalaBear;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::hash::hash_types::RichField;
use specie_fold::config::{C, D, NHO};

const ORDER: u64 = (1u64 << 31) - (1u64 << 24) + 1;
const NBITS: usize = 31;

/// Proves and verifies a 31-bit circuit with the canonical check; false on any failure or panic.
fn pattern_proves(pattern: u64) -> bool {
    assert!(pattern < 1 << NBITS);
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let bits: Vec<_> = (0..NBITS).map(|_| b.add_virtual_bool_target_safe()).collect();
    b.assert_canonical_bits(&bits);
    let data = b.build::<C>();
    let mut pw = PartialWitness::new();
    for (i, t) in bits.iter().enumerate() {
        pw.set_bool_target(*t, (pattern >> i) & 1 == 1);
    }
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| data.prove(pw))) {
        Ok(Ok(proof)) => data.verify(proof).is_ok(),
        _ => false,
    }
}

#[test]
fn field_shape_matches_the_gadget_assumption() {
    assert_eq!(KoalaBear::EXP0, 31);
    assert_eq!(KoalaBear::EXP1, 24);
    assert_eq!(KoalaBear::ORDER_U64, ORDER);
}

#[test]
fn canonical_patterns_prove() {
    for x in [0u64, 1, 5, (1 << 24) - 2, (1 << 24) - 1, 1 << 24, 0x1234_5678, ORDER - 2, ORDER - 1] {
        assert!(x < ORDER);
        assert!(pattern_proves(x), "canonical pattern {x:#x} MUST prove");
    }
}

#[test]
fn alias_patterns_are_unprovable() {
    for x in [0u64, 1, 5, 0xABCDE, (1 << 24) - 2] {
        let alias = x + ORDER;
        assert!(alias >= ORDER && alias < 1 << 31);
        assert!(!pattern_proves(alias), "alias pattern {alias:#x} (= {x:#x} + ORDER) MUST be unprovable");
    }
}

#[test]
fn low_bits_honest_witness_proves() {
    for x in [0u64, 5, (1 << 24) - 2, ORDER - 2, ORDER - 1] {
        let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let t = b.add_virtual_target();
        let low = b.low_bits(t, 24, false, NBITS);
        assert_eq!(low.len(), 24);
        let data = b.build::<C>();
        let mut pw = PartialWitness::new();
        pw.set_target(t, KoalaBear::from_canonical_u64(x));
        let proof = data.prove(pw).unwrap_or_else(|e| panic!("honest low_bits witness {x:#x} must prove: {e:?}"));
        data.verify(proof).expect("honest low_bits proof must verify");
    }
}
