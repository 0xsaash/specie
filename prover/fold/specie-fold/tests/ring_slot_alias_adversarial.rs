//! Adversarial-witness test for field-modular aliasing in the ring-slot to height weld.
//! The weld constrains ring_slot to the low ring_depth bits of the new height using the canonical
//! band-check gadget c_canonical_msg_word (31-bit decomposition plus a gate excluding [p, 2^31)).
//! The test hand-witnesses the non-canonical decomposition h + p, which equals h in the field but,
//! since p = 1 mod 128, selects a different ring slot. It asserts that witness is unprovable with the
//! band check and provable without it, so the check is shown to be load-bearing.
//! The circuit is a tiny gadget; no fold proof is built.

use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use specie_fold::{C, D, NHO};

type F = KoalaBear;
const P: u64 = 2130706433;
const RING_DEPTH: usize = 7;

/// Builds the bit-decomposition circuit (band check optional) and reports whether the witness proves.
fn proves(target_val: u64, bit_int: u64, band_check: bool) -> bool {
    std::panic::catch_unwind(|| {
        let mut b = CircuitBuilder::<F, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let target = b.add_virtual_target();
        let bits: Vec<_> = (0..31).map(|_| b.add_virtual_bool_target_safe()).collect();
        let two = b.two();
        let mut recon = b.zero();
        let mut coeff = b.one();
        for bt in &bits {
            recon = b.mul_add(bt.target, coeff, recon);
            coeff = b.mul(coeff, two);
        }
        b.connect(recon, target);
        if band_check {
            let mut is_max = bits[24].target;
            for j in 25..31 {
                is_max = b.mul(is_max, bits[j].target);
            }
            let low = b.add_many(bits[0..24].iter().map(|bt| bt.target));
            let band = b.mul(is_max, low);
            b.assert_zero(band);
        }
        let slot = b.le_sum(bits[0..RING_DEPTH].iter());
        b.register_public_input(slot);
        let data = b.build::<C>();
        let mut pw = PartialWitness::new();
        pw.set_target(target, F::from_canonical_u64(target_val % P));
        for (i, bt) in bits.iter().enumerate() {
            pw.set_bool_target(*bt, (bit_int >> i) & 1 == 1);
        }
        data.prove(pw).is_ok()
    })
    .unwrap_or(false)
}

#[test]
fn noncanonical_height_alias_rejected_by_band_check() {
    let h: u64 = 100;
    let alias = h + P;
    assert!(alias < (1 << 31), "h + p must fit the 31-bit decomposition");
    assert_ne!(
        alias % (1 << RING_DEPTH),
        h % (1 << RING_DEPTH),
        "p ≡ 1 (mod 128): the alias h+p must target a DIFFERENT ring slot than h — that is the attack"
    );

    assert!(proves(h, h, true), "canonical height decomposition must prove");

    assert!(
        !proves(h, alias, true),
        "the non-canonical alias decomposition MUST be rejected by the canonical band check"
    );

    assert!(
        proves(h, alias, false),
        "pre-fix (no band check) the alias witness proves — demonstrates the vulnerability the band check closes"
    );
}
