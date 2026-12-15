//! Height-limb aliasing check: does the accepted-proof path pin the integer value of the height limbs?
//!
//! This test does NOT run the production AIR evaluator or the expiry borrow constraints. It re-
//! implements two constraint shapes (field reconstruction of the height and the emission
//! era/remainder check), so a pass is evidence about those shapes as transcribed, not about the
//! production constraint system. It shows a 16-bit limb pair can equal the honest height as a field
//! element yet differ from it by the field prime as an integer, and that the emission check bounds
//! the field height below six halving intervals, so the alias does not change the derived emission.
//! The height public input is read as a field combination by the coinbase-salt, emission and
//! release checks, and as separate limbs only by the expiry weld on a tx-start row.

use p3_field::{PrimeField32, AbstractField};
use specie_prover::state_machine::{EMISSION_INITIAL, HALVING_INTERVAL};

type F = p3_koala_bear::KoalaBear;

const P: u64 = 2130706433;

/// Field combination of the height limbs read by all consumers except the expiry weld.
fn height_field(lo: u64, hi: u64) -> F {
    F::new(lo as u32) + F::new(hi as u32) * F::new(1 << 16)
}

/// Integer reconstruction of the height from its two 16-bit limbs.
fn height_integer(lo: u64, hi: u64) -> u64 {
    lo + 65536 * hi
}

/// Returns the (era, rem) the emission check admits for the height, if any.
fn emission_bound_satisfying(lo: u64, hi: u64) -> Option<(u64, u64)> {
    let h = height_field(lo, hi);
    for era in 0..6u64 {
        for rem in 0..HALVING_INTERVAL {
            if rem >= (1 << 18) {
                continue;
            }
            let rhs = F::new((era * HALVING_INTERVAL) as u32) + F::new(rem as u32);
            if rhs == h {
                return Some((era, rem));
            }
        }
    }
    None
}

#[test]
fn the_alias_satisfies_every_pi_height_consumer() {
    let (honest_lo, honest_hi) = (1u64, 0u64);
    let (alias_lo, alias_hi) = (2u64, 32512u64);

    assert!(alias_lo < (1 << 16) && alias_hi < (1 << 16), "the alias limbs must be 16-bit to be admissible at :5186");

    assert_eq!(height_field(honest_lo, honest_hi), height_field(alias_lo, alias_hi),
        "the alias must be field-equal to the honest assignment");

    assert_eq!(height_integer(honest_lo, honest_hi), 1);
    assert_eq!(height_integer(alias_lo, alias_hi), P + 1);
    assert_ne!(height_integer(honest_lo, honest_hi), height_integer(alias_lo, alias_hi));

    let honest = emission_bound_satisfying(honest_lo, honest_hi).expect("the emission bound must admit the honest assignment");
    let alias = emission_bound_satisfying(alias_lo, alias_hi).expect("the transcribed emission-bound shape admits the alias");
    assert_eq!(honest, (0, 1));
    assert_eq!(alias, (0, 1), "the alias selects the SAME era and rem — the emission bound is blind to it");

    let em = |era: u64| EMISSION_INITIAL >> era;
    assert_eq!(em(honest.0), em(alias.0), "the alias does not change the derived emission");

    eprintln!("no INSPECTED-AND-TRANSCRIBED constraint shape rejects the alias.");
    eprintln!("      (the production AIR evaluator and the expiry borrow chain are NOT executed here)");
    eprintln!("      field value   honest={} alias={}  (equal)", height_field(honest_lo, honest_hi).as_canonical_u32(), height_field(alias_lo, alias_hi).as_canonical_u32());
    eprintln!("      integer sum   honest={} alias={}  (differ by p)", height_integer(honest_lo, honest_hi), height_integer(alias_lo, alias_hi));
    eprintln!("      emission bound (era,rem) honest={:?} alias={:?}", honest, alias);
}

#[test]
fn emission_derivation_bounds_the_field_height_below_1_260_000() {
    let bound = 6 * HALVING_INTERVAL;
    assert_eq!(bound, 1_260_000);
    assert!(bound < P, "the emission bound must be below the field prime to pin a unique integer representative");

    for era in 0..6u64 {
        let max = era * HALVING_INTERVAL + (HALVING_INTERVAL - 1);
        assert!(max < bound);
        let h = F::new((era * HALVING_INTERVAL) as u32) + F::new((HALVING_INTERVAL - 1) as u32);
        assert_eq!(h.as_canonical_u32() as u64, max, "canonical representative equals the integer value");
    }

    assert!(emission_bound_satisfying(1_260_000 & 0xFFFF, 1_260_000 >> 16).is_none(),
        "the emission bound must reject a field height of exactly 6*HALVING_INTERVAL");
    assert!(emission_bound_satisfying(2_000_000 & 0xFFFF, 2_000_000 >> 16).is_none(),
        "the emission bound must reject a field height well above the launch domain");
}

#[test]
fn every_launch_domain_height_has_a_16_bit_alias() {
    let mut aliased = 0u64;
    for h in [0u64, 1, 2, 209_999, 210_000, 1_000_000, 1_259_999] {
        let target = h + P;
        let (lo, hi) = (target & 0xFFFF, target >> 16);
        if lo < (1 << 16) && hi < (1 << 16) {
            aliased += 1;
            assert_eq!(height_field(lo, hi), height_field(h & 0xFFFF, h >> 16),
                "the aliased pair must be field-equal");
            assert_eq!(height_integer(lo, hi), h + P, "and integer-unequal by exactly p");
        }
    }
    assert_eq!(aliased, 7, "every sampled launch-domain height admits a 16-bit aliased pair");
}
