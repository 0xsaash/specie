//! ASERT difficulty reference tests (spec sec 6, def:asert).
//! Two layers: the ported `arith_uint256` arithmetic is checked against independent `u128` and
//! reference computations, and the ASERT producer is checked for the structural invariants of the spec.
//! Those are height independence on schedule (which reproduces MAX_TARGET exactly, with no offset),
//! monotonicity (faster blocks give a harder target, slower an easier one), the dt = 0 boundary, and
//! the upper clamp. Absolute vectors live in `conformance/difficulty_kats.json`, the differential
//! contract against the node's `pow.cpp`, and are re-verified in `v3_conformance.rs`.

use specie_prover::difficulty::{
    asert_nbits, asert_target, U256, HALFLIFE_SECONDS, INTERVAL_SECONDS,
};
use specie_prover::header::{nbits_from_target, target_from_nbits};

/// Testnet MAX_TARGET, 2^232 (compact `0x1e010000`), which is also the ASERT anchor target.
fn max_target() -> [u8; 32] { target_from_nbits(0x1e01_0000).unwrap() }


#[test]
fn u256_roundtrip_and_arithmetic() {
    let mut b = [0u8; 32];
    for i in 0..32 { b[i] = (i as u8) * 7 + 1; }
    assert_eq!(U256::from_be_bytes(&b).to_be_bytes(), b, "be-bytes round-trip");

    let x: u128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
    let mut xb = [0u8; 32];
    xb[16..32].copy_from_slice(&x.to_be_bytes());
    let u = U256::from_be_bytes(&xb);
    let val = |u: U256| -> u128 { u128::from_be_bytes(u.to_be_bytes()[16..32].try_into().unwrap()) };

    assert_eq!(val(u.mul_u32(0)), 0, "× 0");
    assert_eq!(val(u.mul_u32(1)), x, "× 1");
    let small: u128 = 0x1234_5678_9abc_def0;
    let mut sb = [0u8; 32]; sb[24..32].copy_from_slice(&(small as u64).to_be_bytes());
    let us = U256::from_be_bytes(&sb);
    assert_eq!(val(us.mul_u32(131_071)), small * 131_071, "× factor matches u128");
    assert_eq!(val(us.shl(40)), (small << 40) & u128::MAX, "<< 40");
    assert_eq!(val(us.shr(13)), small >> 13, ">> 13");
    assert_eq!(val(us.shl(7).shr(7)), small, "<<7>>7 round-trips for headroom value");
    assert!(U256::from_be_bytes(&max_target()).gt(&us), "2^232 > small");
    assert!(!us.gt(&us), "not strictly > itself");
}

// spec: def:asert

#[test]
fn asert_on_schedule_is_height_independent() {
    let max = max_target();
    let on_sched = |h: u64| asert_nbits(1, 0, &max, h, INTERVAL_SECONDS * (h as i64 - 2), &max);
    let n2 = on_sched(2);
    for h in [3u64, 10, 100, 1000, 210_000] {
        assert_eq!(on_sched(h), n2, "on-schedule nBits must be height-independent (h={h})");
    }
    let t2 = asert_target(1, 0, &max, 2, 0, &max);
    assert_eq!(t2, max, "on-schedule target == MAX_TARGET exactly (exponent 0)");
}

/// With dt = 0 the target is exactly MAX_TARGET, the boundary between clamped and unclamped.
#[test]
fn asert_dt_zero_equals_max_target() {
    let max = max_target();
    let t = asert_target(1, 0, &max, 100, INTERVAL_SECONDS * 98, &max);
    assert_eq!(t, max, "dt=0 reproduces MAX_TARGET exactly");
}

/// Faster blocks give a smaller target and slower ones a larger target, clamped at MAX_TARGET.
#[test]
fn asert_monotonic_and_clamped() {
    let max = max_target();
    let target_at = |pt: i64| U256::from_be_bytes(&asert_target(1, 0, &max, 3, pt, &max));
    let mut prev = target_at(0);
    for pt in [200i64, 400, 600, 1200, 3600, 100_000] {
        let cur = target_at(pt);
        assert!(cur.gt(&prev) || cur == prev, "target non-decreasing as blocks slow (pt={pt})");
        prev = cur;
    }
    assert!(U256::from_be_bytes(&max).gt(&target_at(0)), "very-fast block is strictly harder than MAX");
    assert_eq!(target_at(1_000_000).to_be_bytes(), max, "slow block clamps to MAX_TARGET");
    for pt in [0i64, 600, 100_000] {
        let nb = asert_nbits(1, 0, &max, 3, pt, &max);
        let t = target_from_nbits(nb).expect("prescribed nBits decodes");
        assert!(!U256::from_be_bytes(&t).is_zero(), "target > 0");
        assert!(!U256::from_be_bytes(&t).gt(&U256::from_be_bytes(&max)), "target ≤ MAX_TARGET");
        assert_eq!(nbits_from_target(&t), nb, "prescribed nBits is canonical (round-trips)");
    }
}

/// The spec's exponent numerator equals the node's `pow.cpp` form, with the caller adding one interval.
#[test]
fn asert_exponent_matches_node_form() {
    let (h_anchor, t_anchor, h, t) = (1i64, 1000i64, 50i64, 1000 + 600 * 40);
    let spec = (t - t_anchor) - INTERVAL_SECONDS * (h - 1 - h_anchor);
    let n_time_diff = (t - t_anchor) + INTERVAL_SECONDS;
    let n_height_diff = (h - 1) - h_anchor;
    let node = n_time_diff - INTERVAL_SECONDS * (n_height_diff + 1);
    assert_eq!(spec, node, "spec numerator == pow.cpp (nTimeDiff + I) − I·(nHeightDiff+1)");
    assert_eq!(HALFLIFE_SECONDS, 288 * INTERVAL_SECONDS, "λ = 288·I (2 days)");
}

// spec: def:asert
/// Large drift saturates to MAX_TARGET instead of wrapping at 256 bits to a tiny target.
#[test]
fn asert_saturates_instead_of_wrapping_at_large_drift() {
    let max = max_target();
    let pt_for = |dt: i64| dt + INTERVAL_SECONDS;
    assert_eq!(
        asert_target(1, 0, &max, 3, pt_for(8 * HALFLIFE_SECONDS), &max),
        max,
        "dt = 8λ (shifts = 8, the first overflowing shift) must clamp to MAX_TARGET, not wrap"
    );
    assert_eq!(
        asert_target(1, 0, &max, 3, pt_for(7 * HALFLIFE_SECONDS), &max),
        max,
        "dt = 7λ (shifts = 7) clamps to MAX_TARGET"
    );
    for k in 8..24i64 {
        for extra in [0i64, 1, HALFLIFE_SECONDS / 3, HALFLIFE_SECONDS - 1] {
            let dt = k * HALFLIFE_SECONDS + extra;
            assert_eq!(
                asert_target(1, 0, &max, 3, pt_for(dt), &max),
                max,
                "dt = {k}λ + {extra} must clamp to MAX_TARGET"
            );
        }
    }
}

#[test]
fn asert_fractional_overflow_regression() {
    let max = max_target();
    let pt = 1_382_403 + INTERVAL_SECONDS;
    assert_eq!(
        asert_target(1, 0, &max, 3, pt, &max),
        max,
        "shifts = 8 with frac = 1 must still clamp to MAX_TARGET"
    );

    let dt = pt - INTERVAL_SECONDS * (3 - 1 - 1);
    let exponent = (dt * 65536) / HALFLIFE_SECONDS;
    let shifts = exponent >> 16;
    let frac = (exponent & 0xffff) as u64;
    assert_eq!((shifts, frac), (8, 1), "the witness really is shifts = 8, frac = 1");
    let factor = 65536
        + ((195_766_423_245_049u64 * frac
            + 971_821_376u64 * frac * frac
            + 5_127u64 * frac * frac * frac
            + (1u64 << 47))
            >> 48);
    assert_eq!(factor, 65537, "factor at frac = 1");
    let wrapped = U256::from_be_bytes(&max)
        .mul_u32(factor as u32)
        .shl(shifts as u32)
        .shr(16);
    assert!(
        wrapped.to_be_bytes() != max,
        "the 256-bit form must differ here, else this test discriminates nothing"
    );
    assert!(!wrapped.is_zero(), "frac != 0 does not wrap to zero — that is the point of this case");
    assert!(U256::from_be_bytes(&max).gt(&wrapped), "the wrapped target is strictly harder than MAX");
}
