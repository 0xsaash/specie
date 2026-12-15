//! In-circuit `a >= b` for 2x16-bit values: `CmpGe24Air` verifies iff `a >= b`.
//! Used for `expiry >= height` and `realized <= fee_max`. Checks the boundary cases, that a < b is
//! unprovable, and that a witnessed limb not matching the public input is rejected.
//! Run with `--release` (debug check_constraints panics on the intentional `a < b` negatives).

use p3_uni_stark::{prove, verify};
use specie_prover::air::cmp_ge24::{build_trace, public_inputs, CmpGe24Air};
use specie_prover::config::make_config;

fn split(v: u32) -> (u32, u32) {
    (v & 0xFFFF, (v >> 16) & 0xFFFF)
}

fn ge_verifies(a: u32, b: u32) -> bool {
    let cfg = make_config();
    let air = CmpGe24Air;
    let (al, ah) = split(a);
    let (bl, bh) = split(b);
    let pis = public_inputs(al, ah, bl, bh);
    let proof = prove(&cfg, &air, build_trace(al, ah, bl, bh, 2), &pis);
    verify(&cfg, &air, &proof, &pis).is_ok()
}

#[test]
fn cmp_ge_verifies_iff_ge() {
    assert!(ge_verifies(100, 50), "a > b verifies");
    assert!(ge_verifies(100, 100), "a == b verifies (inclusive boundary)");
    assert!(ge_verifies(0x0001_0000, 0x0000_FFFF), "carry across the limb boundary: a ≥ b");
    assert!(ge_verifies(u32::MAX, u32::MAX), "A_MAX-scale a == b");
    assert!(ge_verifies(1_000_000, 1), "expiry ≥ height (typical)");

    assert!(!ge_verifies(50, 100), "a < b is unprovable");
    assert!(!ge_verifies(100, 101), "a < b by one is unprovable (tight)");
    assert!(!ge_verifies(0x0000_FFFF, 0x0001_0000), "borrow across the limb boundary: a < b unprovable");
    assert!(!ge_verifies(0, 1), "expired: expiry(0) < height(1) unprovable");
}

#[test]
fn cmp_ge_limb_binding_is_sound() {
    let cfg = make_config();
    let air = CmpGe24Air;
    let pis = public_inputs(100, 0, 50, 0);
    let bad_trace = build_trace(40, 0, 50, 0, 2);
    let p = prove(&cfg, &air, bad_trace, &pis);
    assert!(verify(&cfg, &air, &p, &pis).is_err(), "witnessed a_lo != PI a_lo must be unprovable");
}
