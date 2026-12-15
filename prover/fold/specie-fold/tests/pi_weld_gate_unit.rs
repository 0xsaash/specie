//! Negative and positive tests for the generic public-input (PI) weld gate of the fold.
//! The gate must reject a component public input that is untouched, self-connected (connect(x, x)),
//! or connected only to other PIs of the same component (a closed group bound to nothing).
//! It must accept a PI that is exposed, welded to a constant, welded to another component's PI,
//! or explicitly waived. The tests build over a small real composed component, so the verifier
//! gadget's own copy constraints are present as in production. Strict mode is forced through the
//! environment. Run with --release.
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use p3_field::AbstractField;
use specie_fold::config::{D, NHO};
use specie_fold::testkit::{finish_composition_with_waivers, make_real_bridge_pair_proof24, verify_pinned_component, wrap_real_pair24};
use specie_prover::poseidon2_w24::Word12;
use p3_koala_bear::KoalaBear;

fn w(x: u32) -> Word12 { core::array::from_fn(|i| KoalaBear::from_canonical_u32(x + i as u32)) }

/// Wires two pinned component copies with the closure and returns whether the gate passes.
fn gate_passes(wire: impl FnOnce(&mut CircuitBuilder<KoalaBear, D, NHO>, &[plonky2::iop::target::Target], &[plonky2::iop::target::Target]), waivers: &[specie_fold::testkit::PiWaiver]) -> bool {
    std::env::set_var("SPECIE_PI_WELD_STRICT", "1");
    let (data, _proof) = wrap_real_pair24(&make_real_bridge_pair_proof24(&w(1), &w(2)));
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let p = verify_pinned_component(&mut b, "p", &data);
        let q = verify_pinned_component(&mut b, "q", &data);
        wire(&mut b, &p.public_inputs, &q.public_inputs);
        finish_composition_with_waivers("pi_weld_gate_unit", &b, waivers);
    }));
    std::panic::set_hook(prev);
    r.is_ok()
}

#[test]
fn untouched_component_inputs_fail_the_gate() {
    assert!(!gate_passes(|_b, _p, _q| {}, &[]), "a component whose PIs touch nothing must FAIL the gate");
}

#[test]
fn self_connections_are_not_bindings() {
    assert!(!gate_passes(|b, p, q| { for t in p.iter().chain(q.iter()) { b.connect(*t, *t); } }, &[]),
        "connect(x, x) on every PI (the mutation runners' neutralized form) must still FAIL the gate");
}

#[test]
fn a_closed_group_within_one_component_is_not_a_binding() {
    assert!(!gate_passes(|b, p, q| {
        for i in 0..p.len() { b.connect(p[i], p[(i + 1) % p.len()]); }
        for i in 0..q.len() { b.connect(q[i], q[(i + 1) % q.len()]); }
    }, &[]), "PIs bound only to other PIs of the SAME component must FAIL the gate");
}

#[test]
fn constant_welds_pass_in_both_orientations() {
    assert!(gate_passes(|b, p, q| {
        for t in p.iter() { let c = b.constant(KoalaBear::from_canonical_u32(3)); b.connect(*t, c); }
        for t in q.iter() { let c = b.constant(KoalaBear::from_canonical_u32(4)); b.connect(c, *t); }
    }, &[]), "a PI welded to a constant must PASS whichever endpoint the connect names first");
    assert!(gate_passes(|b, p, q| {
        for t in p.iter() { let c1 = b.constant(KoalaBear::from_canonical_u32(5)); b.connect(c1, *t); let c2 = b.constant(KoalaBear::from_canonical_u32(5)); b.connect(*t, c2); }
        for t in q.iter() { b.register_public_input(*t); }
    }, &[]), "a PI that is its class's root must still be found anchored");
}

#[test]
fn exposure_constants_cross_component_welds_and_waivers_pass() {
    assert!(gate_passes(|b, p, q| {
        for i in 0..p.len() { b.connect(p[i], q[i]); }
        for i in 0..q.len() {
            if i % 2 == 0 { b.register_public_input(q[i]); } else { let c = b.constant(KoalaBear::from_canonical_u32(7)); b.connect(q[i], c); }
        }
    }, &[]), "cross-component welds + exposure + constants must PASS the gate");
    assert!(gate_passes(|b, p, q| {
        for i in 1..p.len() { let c = b.constant(KoalaBear::from_canonical_u32(9)); b.connect(p[i], c); }
        for t in q.iter() { b.register_public_input(*t); }
    }, &[("pi_weld_gate_unit", "p", 0..1, "unit-test waiver")]), "a waived free PI must PASS the gate");
    assert!(!gate_passes(|b, p, q| {
        for i in 1..p.len() { let c = b.constant(KoalaBear::from_canonical_u32(9)); b.connect(p[i], c); }
        for t in q.iter() { b.register_public_input(*t); }
    }, &[("pi_weld_gate_unit", "p", 1..2, "wrong index")]), "a waiver for another PI must not cover the free one");
}
