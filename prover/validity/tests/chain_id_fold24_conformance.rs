//! Checks that the registration envelope conformance is enforced in-circuit (rule:bridgeregister.2).
//! chain_id_fold24 folds the 5 RegParams words into chain_id and pins the config word's
//! envelope_version limb and its ten reserved limbs. A registration naming a verifier profile the
//! consensus does not freeze is therefore unprovable, so a proof-trusting light client is never handed
//! a registration its validators would reject.
//! The release verification-key commitment is deliberately left free here: the in-fold verifier checks
//! the supplied key against it, so a bad translator can only drain its own chain's reserve.
//! Run with --release.

mod common;
use p3_field::AbstractField;
use specie_prover::air::chain_id_fold24::{build_trace, public_inputs, ChainIdFold24Air, NW};
use specie_prover::bridge_verify::{conformant_cfg_word, ENVELOPE_VERSION_V1};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

fn w(seed: u32) -> Word12 {
    core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1)))
}

fn conformant_params() -> [Word12; NW] {
    [
        w(0x2),
        w(0x3),
        w(0x4),
        w(0x5),
        conformant_cfg_word(100),
    ]
}

fn proves(params: &[Word12; NW]) -> common::Outcome {
    let c = Consts24::frozen();
    let air = ChainIdFold24Air { c: c.clone() };
    let pis = public_inputs(&c, params);
    let trace = build_trace(&c, params, 2);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn conformant_registration_proves() {
    assert_eq!(NW, 5, "the fold is over FIVE param words; a sixth would make the pin read the wrong limbs");
    common::assert_proves("a registration at the launch profile must prove", proves(&conformant_params()));
    println!("OK: a launch-profile registration proves");
}

#[test]
fn rogue_envelope_version_is_unprovable() {
    for bad in [ENVELOPE_VERSION_V1 + 1, ENVELOPE_VERSION_V1 - 1] {
        let mut p = conformant_params();
        p[4][0] = F::from_canonical_u32(bad);
        common::assert_constraint_rejected(
            &format!("envelope_version {bad} != {ENVELOPE_VERSION_V1} MUST be unprovable in-circuit"),
            proves(&p),
        );
    }
    let mut ok = conformant_params();
    ok[4][1] = F::from_canonical_u32(9999);
    common::assert_proves("a different staleness_window (free per-chain param) must still prove", proves(&ok));
    println!("SOUNDNESS OK: a rogue envelope_version is rejected; staleness_window stays free");
}

#[test]
fn every_reserved_cfg_limb_is_pinned_to_zero() {
    for limb in 2..12 {
        let mut p = conformant_params();
        p[4][limb] = F::one();
        common::assert_constraint_rejected(
            &format!("reserved cfg limb {limb} MUST be pinned to zero in-circuit"),
            proves(&p),
        );
    }
    println!("SOUNDNESS OK: all ten reserved cfg limbs are pinned");
}

#[test]
fn the_vk_commitment_is_deliberately_free() {
    let mut p = conformant_params();
    p[3] = w(0xC0FFEE);
    common::assert_proves("release_vk_commit is a free per-chain witness; the containment is at release", proves(&p));
    println!("OK: release_vk_commit is free in-circuit (permissionless containment)");
}
