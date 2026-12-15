//! Adversary tests for the native reference of the bridge release and register gates.
//! Each case feeds one invalid input to apply_releases_12 or apply_registrations_12 and checks that
//! it is rejected with the expected error (ReserveUnderflow, ReplayedNullifier, NotRegistered,
//! EnvelopeViolation, Duplicate, FeeInsufficient) and that the registry and nullifier roots and the
//! reserve balance are left unchanged. A release from a thinly funded pool is accepted and must
//! debit the reserve. Pure native code with no proving, so the tests are fast; run with --release.

use specie_prover::bridge_register::{apply_registrations_12, Registration12, RegisterError, REGISTRATION_FEE};
use specie_prover::bridge_release::{apply_releases_12, Release12, ReleaseError};
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::registry_w24::{word_of, Registry};
use specie_prover::nullifier_w24::Nullifier;

const H_APPLY: u64 = specie_prover::state_machine::AGG_LAG + 1;

fn nf_of(s: u32) -> Word12 {
    core::array::from_fn(|i| specie_prover::poseidon2::F::new(s.wrapping_mul(0x9E37).wrapping_add(i as u32).wrapping_add(1)))
}

/// Builds a valid registration (supported envelope, exact fee) that cases perturb one field of.
fn valid_reg(chain_id: Word12, anchor_genesis: Word12) -> Registration12 {
    Registration12 {
        chain_id,
        anchor_genesis,
        envelope_version: 1,
        fee_burned: REGISTRATION_FEE,
    }
}


#[test]
fn release_from_a_thin_pool_succeeds_and_uncovered_rejects_atomically() {
    let c = Consts24::frozen();
    let cid = word_of(0x51);
    const RETIRED_MIN_INITIAL_LOCK: u64 = 210_000;

    let mut reg = Registry::seeded();
    reg.register(&cid, &word_of(0xA0)).unwrap();
    reg.credit(&cid, RETIRED_MIN_INITIAL_LOCK - 1).unwrap();
    let mut null = Nullifier::seeded();
    let reg_root0 = reg.root(&c);
    apply_releases_12(&c, &mut reg, &mut null, &[Release12 { chain_id: cid, amount: 1, nf: nf_of(2) }], H_APPLY)
        .expect("a pool below the retired bond must release");
    assert_ne!(reg.root(&c), reg_root0, "the release must DEBIT — an accepted release that no-ops is worse");
    assert_eq!(reg.balance(&cid), RETIRED_MIN_INITIAL_LOCK - 2, "exactly the gross was debited");

    let mut reg2 = Registry::seeded();
    reg2.register(&cid, &word_of(0xA0)).unwrap();
    reg2.credit(&cid, 1_000).unwrap();
    let mut null2 = Nullifier::seeded();
    let (r0, n0, b0) = (reg2.root(&c), null2.root(&c), reg2.balance(&cid));
    let e = apply_releases_12(&c, &mut reg2, &mut null2, &[Release12 { chain_id: cid, amount: 1_001, nf: nf_of(3) }], H_APPLY);
    assert_eq!(e, Err(ReleaseError::ReserveUnderflow), "one unit over the reserve MUST reject");
    assert_eq!(reg2.root(&c), r0, "uncovered release: registryRoot unchanged");
    assert_eq!(null2.root(&c), n0, "uncovered release: nullifierRoot unchanged (no nf inserted)");
    assert_eq!(reg2.balance(&cid), b0, "uncovered release: reserve not debited");
}

#[test]
fn release_replayed_nullifier_rejects_state_unchanged() {
    let c = Consts24::frozen();
    let cid = word_of(0x52);
    let mut reg = Registry::seeded();
    reg.register(&cid, &word_of(0xA0)).unwrap();
    reg.credit(&cid, 310_000).unwrap();
    let mut null = Nullifier::seeded();
    let nf = nf_of(0x1234);

    apply_releases_12(&c, &mut reg, &mut null, &[Release12 { chain_id: cid, amount: 25_000, nf }], H_APPLY)
        .expect("first release with a fresh nf must succeed");
    let reg_root1 = reg.root(&c);
    let null_root1 = null.root(&c);
    let bal1 = reg.balance(&cid);

    let e = apply_releases_12(&c, &mut reg, &mut null, &[Release12 { chain_id: cid, amount: 25_000, nf }], H_APPLY);
    assert_eq!(e, Err(ReleaseError::ReplayedNullifier), "a reused nf MUST reject as ReplayedNullifier");
    assert_eq!(reg.root(&c), reg_root1, "ReplayedNullifier: registryRoot unchanged (no second debit)");
    assert_eq!(null.root(&c), null_root1, "ReplayedNullifier: nullifierRoot unchanged");
    assert_eq!(reg.balance(&cid), bal1, "ReplayedNullifier: reserve not debited twice");
}

#[test]
fn release_unregistered_rejects_state_unchanged() {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let mut null = Nullifier::seeded();
    let reg_root0 = reg.root(&c);
    let null_root0 = null.root(&c);
    let e = apply_releases_12(&c, &mut reg, &mut null, &[Release12 { chain_id: word_of(0x53), amount: 1, nf: nf_of(3) }], H_APPLY);
    assert_eq!(e, Err(ReleaseError::NotRegistered), "a release on an unregistered chain MUST reject as NotRegistered");
    assert_eq!(reg.root(&c), reg_root0, "NotRegistered: registryRoot unchanged");
    assert_eq!(null.root(&c), null_root0, "NotRegistered: nullifierRoot unchanged");
}

#[test]
fn release_reserve_underflow_rejects_state_unchanged() {
    let c = Consts24::frozen();
    let cid = word_of(0x54);
    let mut reg = Registry::seeded();
    reg.register(&cid, &word_of(0xA0)).unwrap();
    reg.credit(&cid, 210_000).unwrap();
    let mut null = Nullifier::seeded();
    let reg_root0 = reg.root(&c);
    let null_root0 = null.root(&c);
    let bal0 = reg.balance(&cid);
    let e = apply_releases_12(&c, &mut reg, &mut null, &[Release12 { chain_id: cid, amount: bal0 + 1, nf: nf_of(4) }], H_APPLY);
    assert_eq!(e, Err(ReleaseError::ReserveUnderflow), "over-reserve release MUST reject as ReserveUnderflow");
    assert_eq!(reg.root(&c), reg_root0, "ReserveUnderflow: registryRoot unchanged");
    assert_eq!(null.root(&c), null_root0, "ReserveUnderflow: nullifierRoot unchanged");
    assert_eq!(reg.balance(&cid), bal0, "ReserveUnderflow: reserve not debited");
}


#[test]
fn register_envelope_violation_rejects_root_unchanged() {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let root0 = reg.root(&c);

    {
        let mut reg_ok = Registry::seeded();
        apply_registrations_12(&c, &mut reg_ok, &[valid_reg(word_of(0x61), word_of(0xB0))])
            .expect("a curated, supported-envelope registration must succeed (positive baseline)");
        assert_ne!(reg_ok.root(&c), root0, "a successful registration MUST move the root");
    }

    let mut bad = valid_reg(word_of(0x61), word_of(0xB0));
    bad.envelope_version = 2;
    let e = apply_registrations_12(&c, &mut reg, &[bad]);
    assert_eq!(e, Err(RegisterError::EnvelopeViolation), "an unsupported envelope MUST reject as EnvelopeViolation");
    assert_eq!(reg.root(&c), root0, "EnvelopeViolation: registryRoot unchanged");
    assert!(!reg.contains(&word_of(0x61)), "EnvelopeViolation: chain not registered");
}

#[test]
fn register_duplicate_rejects_root_unchanged() {
    let c = Consts24::frozen();
    let cid = word_of(0x62);
    let mut reg = Registry::seeded();
    apply_registrations_12(&c, &mut reg, &[valid_reg(cid, word_of(0xB0))]).expect("first registration succeeds");
    let root1 = reg.root(&c);

    let e = apply_registrations_12(&c, &mut reg, &[valid_reg(cid, word_of(0xC0))]);
    assert_eq!(e, Err(RegisterError::Duplicate), "a re-registration MUST reject as Duplicate");
    assert_eq!(reg.root(&c), root1, "Duplicate: registryRoot unchanged");
}

#[test]
fn register_fee_insufficient_rejects_root_unchanged() {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let root0 = reg.root(&c);

    let mut bad = valid_reg(word_of(0x63), word_of(0xB0));
    bad.fee_burned = REGISTRATION_FEE - 1;
    let e = apply_registrations_12(&c, &mut reg, &[bad]);
    assert_eq!(e, Err(RegisterError::FeeInsufficient), "a sub-fee registration MUST reject as FeeInsufficient");
    assert_eq!(reg.root(&c), root0, "FeeInsufficient: registryRoot unchanged");
    assert!(!reg.contains(&word_of(0x63)), "FeeInsufficient: chain not registered");
}
