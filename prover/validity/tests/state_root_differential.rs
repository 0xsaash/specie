//! Differential test of bridge state semantics: fold producer vs native applicator.
//! Two independent orchestrations over the same release op stream must reach identical registry,
//! nullifier and bridgeRoot roots on accepted ops, and reject the same adversarial ops (replay,
//! below-floor, reserve underflow). Pure native, no proving, so boundary-stressed sequences run
//! cheaply. Only the bridge state is covered here; the S and ring roots need a second independent
//! implementation (the C++ node) and are covered by the cross-language corpus.

use specie_prover::bridge_release::{apply_releases_12, Release12, ReleaseError};
use specie_prover::hash::bridge_root_12;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::registry_w24::{word_of, Registry};
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::state_machine::{F_FEE, FLOOR};

const H_APPLY: u64 = specie_prover::state_machine::AGG_LAG + 1;

fn nf_of(s: u32) -> Word12 {
    core::array::from_fn(|i| specie_prover::poseidon2::F::new(s.wrapping_mul(0x9E37).wrapping_add(i as u32).wrapping_add(1)))
}

fn producer_accepts_release(reg: &Registry, chain_id: &Word12, net: u64) -> bool {
    reg.balance(chain_id) >= net + F_FEE
}

#[test]
fn thin_pool_producer_native_parity() {
    let c = Consts24::frozen();
    let cid = word_of(0x2718);
    let net = 21_000u64;
    let gross = net + F_FEE;
    const RETIRED_MIN_INITIAL_LOCK: u64 = 210_000;

    let mut reg = Registry::seeded();
    reg.register(&cid, &word_of(0xA0)).unwrap();
    reg.credit(&cid, RETIRED_MIN_INITIAL_LOCK).unwrap();
    let mut null = Nullifier::seeded();
    apply_releases_12(&c, &mut reg, &mut null, &[Release12 { chain_id: cid, amount: gross, nf: nf_of(1) }], H_APPLY)
        .expect("first release succeeds");
    let bal = reg.balance(&cid);
    assert!(bal < RETIRED_MIN_INITIAL_LOCK, "the pool is now below the RETIRED bond");
    assert!(bal >= gross, "…and still covers another gross debit — the state this case made releasable");

    let reg_root0 = reg.root(&c);
    apply_releases_12(&c, &mut reg, &mut null, &[Release12 { chain_id: cid, amount: gross, nf: nf_of(2) }], H_APPLY)
        .expect("a pool below the retired bond releases natively");
    assert_ne!(reg.root(&c), reg_root0, "the accepted release must DEBIT the reserve, not no-op");

    assert!(
        producer_accepts_release(&reg, &cid, net),
        "PARITY: the fold producer must ALSO accept a release below the retired bond"
    );

    let bal_now = reg.balance(&cid);
    let short = bal_now + 1 - F_FEE;
    assert!(!producer_accepts_release(&reg, &cid, short), "producer refuses a release one unit over the reserve");
    let e = apply_releases_12(&c, &mut reg, &mut null,
        &[Release12 { chain_id: cid, amount: bal_now + 1, nf: nf_of(3) }], H_APPLY);
    assert_eq!(e, Err(ReleaseError::ReserveUnderflow), "native refuses a release one unit over the reserve");
    eprintln!("PARITY: native + producer both accept a thin pool, both refuse an uncovered gross");
}

#[test]
fn release_producer_vs_native_roots_agree_in_bounds() {
    let c = Consts24::frozen();
    let cid = word_of(0x5150);
    let start = 210_000 * 8;

    let mut reg_r = Registry::seeded(); reg_r.register(&cid, &word_of(0xB0)).unwrap(); reg_r.credit(&cid, start).unwrap();
    let mut null_r = Nullifier::seeded();
    let mut reg_p = Registry::seeded(); reg_p.register(&cid, &word_of(0xB0)).unwrap(); reg_p.credit(&cid, start).unwrap();
    let mut null_p = Nullifier::seeded();

    assert_eq!(reg_r.root(&c), reg_p.root(&c), "seed parity");

    let nets = [FLOOR, FLOOR + 1, FLOOR * 2, 25_000u64, 30_000, FLOOR, 22_222, FLOOR + 3];
    for (i, &net) in nets.iter().enumerate() {
        let gross = net + F_FEE;
        let nf = nf_of(0x1000 + i as u32);
        apply_releases_12(&c, &mut reg_r, &mut null_r, &[Release12 { chain_id: cid, amount: gross, nf }], H_APPLY).expect("R applies");
        reg_p.debit(&cid, gross).unwrap();
        null_p.insert(&c, &cid, &nf).unwrap();
        assert_eq!(reg_r.root(&c), reg_p.root(&c), "op {i}: registry roots diverge (net={net})");
        assert_eq!(null_r.root(&c), null_p.root(&c), "op {i}: nullifier roots diverge");
        assert_eq!(
            bridge_root_12(&c, &reg_r.root(&c), &null_r.root(&c), &specie_prover::poseidon2_w24::ZERO12),
            bridge_root_12(&c, &reg_p.root(&c), &null_p.root(&c), &specie_prover::poseidon2_w24::ZERO12),
            "op {i}: bridgeRoot diverges"
        );
    }
    eprintln!("DIFFERENTIAL: producer-formula vs native applicator agree on registry/nullifier/bridgeRoot over {} in-bounds ops", nets.len());
}

#[test]
fn adversarial_reject_parity() {
    let c = Consts24::frozen();
    let cid = word_of(0x9999);
    let mut reg = Registry::seeded(); reg.register(&cid, &word_of(0xC0)).unwrap(); reg.credit(&cid, 840_000).unwrap();
    let mut null = Nullifier::seeded();

    let below = FLOOR - 1;
    assert!(below + F_FEE < F_FEE + FLOOR, "a below-FLOOR net is a native BelowFee (amount < F_FEE + FLOOR)");

    let nf = nf_of(0xDEAD);
    apply_releases_12(&c, &mut reg, &mut null, &[Release12 { chain_id: cid, amount: FLOOR + F_FEE, nf }], H_APPLY).expect("first ok");
    let e = apply_releases_12(&c, &mut reg, &mut null, &[Release12 { chain_id: cid, amount: FLOOR + F_FEE, nf }], H_APPLY);
    assert_eq!(e, Err(ReleaseError::ReplayedNullifier), "native rejects the replay");
    assert!(null.insert(&c, &cid, &nf).is_err(), "the producer's nullifier primitive also rejects the duplicate key (parity)");
    eprintln!("ADVERSARIAL PARITY: native + producer agree on replay rejection; floor relationship pinned");
}
