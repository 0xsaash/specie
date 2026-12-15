//! Soundness test for a bridge lock into an unregistered chain (witness-generation level).
//! This rejection comes from the producer's registry-membership guard, not from an in-circuit
//! constraint that a FRI prove would catch: an unregistered chain has no membership witness
//! (`Registry::index_of` returns `None`), so the lock aggregate cannot be built at all.
//! No FRI prove is reached. Run with `--release`.
//! A lock whose mint commitment names a different chain than the credited one cannot be tested
//! here: the committed chain id is derived from the credited chain id and is not on the wire.

use specie_fold::testkit::build_lock_op_on;
use specie_prover::poseidon2_w24::{Consts24, ZERO12};
use specie_prover::registry_w24::{word_of, Registry};

#[test]
fn bridge_lock_unregistered_chain_unbuildable_witness_gen() {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 210_000).unwrap();
    let (token, dest, nonce) = (7u32, word_of(0xD00D), word_of(0x0ADD));

    assert!(reg.index_of(&cid).is_some(), "a registered chain passes the lock membership guard (control)");
    let _ = (&c, ZERO12);

    let bad_cid = word_of(0x0BAD_C0DE);
    assert!(reg.index_of(&bad_cid).is_none(), "the forgery targets an unregistered chain");
    let mut reg_bad = Registry::seeded();
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = build_lock_op_on(&mut reg_bad, &bad_cid, token, &dest, &nonce, 25_000, &ZERO12, 0);
    }))
    .is_ok();
    assert!(!built, "a lock into an unregistered chain must be UNBUILDABLE (witness-gen: index_of None)");
}
