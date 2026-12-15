//! End-to-end test of the permissionless bridge with a real `DummyBridgeChain` and real aggregate
//! proofs.
//! Proofs go through the actual release gate, `apply_bridge_in`: verify, then reserve and nullifier
//! checks, then mint into the state tree.
//! The loop is REGISTER (self-certifying `chain_id`), LOCK (fund the reserve), BURN on the chain, and
//! RELEASE with a real burn-inclusion STARK. Negatives show the containment that makes the
//! permissionless
//! model safe: a release cannot claim more than it proved, cannot exceed the chain's reserve, and
//! cannot be replayed.
//! Run with `--release`: the prover uses production FRI, and debug `check_constraints` panics on the
//! soundness negatives by design.

use specie_prover::bridge_verify::{apply_bridge_in, ReleaseGateError, VerifyError};
use specie_prover::config::make_config_production;
use specie_prover::dummy_bridge_chain::DummyBridgeChain;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::registry_w24::Registry;
use specie_prover::state_machine::F_FEE;

const H_APPLY: u64 = specie_prover::state_machine::AGG_LAG + 1;

/// Deterministic destination word derived from `seed`.
fn dest(seed: u32) -> Word12 {
    core::array::from_fn(|i| F::new(0xD00 + seed * 17 + i as u32))
}

/// Register, lock, burn and release succeed; inflated, unbacked and replayed releases are rejected.
#[test]
fn dummy_bridge_chain_full_lifecycle_and_containment() {
    let c = Consts24::frozen();
    let config = make_config_production();

    let mut chain = DummyBridgeChain::new(&c, 0x5EED);
    let cid = chain.chain_id();
    let mut registry = Registry::seeded();
    let mut nullifier = Nullifier::seeded();
    chain.register_into(&mut registry);

    registry.credit(&cid, 300_000).expect("lock funds the reserve");
    let reserve0 = registry.balance(&cid);
    assert_eq!(reserve0, 300_000);

    let mut tree = BlockStateTree::new(c.clone(), 30);
    let r_before = tree.root();
    let d0 = dest(0);
    let burn = chain.burn(25_000, d0);
    let ws = vec![chain.release_witness(&config, &burn)];
    assert_eq!(
        apply_bridge_in(&c, &config, &mut tree, &mut registry, &mut nullifier, &ws, chain.params_closure(), H_APPLY),
        Ok(()),
        "register→lock→burn→release must succeed with a real Π_agg"
    );
    let net = burn.amount - F_FEE;
    let coin = specie_prover::hash::bridge_released_coin_12(&c, net, &d0, &burn.nf);
    assert_ne!(tree.root(), r_before, "S root changed — the released coin was minted");
    assert_eq!(tree.index_of(&coin), 0, "the released coin is live in S");
    assert_eq!(registry.balance(&cid), reserve0 - burn.amount, "reserve debited by the gross amount");
    eprintln!("DUMMYCHAIN: register→lock→burn→release LIVE — real Π_agg, coin minted, reserve debited");

    let d1 = dest(1);
    let burn1 = chain.burn(25_000, d1);
    let mut ws_inflated = vec![chain.release_witness(&config, &burn1)];
    ws_inflated[0].amount = 26_000;
    let bal = registry.balance(&cid);
    assert_eq!(
        apply_bridge_in(&c, &config, &mut tree, &mut registry, &mut nullifier, &ws_inflated, chain.params_closure(), H_APPLY),
        Err(ReleaseGateError::Verify(VerifyError::PiUnbound)),
        "a release cannot claim more than its proof attests (PI-binding)"
    );
    assert_eq!(registry.balance(&cid), bal, "reserve UNCHANGED — inflated release blocked before apply");
    eprintln!("DUMMYCHAIN NEG: inflated-amount release REJECTED (PI-binding), nothing applied");

    let d2 = dest(2);
    let burn2 = chain.burn(300_000, d2);
    let ws_unbacked = vec![chain.release_witness(&config, &burn2)];
    let bal = registry.balance(&cid);
    let res = apply_bridge_in(&c, &config, &mut tree, &mut registry, &mut nullifier, &ws_unbacked, chain.params_closure(), H_APPLY);
    assert!(
        matches!(res, Err(ReleaseGateError::Apply(_))),
        "an unbacked release (amount > reserve) must be rejected (containment), got {res:?}"
    );
    assert_eq!(registry.balance(&cid), bal, "reserve UNCHANGED — unbacked release blocked");
    eprintln!("DUMMYCHAIN NEG: unbacked release (amount > reserve) REJECTED (containment)");

    let bal = registry.balance(&cid);
    let res = apply_bridge_in(&c, &config, &mut tree, &mut registry, &mut nullifier, &ws, chain.params_closure(), H_APPLY);
    assert!(
        matches!(res, Err(ReleaseGateError::Apply(_))),
        "a replayed nullifier must be rejected (no double-release), got {res:?}"
    );
    assert_eq!(registry.balance(&cid), bal, "reserve UNCHANGED — replay blocked");
    eprintln!("DUMMYCHAIN NEG: replayed nullifier REJECTED (anti-double-release)");
}

/// Two distinct burns of equal amount and dest both release, because nullifiers are per burn.
#[test]
fn two_equal_value_burns_to_one_dest_both_release() {
    let c = Consts24::frozen();
    let config = make_config_production();
    let mut chain = DummyBridgeChain::new(&c, 0xB0B);
    let cid = chain.chain_id();
    let mut registry = Registry::seeded();
    let mut nullifier = Nullifier::seeded();
    chain.register_into(&mut registry);
    registry.credit(&cid, 300_000).expect("lock funds the reserve");
    let mut tree = BlockStateTree::new(c.clone(), 30);

    let d = dest(7);
    let (amount, reserve0) = (25_000u64, registry.balance(&cid));

    let b0 = chain.burn(amount, d);
    let ws0 = vec![chain.release_witness(&config, &b0)];
    assert_eq!(
        apply_bridge_in(&c, &config, &mut tree, &mut registry, &mut nullifier, &ws0, chain.params_closure(), H_APPLY),
        Ok(()),
        "first burn to d must release"
    );

    let b1 = chain.burn(amount, d);
    assert_ne!(b0.nf, b1.nf, "two distinct burns of equal (amount,dest) must have DISTINCT nf");
    let ws1 = vec![chain.release_witness(&config, &b1)];
    assert_eq!(
        apply_bridge_in(&c, &config, &mut tree, &mut registry, &mut nullifier, &ws1, chain.params_closure(), H_APPLY),
        Ok(()),
        "second equal-value burn to the SAME dest must ALSO release — not be stranded as a replay"
    );
    assert_eq!(registry.balance(&cid), reserve0 - 2 * amount, "both releases debited the reserve");
    eprintln!("DUMMYCHAIN two equal (amount,dest) burns both released (distinct burn_id ⇒ distinct nf) ✓");
}
