//! Negative tests for the credited-opening obligation of a bridge lock.
//! The lock composition derives `mint_commitment` from an opening over the credited registry leaf's
//! chain id and welds that component twice: its committed chain id to the credited leaf's key, and
//! its output to the lock pair's mint word (the word the bridge-op digest folds). Without these welds
//! the chain a lock credits and the chain its mint opens to are unrelated (mint from nothing).
//! Each negative builds every component proof honestly for the forged input, so exactly one weld can
//! reject, and the rejection must be a copy-constraint (witness-conflict) failure. Honest controls run
//! first. Cases: mint opens over another chain; lock pair folds a mint word that is not the
//! component's output. Dev FRI config; runs in the full tier.
mod common;
use common::*;
use specie_fold::testkit::{build_lock_op_on, build_lock_op_wrong_chain_for_test, build_lock_op_wrong_mint_for_test};
use specie_prover::poseidon2_w24::ZERO12;
use specie_prover::registry_w24::{word_of, Registry};

fn funded_registry() -> (Registry, [p3_koala_bear::KoalaBear; 12]) {
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 500_000).unwrap();
    (reg, cid)
}

#[test]
fn lock_mint_over_another_chain_is_a_witness_conflict() {
    let (reg, cid) = funded_registry();
    let a_lock = 100_000u64;
    let (dest, nonce) = (word_of(0x0DE5), word_of(0x0ACE));
    let mut rh = reg.clone();
    let ((data, proof), _, _, _) = build_lock_op_on(&mut rh, &cid, 1, &dest, &nonce, a_lock, &ZERO12, 1);
    assert!(data.verify(proof).is_ok(), "control: honest lock composes");
    assert_eq!(rh.leaves[&rh.index_of(&cid).unwrap()].balance, 600_000, "control credited the reserve");
    let other_cid = word_of(0x3141);
    let got = classify_build(|| build_lock_op_wrong_chain_for_test(&reg, &cid, 1, &dest, &nonce, a_lock, &ZERO12, 1, &other_cid));
    assert_outcome("lock whose mint opens to another chain", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: a lock cannot credit one chain while its mint opens to another — rejected by the chain-id weld");
}

#[test]
fn lock_pair_mint_not_the_commitment_is_a_witness_conflict() {
    let (reg, cid) = funded_registry();
    let a_lock = 100_000u64;
    let (dest, nonce) = (word_of(0x0DE5), word_of(0x0ACE));
    let mut rh = reg.clone();
    let ((data, proof), _, _, _) = build_lock_op_on(&mut rh, &cid, 1, &dest, &nonce, a_lock, &ZERO12, 1);
    assert!(data.verify(proof).is_ok(), "control: honest lock composes");
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let other_mint = specie_prover::hash::mint_commitment_12(&c, 1, &cid, &dest, &word_of(0x0BAD));
    let got = classify_build(|| build_lock_op_wrong_mint_for_test(&reg, &cid, 1, &dest, &nonce, a_lock, &ZERO12, 1, &other_mint));
    assert_outcome("lock pair folding a mint that is not the derived commitment", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: the folded mint must be the commitment derived over the credited chain — rejected by the output weld");
}
