//! Regression repro: fold proving must still succeed after other prover work has run in-process.
//! The node's fold prove once failed with a "witness set twice" error only after the node had mined
//! (mining runs STARK proves before the fold prove). This test bakes the fold, runs several block
//! STARK proves as churn, then proves a fold step for block 1 and checks that it verifies.
//! A failure would indicate shared process state (rayon pool, globals) corrupting the fold prove.
//! Uses dev FRI.

use specie_fold::*;
use specie_prover::header::HEADER_LEN;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_wire;
use p3_field::AbstractField;

#[test]
fn prove_step_after_prover_churn_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let _c = Consts24::frozen();
    let emission = 50_000_000u64;
    let cb_owner: Word12 = { let mut w = [F::new(0); 12]; w[0] = F::new(1); w };
    let body = tx_wire::serialize_producer_body(&[(emission, cb_owner)], &[]);

    let mut prover = FoldProver::new(1);
    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    for s in 0..6u64 {
        let _ = make_real_block_proof24(s);
    }

    let mut dummy_hdr = [0u8; HEADER_LEN];
    dummy_hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());
    let (wrap, ring) = prover.build_block_from_body(&dummy_hdr, &body, 128).expect("block 1 builds");
    let r_new = prover.tree_root();
    let q_new = prover.ring_root();
    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new), word_bytes12_kb(&wrap.public_inputs[42..54]), 0);
    let pw1 = hdr1.pow_words().unwrap();
    let p = prover.prove_step(None, &wrap, &ring, &pw1, 0, Some((&genesis_root[..], &genesis_id)));

    assert!(p.is_ok(), "prove_step after prover-work CHURN must still succeed — a failure REPRODUCES the node's post-mining corruption");
    assert!(prover.verify(p.unwrap()), "the aggregate verifies");
    println!("repro: prove_step after 6 block_tx24-prove churn SUCCEEDED (rc 0) — same-process churn did NOT reproduce");
}
