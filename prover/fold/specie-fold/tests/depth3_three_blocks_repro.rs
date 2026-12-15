//! Reproduction test for a fold-daemon fault at regtest ring depth 3: blocks 1 and 2 prove, then
//! block 3 panics with `witness set twice 1 != 0`.
//! The fault depends on the running tree and ring state after two folds, not on coinbase maturation
//! (depth 3 matures at block 9). The test drives three coinbase-only blocks through a direct
//! FoldProver, with no node mining, so the failure can be debugged in-crate. Uses dev FRI; run with
//! `--release`.

use specie_fold::*;
use specie_prover::header::{Header, HEADER_LEN};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_wire;
use p3_field::AbstractField;

const RING_DEPTH: usize = 3;

fn cb_body(seed: u32) -> Vec<u8> {
    let emission = 50_000_000u64;
    let cb_owner: Word12 = core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1)));
    tx_wire::serialize_producer_body(&[(emission, cb_owner)], &[])
}

#[test]
fn depth3_three_coinbase_only_blocks_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let _c = Consts24::frozen();
    let mut prover = FoldProver::new_with_ring_depth(1, RING_DEPTH);
    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());

    let (w1, r1w) = prover.build_block_from_body(&dummy, &cb_body(0xA1), 128).expect("block 1 builds");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let h1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&w1.public_inputs[42..54]), 0);
    let p1 = prover
        .prove_step(None, &w1, &r1w, &h1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id)))
        .expect("block 1 (BASE) proves");
    println!("block 1 rc 0");

    let (w2, r2w) = prover.build_block_from_body(&dummy, &cb_body(0xB2), 128).expect("block 2 builds");
    let (r2, q2) = (prover.tree_root(), prover.ring_root());
    let h2 = mine_canonicity_header_ring(h1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&w2.public_inputs[42..54]), 1);
    let p2 = prover
        .prove_step(Some(&p1), &w2, &r2w, &h2.pow_words().unwrap(), 0, None)
        .expect("block 2 (FOLD) proves");
    println!("block 2 rc 0");

    let (w3, r3w) = prover.build_block_from_body(&dummy, &cb_body(0xC3), 128).expect("block 3 builds");
    let (r3, q3) = (prover.tree_root(), prover.ring_root());
    let h3 = mine_canonicity_header_ring(h2.id(), word_bytes12_kb(&r3), word_bytes12_kb(&q3), word_bytes12_kb(&w3.public_inputs[42..54]), 2);
    let p3 = prover
        .prove_step(Some(&p2), &w3, &r3w, &h3.pow_words().unwrap(), 0, None)
        .expect("block 3 (FOLD) proves — REPRODUCES the node's stateful `1 != 0` if it panics/fails");
    println!("block 3 rc 0");

    assert!(prover.verify(p3), "the 3-block depth-3 aggregate verifies");
    let _ = Header::deserialize(&h3.serialize());
    println!("depth-3 three-block chain OK");
}
