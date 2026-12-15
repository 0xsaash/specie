//! Canonicity test over a two-block chain whose blocks declare different difficulty (`nBits`).
//! It checks that the in-circuit nBits-to-target weld and the per-nBits work proof handle a chain
//! with varying difficulty, not only the fixed regtest difficulty.
//! The verifier re-derives cum_work = work(nbits1) + work(nbits2) from the headers, as the node does,
//! and the aggregate must match. The negative case computes cum_work as if both blocks had the easy
//! difficulty and must be rejected with an aggregate public-input mismatch (rc 5).
//! Uses dev FRI by default (SPECIE_FOLD_PROD selects production FRI); run with `--release`.

use specie_fold::*;
use specie_prover::header::{target_from_nbits, HEADER_LEN};
use specie_prover::mmr::{add_work, work_from_target};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Word12;
use specie_prover::tx_wire;

const RING_DEPTH: usize = 3;
const CLASS: usize = 128;

/// Builds a coinbase-only producer body whose single output owner derives from `seed`.
fn cb_body(seed: u32) -> Vec<u8> {
    let cb_owner: Word12 =
        core::array::from_fn(|i| F::new(seed.wrapping_mul(2_654_435_761).wrapping_add(i as u32 + 1) & 0x7EFF_FFFF));
    tx_wire::serialize_producer_body(&[(50_000_000u64, cb_owner)], &[])
}

#[test]
fn canonicity_chain_varying_difficulty_dev_fri() {
    // The signing domain is network-specific and the fold prover builds for regtest; without this a
    // fixture signs under the mainnet default and its body is refused at the signature gate.
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let nbits1 = HP_NBITS;
    let nbits2 = 0x1f7f_ffffu32;
    let work1 = work_from_target(&target_from_nbits(nbits1).unwrap());
    let work2 = work_from_target(&target_from_nbits(nbits2).unwrap());
    assert_ne!(work1, work2, "the two difficulties must yield different per-block work");

    let fri_mode = if std::env::var("SPECIE_FOLD_PROD").is_ok() { 0 } else { 1 };
    let mut prover = FoldProver::new_with_ring_depth(fri_mode, RING_DEPTH);
    let genesis_root = prover.seed_genesis(&[]);
    let genesis_root_bytes = word_bytes12_kb(&genesis_root);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());

    let (w1, rw1) = prover.build_block_from_body(&dummy, &cb_body(0xA1), CLASS).expect("block 1 builds");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let h1 = mine_canonicity_header_ring_nbits(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&w1.public_inputs[42..54]), 0, nbits1);
    let p1 = prover
        .prove_step(None, &w1, &rw1, &h1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id)))
        .expect("prove_step base");

    let (w2, rw2) = prover.build_block_from_body(&dummy, &cb_body(0xA2), CLASS).expect("block 2 builds");
    let (r2, q2) = (prover.tree_root(), prover.ring_root());
    let h2 = mine_canonicity_header_ring_nbits(h1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&w2.public_inputs[42..54]), 1, nbits2);
    let p2 = prover
        .prove_step(Some(&p1), &w2, &rw2, &h2.pow_words().unwrap(), 0, None)
        .expect("prove_step fold");

    assert!(prover.verify(p2.clone()), "aggregate verifies under the fold VK");

    let cum = add_work(&add_work(&[0u8; 32], &work1), &work2);
    let vk = prover.vk_bytes();
    let agg = encode_aggregate(&p2);
    let tip = h2.serialize();
    let rc = unsafe {
        specie_verify_aggregate(
            vk.as_ptr(), vk.len(), tip.as_ptr(), 2, cum.as_ptr(),
            genesis_root_bytes.as_ptr(), genesis_id.as_ptr(), agg.as_ptr(), agg.len(),
        )
    };
    assert_eq!(rc, 0, "varying-difficulty aggregate must verify with re-derived per-nBits cum_work (rc {rc})");

    let cum_uniform_easy = add_work(&add_work(&[0u8; 32], &work1), &work1);
    let rc_bad = unsafe {
        specie_verify_aggregate(
            vk.as_ptr(), vk.len(), tip.as_ptr(), 2, cum_uniform_easy.as_ptr(),
            genesis_root_bytes.as_ptr(), genesis_id.as_ptr(), agg.as_ptr(), agg.len(),
        )
    };
    assert_eq!(rc_bad, 5, "cum_work assuming uniform easy difficulty ⇒ AggregatePiMismatch (rc 5)");

    println!("varying-difficulty canonicity OK: nbits1={nbits1:#010x} nbits2={nbits2:#010x} — per-nBits work welded + accumulated; wrong-difficulty cum_work rejected (rc 5)");
}
