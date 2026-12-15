//! Natural coinbase maturation through a small-ring three-block chain.
//! One- and two-output coinbases enter block 1's ring slot and mature at block 3.
//! The two-output case compares independently verified adapter and stateless proofs.
//! Pre-seeded producer insertion is covered in `block_from_body_roundtrip`.

#[path = "common/prepared_prover.rs"]
mod prepared_prover;

use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::*;
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::ring_w24::CoinbaseRing;
use specie_prover::sig::{SigScheme, WotsScheme};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::tx_wire::{self, WireTx};

const CLASS: usize = 128;
const RW: usize = 12;

fn make_spend(c: &Consts24, r: &mut Sm, a_in: u64, a_out: u64, fee_max: u64) -> (Word12, WireTx) {
    signed_spend(c, r, a_in, a_out, |_owner, inp, out| {
        WireTx::v1(fee_max, 1_000_000, vec![inp], vec![out])
    })
}

fn build_block(c: &Consts24, r: &mut Sm, emission: u64, n: usize) -> (Vec<u8>, Vec<Word12>) {
    let (body, coins, _cb) = build_block_cb(c, r, emission, n);
    (body, coins)
}

fn build_block_cb(c: &Consts24, r: &mut Sm, emission: u64, n: usize) -> (Vec<u8>, Vec<Word12>, Word12) {
    let a_in = 1_000u64;
    let a_out = a_in - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let cb_owner = r.word();
    let coinbase = vec![(emission, cb_owner)];
    let (coins, txs): (Vec<Word12>, Vec<WireTx>) =
        (0..n).map(|_| make_spend(c, r, a_in, a_out, 100)).unzip();
    (tx_wire::serialize_producer_body(&coinbase, &txs), coins, cb_owner)
}

fn build_block_cb2(c: &Consts24, r: &mut Sm, a0: u64, a1: u64, n: usize) -> (Vec<u8>, Vec<Word12>, Word12, Word12) {
    let a_in = 1_000u64;
    let a_out = a_in - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (o0, o1) = (r.word(), r.word());
    let coinbase = vec![(a0, o0), (a1, o1)];
    let (coins, txs): (Vec<Word12>, Vec<WireTx>) =
        (0..n).map(|_| make_spend(c, r, a_in, a_out, 100)).unzip();
    (tx_wire::serialize_producer_body(&coinbase, &txs), coins, o0, o1)
}

#[test]
fn matured_coinbase_prove_step_small_ring_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    use specie_prover::hash::coinbase_salt_12;
    use specie_prover::header::target_from_nbits;
    use specie_prover::mmr::{add_work, work_from_target};

    let c = Consts24::frozen();
    let mut r = Sm(0x3EED_B10);
    let emission = specie_prover::state_machine::EMISSION_INITIAL;
    let n = 8usize;

    let mut prover = prepared_prover::dev(1);

    let (body1, coins1, cb1_owner) = build_block_cb(&c, &mut r, emission, n);
    let (body2, coins2) = build_block(&c, &mut r, emission, n);
    let (body3, coins3) = build_block(&c, &mut r, emission, n);
    let matured_cm = commitment_of_12(&c, emission, &cb1_owner, &coinbase_salt_12(&c, 1, 0));

    let mut all = coins1.clone();
    all.extend_from_slice(&coins2);
    all.extend_from_slice(&coins3);
    let genesis_root: Word12 = prover.seed_genesis(&all);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy_hdr = [0u8; specie_prover::header::HEADER_LEN];
    dummy_hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (w1, r1w) = prover.build_block_from_body(&dummy_hdr, &body1, CLASS).expect("block 1");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let h1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&w1.public_inputs[42..54]), 0);
    let p1 = prover.prove_step(None, &w1, &r1w, &h1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id))).expect("prove_step base (block 1)");
    assert!(!prover.tree_contains(&matured_cm), "block 1's coinbase is in the RING, not yet S");

    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let (w2, r2w) = prover.build_block_from_body(&dummy_hdr, &body2, CLASS).expect("block 2");
    let (r2, q2) = (prover.tree_root(), prover.ring_root());
    let h2 = mine_canonicity_header_ring(h1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&w2.public_inputs[42..54]), 1);
    let p2 = prover.prove_step(Some(&p1), &w2, &r2w, &h2.pow_words().unwrap(), 0, None).expect("prove_step fold (block 2)");

    let body3 = prover.place_body(&body3, CLASS).expect("reference placement");
    let (w3, r3w) = prover.build_block_from_body(&dummy_hdr, &body3, CLASS).expect("block 3");
    let (r3, q3) = (prover.tree_root(), prover.ring_root());
    assert!(prover.tree_contains(&matured_cm), "block 3 matured block 1's coinbase into S");
    let h3 = mine_canonicity_header_ring(h2.id(), word_bytes12_kb(&r3), word_bytes12_kb(&q3), word_bytes12_kb(&w3.public_inputs[42..54]), 2);
    let p3 = prover.prove_step(Some(&p2), &w3, &r3w, &h3.pow_words().unwrap(), 0, None)
        .expect("prove_step fold (block 3) — the NON-ZERO maturation weld ring.leaf_old==matured_leaf must hold");

    assert!(prover.verify(p3.clone()), "the 3-block aggregate (with a matured coinbase) verifies under the fold VK");

    let agg = encode_aggregate(&p3);
    let target = target_from_nbits(HP_NBITS).unwrap();
    let per = work_from_target(&target);
    let mut cum = [0u8; 32];
    for _ in 0..3 { cum = add_work(&cum, &per); }
    let vk_bytes = prover.vk_bytes();
    let tip = h3.serialize();
    let groot = word_bytes12_kb(&genesis_root);
    let rc = unsafe {
        specie_verify_aggregate(vk_bytes.as_ptr(), vk_bytes.len(), tip.as_ptr(), 3, cum.as_ptr(), groot.as_ptr(), genesis_id.as_ptr(), agg.as_ptr(), agg.len())
    };
    assert_eq!(rc, 0, "specie_verify_aggregate must accept the matured-coinbase 3-block aggregate (rc {rc})");
    println!("maturation prove_step e2e OK: block 3 matured block 1's coinbase through the FULL fold (non-zero ring.leaf_old==matured_leaf), aggregate verified");
}

#[test]
fn matured_two_output_fold_stateless_matches_adapter_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    use specie_prover::hash::coinbase_salt_12;
    let c = Consts24::frozen();
    let mut r = Sm(0x2EED_57A7);
    let (a0, a1) = (specie_prover::state_machine::EMISSION_INITIAL - 10, 10u64);
    let n = 8usize;
    let mut prover = prepared_prover::dev(1);

    let (body1, coins1, o0, o1) = build_block_cb2(&c, &mut r, a0, a1, n);
    let (body2, coins2) = build_block(&c, &mut r, specie_prover::state_machine::EMISSION_INITIAL, n);
    let (body3, coins3) = build_block(&c, &mut r, specie_prover::state_machine::EMISSION_INITIAL, n);
    let cm0 = commitment_of_12(&c, a0, &o0, &coinbase_salt_12(&c, 1, 0));
    let cm1 = commitment_of_12(&c, a1, &o1, &coinbase_salt_12(&c, 1, 1));
    let mut all = coins1.clone(); all.extend_from_slice(&coins2); all.extend_from_slice(&coins3);
    let genesis_root: Word12 = prover.seed_genesis(&all);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; specie_prover::header::HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (w1, r1w) = prover.build_block_from_body(&dummy, &body1, CLASS).expect("block 1");
    let h1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&prover.tree_root()), word_bytes12_kb(&prover.ring_root()), word_bytes12_kb(&w1.public_inputs[42..54]), 0);
    let p1 = prover.prove_step(None, &w1, &r1w, &h1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id))).expect("base");
    assert!(!prover.tree_contains(&cm0) && !prover.tree_contains(&cm1), "coinbase coins must remain in the ring before maturity");
    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let (w2, r2w) = prover.build_block_from_body(&dummy, &body2, CLASS).expect("block 2");
    let h2 = mine_canonicity_header_ring(h1.id(), word_bytes12_kb(&prover.tree_root()), word_bytes12_kb(&prover.ring_root()), word_bytes12_kb(&w2.public_inputs[42..54]), 1);
    let p2 = prover.prove_step(Some(&p1), &w2, &r2w, &h2.pow_words().unwrap(), 0, None).expect("fold b2");

    let body3 = prover.place_body(&body3, CLASS).expect("reference placement");
    let bundle3 = prover.derive_bundle_from_body(&body3, 3, CLASS).expect("derive maturation bundle3 (carries the 2 matured coins)");
    let (w3, r3w) = prover.build_block_from_body(&dummy, &body3, CLASS).expect("block 3");
    assert!(prover.tree_contains(&cm0) && prover.tree_contains(&cm1), "block 3 matured BOTH coins into S");
    let h3 = mine_canonicity_header_ring(h2.id(), word_bytes12_kb(&prover.tree_root()), word_bytes12_kb(&prover.ring_root()), word_bytes12_kb(&w3.public_inputs[42..54]), 2);
    let p3_adapter = prover.prove_step(Some(&p2), &w3, &r3w, &h3.pow_words().unwrap(), 0, None).expect("adapter maturation fold");
    assert!(prover.verify(p3_adapter.clone()), "adapter maturation aggregate verifies under the fold VK");

    let p3_stateless = prover
        .fold_stateless(Some(&p2), &h3.serialize(), &body3, &bundle3, CLASS)
        .expect("fold_stateless must fold a 2-coin maturation (bundle-fed matured coins)");
    assert!(prover.verify(p3_stateless.clone()), "stateless maturation aggregate verifies under the fold VK");
    assert_eq!(
        p3_stateless.public_inputs, p3_adapter.public_inputs,
        "stateless maturation PIs != adapter — the node-fed maturation path diverged (Flavor-A)"
    );
    eprintln!("PROBE: 2-coin maturation folds IDENTICALLY through fold_stateless and the adapter");
}
