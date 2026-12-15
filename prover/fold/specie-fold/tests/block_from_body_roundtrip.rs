//! Acceptance tests for reconstructing blocks from producer bodies through the stateful FoldProver.
//! Minimal valid producer-body chains go through build_block_from_body and prove_step, and the
//! aggregate is verified through the specie_verify_aggregate C-ABI path. Blocks come from real
//! signed bodies parsed off the wire rather than synthetic in-test chains.
//! Also covered: a two-output coinbase folding identically through fold_stateless and the stateful
//! adapter, fold_stateless matching the adapter byte-for-byte (base and fold steps), a durable
//! fold-cache store-then-load round trip, and a matured coinbase entering spendable state.
//! Dev FRI; run with --release.

#[path = "common/prepared_prover.rs"]
mod prepared_prover;

use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::*;
use specie_prover::hash::commitment_of_12;
use specie_prover::ring_w24::CoinbaseRing;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::sig::{SigScheme, WotsScheme};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};
use specie_prover::tx_wire::{self, WireTx};

const CLASS: usize = 128;

struct Spend {
    coin_commitment: Word12,
    tx: WireTx,
}

/// Builds one signed 1-in/1-out spend of a genesis coin.
fn make_spend(c: &Consts24, r: &mut Sm, a_in: u64, a_out: u64, fee_max: u64) -> Spend {
    let (coin_commitment, tx) = signed_spend(c, r, a_in, a_out, |_owner, inp, out| {
        WireTx::v1(fee_max, 1_000_000, vec![inp], vec![out])
    });
    Spend { coin_commitment, tx }
}

/// Builds a body with a one-output coinbase and n signed spends; returns it and the spent coins.
fn build_block(c: &Consts24, r: &mut Sm, emission: u64, a_in: u64, a_out: u64, fee_max: u64, n_spends: usize) -> (Vec<u8>, Vec<Word12>) {
    let cb_owner = r.word();
    let coinbase = vec![(emission, cb_owner)];
    let spends: Vec<Spend> = (0..n_spends).map(|_| make_spend(c, r, a_in, a_out, fee_max)).collect();
    let coins: Vec<Word12> = spends.iter().map(|s| s.coin_commitment).collect();
    let txs: Vec<WireTx> = spends.into_iter().map(|s| s.tx).collect();
    let body = tx_wire::serialize_producer_body(&coinbase, &txs);
    (body, coins)
}

/// Builds a producer body with a two-output coinbase and no spends.
fn build_block_2cb(c: &Consts24, r: &mut Sm, a0: u64, a1: u64) -> (Vec<u8>, Vec<Word12>) {
    let (o0, o1) = (r.word(), r.word());
    let body = tx_wire::serialize_producer_body(&[(a0, o0), (a1, o1)], &[]);
    (body, vec![])
}

/// A two-output coinbase block folds identically through fold_stateless and the stateful adapter.
#[test]
fn two_output_coinbase_fold_stateless_matches_adapter_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0x2CB0_57A7);
    let (a0, a1) = (EMISSION_INITIAL - 10, 10u64);

    let mut prover = prepared_prover::dev(specie_prover::ring_w24::RING_DEPTH);
    let (body, _coins) = build_block_2cb(&c, &mut r, a0, a1);
    let genesis_root: Word12 = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; specie_prover::header::HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body = prover.place_body(&body, CLASS).expect("reference placement");
    let bundle = prover.derive_bundle_from_body(&body, 1, CLASS).expect("derive 2-cb bundle from body");

    let (wrap, ring) = prover.build_block_from_body(&dummy, &body, CLASS).expect("2-cb block (adapter)");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap.public_inputs[42..54]), 0);
    let op_digest: Word12 = core::array::from_fn(|i| wrap.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]);
    assert_eq!(op_digest, specie_prover::poseidon2_w24::ZERO12, "coinbase-only block has no bridge operation");
    let expected_bridge_root = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &op_digest);
    assert_eq!(hdr1.bridge_root, word_bytes12_kb(&expected_bridge_root), "header carries the native bridge root");
    let pw1 = hdr1.pow_words().unwrap();
    let p_adapter = prover.prove_step(None, &wrap, &ring, &pw1, 0, Some((&genesis_root[..], &genesis_id))).expect("adapter base (2-cb)");
    assert!(prover.verify(p_adapter.clone()), "adapter two-output base proof verifies");

    prover.reset_to_genesis_with(&[]);
    let p_stateless = prover
        .fold_stateless(None, &hdr1.serialize(), &body, &bundle, CLASS)
        .expect("fold_stateless must fold a 2-output coinbase (not reject / diverge)");
    assert!(prover.verify(p_stateless.clone()), "stateless 2-cb aggregate must verify under the fold VK");
    assert_eq!(
        p_stateless.public_inputs, p_adapter.public_inputs,
        "stateless 2-cb fold PIs != adapter (the node-fed path diverged on the 2nd coinbase)"
    );
    eprintln!("PROBE: 2-output coinbase folds IDENTICALLY through fold_stateless and the adapter");
}

#[test]
fn block_from_body_stateful_roundtrip_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    use specie_prover::header::target_from_nbits;
    use specie_prover::mmr::{add_work, work_from_target};

    let c = Consts24::frozen();
    let mut r = Sm(0xB10C_F00D);

    let a_in = 1_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_out = a_in - rfee;
    let fee_max = 100u64;
    let emission = EMISSION_INITIAL;

    let mut prover = prepared_prover::dev(specie_prover::ring_w24::RING_DEPTH);

    let (body1, coins1) = build_block(&c, &mut r, emission, a_in, a_out, fee_max, CLASS);
    let (body2, coins2) = build_block(&c, &mut r, emission, a_in, a_out, fee_max, 3);

    let mut all_coins = coins1.clone();
    all_coins.extend_from_slice(&coins2);
    let genesis_root: Word12 = prover.seed_genesis(&all_coins);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let mut dummy_hdr = [0u8; specie_prover::header::HEADER_LEN];
    dummy_hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (wrap1, ring1) = prover
        .build_block_from_body(&dummy_hdr, &body1, CLASS)
        .expect("block 1 reconstructs from its producer body");
    let r1 = prover.tree_root();
    let q1 = prover.ring_root();
    assert_eq!(prover.height(), 1, "producer tip advanced to height 1");

    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), 0);
    let pw1 = hdr1.pow_words().unwrap();
    let p1 = prover.prove_step(None, &wrap1, &ring1, &pw1, 0, Some((&genesis_root[..], &genesis_id))).expect("prove_step base");

    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let (wrap2, ring2) = prover
        .build_block_from_body(&dummy_hdr, &body2, CLASS)
        .expect("block 2 reconstructs from its producer body");
    let r2 = prover.tree_root();
    let q2 = prover.ring_root();
    assert_eq!(prover.height(), 2, "producer tip advanced to height 2");

    let hdr2 = mine_canonicity_header_ring(hdr1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&wrap2.public_inputs[42..54]), 1);
    let pw2 = hdr2.pow_words().unwrap();
    let p2 = prover.prove_step(Some(&p1), &wrap2, &ring2, &pw2, 0, None).expect("prove_step fold");

    assert!(prover.verify(p2.clone()), "aggregate must verify under the fold VK");

    let agg = encode_aggregate(&p2);
    let target = target_from_nbits(HP_NBITS).unwrap();
    let per_block_work = work_from_target(&target);
    let mut cum = [0u8; 32];
    for _ in 0..2 {
        cum = add_work(&cum, &per_block_work);
    }
    let vk_bytes = prover.vk_bytes();
    let tip_bytes = hdr2.serialize();
    let groot = word_bytes12_kb(&genesis_root);
    let rc = unsafe {
        specie_verify_aggregate(
            vk_bytes.as_ptr(),
            vk_bytes.len(),
            tip_bytes.as_ptr(),
            2,
            cum.as_ptr(),
            groot.as_ptr(),
            genesis_id.as_ptr(),
            agg.as_ptr(),
            agg.len(),
        )
    };
    assert_eq!(rc, 0, "specie_verify_aggregate must accept the producer-body aggregate (rc {rc})");
}

/// A prover loading the stored fold cache skips the re-bake and still proves a verifying aggregate.
#[test]
#[ignore]
fn durable_cache_bake_store_then_load_and_prove_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    use std::path::PathBuf;
    let c = Consts24::frozen();
    let mut r = Sm(0x0BAD_CACE);

    let dir: PathBuf = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("specie_fold_cache_roundtrip_test");
    std::fs::create_dir_all(&dir).unwrap();
    for e in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
        if e.path().extension().is_some_and(|x| x == "foldbake") {
            let _ = std::fs::remove_file(e.path());
        }
    }
    std::env::set_var("SPECIE_FOLD_CACHE_DIR", &dir);

    let mut p_bake = FoldProver::new_with_ring_depth(1, 3);
    let vk_bake = p_bake.vk_digest();
    let foldbake = || {
        std::fs::read_dir(&dir).unwrap().flatten().map(|e| e.path()).find(|p| p.extension().is_some_and(|x| x == "foldbake"))
    };
    let path = foldbake().expect("the first bake must STORE a .foldbake artifact");
    let mtime_after_store = std::fs::metadata(&path).unwrap().modified().unwrap();

    let mut p_load = FoldProver::new_with_ring_depth(1, 3);
    let mtime_after_load = std::fs::metadata(&path).unwrap().modified().unwrap();
    assert_eq!(mtime_after_store, mtime_after_load, "second new() re-baked+re-stored (cache MISS) — the load path failed");
    assert_eq!(vk_bake, p_load.vk_digest(), "loaded VK digest must equal the baked one (cyc round-tripped)");

    let genesis_root = p_load.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let cb_owner: Word12 = r.word();
    let body = tx_wire::serialize_producer_body(&[(specie_prover::state_machine::EMISSION_INITIAL, cb_owner)], &[]);
    let mut dummy = [0u8; specie_prover::header::HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    let body = p_load.place_body(&body, CLASS).expect("reference placement");
    let (wrap, ring) = p_load.build_block_from_body(&dummy, &body, CLASS).expect("coinbase-only block reconstructs");
    let (r1, q1) = (p_load.tree_root(), p_load.ring_root());
    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap.public_inputs[42..54]), 0);
    let pw1 = hdr1.pow_words().unwrap();
    let p1 = p_load
        .prove_step(None, &wrap, &ring, &pw1, 0, Some((&genesis_root[..], &genesis_id)))
        .expect("base fold with the LOADED key must prove");
    assert!(p1.public_inputs.len() >= 145, "aggregate PI shape from the loaded key");
    assert!(p_load.verify(p1), "an aggregate folded with the LOADED cyc+tgts must verify under the fold VK");
    let _ = &c;
}


/// Stateless node-fed folds give aggregates with public inputs identical to the adapter's.
#[test]
fn fold_stateless_matches_the_adapter_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0x5747_1E55);
    let a_in = 1_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_out = a_in - rfee;
    let fee_max = 100u64;
    let emission = EMISSION_INITIAL;

    let mut prover = prepared_prover::dev(specie_prover::ring_w24::RING_DEPTH);
    let (body1, coins1) = build_block(&c, &mut r, emission, a_in, a_out, fee_max, CLASS);
    let (body2, coins2) = build_block(&c, &mut r, emission, a_in, a_out, fee_max, 3);
    let mut all = coins1.clone();
    all.extend_from_slice(&coins2);
    let genesis_root: Word12 = prover.seed_genesis(&all);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; specie_prover::header::HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let bundle1 = prover.derive_bundle_from_body(&body1, 1, CLASS).expect("derive bundle1 from body");

    let (wrap1, ring1) = prover.build_block_from_body(&dummy, &body1, CLASS).expect("block 1");
    let r1 = prover.tree_root();
    let q1 = prover.ring_root();
    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), 0);
    let pw1 = hdr1.pow_words().unwrap();
    let p1 = prover.prove_step(None, &wrap1, &ring1, &pw1, 0, Some((&genesis_root[..], &genesis_id))).expect("base");

    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let bundle2 = prover.derive_bundle_from_body(&body2, 2, CLASS).expect("derive bundle2 from body");

    let (wrap2, ring2) = prover.build_block_from_body(&dummy, &body2, CLASS).expect("block 2");
    let r2 = prover.tree_root();
    let q2 = prover.ring_root();
    let hdr2 = mine_canonicity_header_ring(hdr1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&wrap2.public_inputs[42..54]), 1);
    let pw2 = hdr2.pow_words().unwrap();
    let p2_adapter = prover.prove_step(Some(&p1), &wrap2, &ring2, &pw2, 0, None).expect("adapter fold");
    assert!(prover.verify(p1.clone()), "adapter base proof verifies");
    assert!(prover.verify(p2_adapter.clone()), "adapter fold proof verifies");

    let p2_fold = prover
        .fold_stateless(Some(&p1), &hdr2.serialize(), &body2, &bundle2, CLASS)
        .expect("fold_stateless must produce an aggregate");
    assert!(prover.verify(p2_fold.clone()), "stateless aggregate must verify under the fold VK");
    assert_eq!(
        p2_fold.public_inputs, p2_adapter.public_inputs,
        "stateless fold PIs != adapter fold PIs (the node-fed path diverged)"
    );

    prover.reset_to_genesis_with(&all);
    let p1_fold = prover
        .fold_stateless(None, &hdr1.serialize(), &body1, &bundle1, CLASS)
        .expect("fold_stateless BASE step (prev=None) must produce agg(1), not reject");
    assert!(prover.verify(p1_fold.clone()), "base-step aggregate agg(1) must verify under the fold VK");
    assert_eq!(
        p1_fold.public_inputs, p1.public_inputs,
        "base-step stateless fold PIs != adapter base fold PIs (agg(1) diverged)"
    );
}

/// A pre-seeded ring coinbase matures into spendable state and its ring leaf is checked.
#[test]
fn matured_coinbase_producer_integration_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0x5EED_A11);
    let emission = specie_prover::state_machine::EMISSION_INITIAL;

    let mut prover = prepared_prover::dev(specie_prover::ring_w24::RING_DEPTH);

    let (body1, coins1) = build_block(&c, &mut r, emission, 1_000, 1_000 - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1)), 100, CLASS);
    let _genesis_root: Word12 = prover.seed_genesis(&coins1);

    let matured_amount = 50u64;
    let matured_owner = r.word();
    let matured_salt = r.word();
    let matured_cm = commitment_of_12(&c, matured_amount, &matured_owner, &matured_salt);
    assert_eq!(CoinbaseRing::new(c.clone()).slot_of(1), 1, "block 1 pops ring slot 1");
    prover.seed_ring_slot(1, &[(matured_amount, matured_owner, matured_salt)]);

    let mut dummy_hdr = [0u8; specie_prover::header::HEADER_LEN];
    dummy_hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (_wrap1, ring1) = prover
        .build_block_from_body(&dummy_hdr, &body1, CLASS)
        .expect("block 1 reconstructs + matures the pre-seeded coinbase");
    assert_eq!(prover.height(), 1, "producer tip advanced to height 1");

    assert!(prover.tree_contains(&matured_cm), "the matured coinbase is LIVE in S (R1 contains its commitment)");

    let expected_leaf = CoinbaseRing::leaf_of(&c, &[matured_cm]);
    assert_eq!(&ring1.public_inputs[0..12], &expected_leaf[..],
               "ring wrap leaf_old matches the popped slot leaf");

    eprintln!("pre-seeded coinbase insertion and popped ring leaf agree");
}
