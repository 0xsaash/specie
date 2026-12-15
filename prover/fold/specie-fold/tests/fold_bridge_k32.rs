//! End-to-end chain fold of mixed bridge blocks under the stateful `FoldProver`.
//! Block 1 is a base step with three sequential ops on one chain (register, lock, lock)
//! and matches `fold_stateless` public inputs. Bridge-free blocks 2 through AGG_LAG,
//! and block 8 after both registry and nullifier have moved, fold with the static dummy
//! bridge proof, through the conditional bridge socket.
//! Block 7 (height AGG_LAG + 1) is a lock plus two `Π_meta` batches (two burns and one);
//! coinbase pays `release_fee`, registry balance matches, and stateful equals stateless.
//! Bridge transactions occupy the contiguous suffix (rule:bridgeposition).

use specie_fold::pipeline::{make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_fold::testkit::{fold_noop_coinbase_block, signed_spend, Sm};
use specie_fold::*;
use specie_prover::bridge_verify::{expected_nf, BatchBurnWitness};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{
    realized_fee, release_fee, sec_fee, vsize, AGG_LAG, BASE_FEE_GENESIS, EMISSION_INITIAL,
};
use specie_prover::tx_wire::{
    self, LockFields, RegParams, WireBatchWitness, WireReleaseGross, WireTx,
};

const CLASS: usize = 128;

#[test]
fn fold_k32_m4_and_conditional_bridge_socket_e2e() {
    let fri_mode = if std::env::var("SPECIE_FOLD_PROD").as_deref() == Ok("1") { 0 } else { 1 };
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0x3D32_0004);

    let mut prover = FoldProver::new_with_ring_depth(fri_mode, 3);

    let probe_cid: Word12 = core::array::from_fn(|i| F::new(0x100 + i as u32));
    let probe_bid: Word12 = core::array::from_fn(|i| F::new(0x200 + i as u32));
    let (probe_bundle, _) = make_batch_burn_bundle(
        probe_cid,
        ZERO12,
        ZERO12,
        &[BatchBurnWitness { gross_amount: 1, dest_owner: ZERO12, burn_id: probe_bid }],
    );
    let (probe_vd, _) = wrap_real_batch_burn_cached(&probe_bundle);
    let vk_commit = wrap_vk_commit_field(&probe_vd);

    let params = RegParams {
        burn_contract: r.word(),
        anchor_genesis: r.word(),
        recovery_rule: r.word(),
        release_vk_commit: vk_commit,
        envelope_version: 1,
        staleness_window: 100,
    };
    let chain_id = params.chain_id(&c);
    let param_words: [Word12; 5] = params.param_words().try_into().expect("5 param words");

    // spec: rule:bridgeposition
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee_reg = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let reg_in = reg_fee + rfee_reg + 500_000;
    let sec_reg = sec_fee(1, reg_in);
    let reg_out = reg_in - reg_fee - rfee_reg - sec_reg;
    let (coin_reg, tx_reg) = signed_spend(&c, &mut r, reg_in, reg_out, |_o, inp, out| {
        WireTx::bridge_register(1_000, 1_000_000, vec![inp], vec![out], params.clone())
    });

    let rfee_lock = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let l1_amt = 150_000u64;
    let l1_in = 300_000u64;
    let sec_l1 = sec_fee(1, l1_in);
    let l1_out = l1_in - rfee_lock - l1_amt - sec_l1;
    let (l1_dest, l1_nonce) = (r.word(), r.word());
    let (coin_l1, tx_l1) = signed_spend(&c, &mut r, l1_in, l1_out, |_o, inp, out| {
        WireTx::bridge_lock(
            100_000,
            1_000_000,
            vec![inp],
            vec![out],
            LockFields { chain_id, a_lock: l1_amt, mint_selector: 7, dest: l1_dest, nonce: l1_nonce },
        )
    });

    let l2_amt = 120_000u64;
    let l2_in = 300_000u64;
    let sec_l2 = sec_fee(1, l2_in);
    let l2_out = l2_in - rfee_lock - l2_amt - sec_l2;
    let (l2_dest, l2_nonce) = (r.word(), r.word());
    let (coin_l2, tx_l2) = signed_spend(&c, &mut r, l2_in, l2_out, |_o, inp, out| {
        WireTx::bridge_lock(
            100_000,
            1_000_000,
            vec![inp],
            vec![out],
            LockFields { chain_id, a_lock: l2_amt, mint_selector: 7, dest: l2_dest, nonce: l2_nonce },
        )
    });

    let l3_amt = 50_000u64;
    let l3_in = 200_000u64;
    let sec_l3 = sec_fee(AGG_LAG + 1, l3_in);
    let l3_out = l3_in - rfee_lock - l3_amt - sec_l3;
    let (l3_dest, l3_nonce) = (r.word(), r.word());
    let (coin_l3, tx_l3) = signed_spend(&c, &mut r, l3_in, l3_out, |_o, inp, out| {
        WireTx::bridge_lock(
            100_000,
            1_000_000,
            vec![inp],
            vec![out],
            LockFields { chain_id, a_lock: l3_amt, mint_selector: 7, dest: l3_dest, nonce: l3_nonce },
        )
    });

    let genesis_root = prover.seed_genesis(&[coin_reg, coin_l1, coin_l2, coin_l3]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8]
        .copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body1_raw = tx_wire::serialize_producer_body(
        &[(EMISSION_INITIAL + sec_reg + sec_l1 + sec_l2, r.word())],
        &[tx_reg, tx_l1, tx_l2],
    );
    let body1 = prover.place_body(&body1_raw, CLASS).expect("place body1");
    let bundle1 = prover.derive_bundle_from_body(&body1, 1, CLASS).expect("derive bundle1");
    assert_eq!(bundle1.bridge.len(), 3, "Block 1 carries 3 sequential bridge witnesses");

    let (wrap1, ring1) = prover.build_block_from_body(&hdr, &body1, CLASS).expect("build block 1");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let bd1: Word12 = core::array::from_fn(|i| {
        wrap1.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]
    });
    assert_ne!(bd1, ZERO12, "Block 1 bridgeOpDigest must be non-zero");
    let br1 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &bd1);
    let hdr1 = mine_canonicity_header_ring_bridge(
        genesis_id,
        word_bytes12_kb(&r1),
        word_bytes12_kb(&q1),
        word_bytes12_kb(&wrap1.public_inputs[42..54]),
        word_bytes12_kb(&br1),
        0,
    );
    let p1 = prover
        .prove_step(None, &wrap1, &ring1, &hdr1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id)))
        .expect("prove_step block 1");
    assert!(prover.verify(p1.clone()), "Block 1 aggregate verifies");

    let p1_stateless = prover
        .fold_stateless(None, &hdr1.serialize(), &body1, &bundle1, CLASS)
        .expect("fold_stateless block 1");
    assert!(prover.verify(p1_stateless.clone()));
    assert_eq!(p1_stateless.public_inputs, p1.public_inputs, "Block 1 stateful == stateless PIs");
    assert_eq!(prover.registry().balance(&chain_id), l1_amt + l2_amt);
    eprintln!("PASS Block 1: K=3 [REGISTER, LOCK, LOCK] base fold + stateless parity");

    let mut prev_p = p1;
    let mut prev_id = hdr1.id();
    for h in 2..=AGG_LAG {
        let cbh = r.word();
        let (p_h, hdr_h) = fold_noop_coinbase_block(
            &mut prover,
            &hdr,
            CLASS,
            &prev_p,
            prev_id,
            EMISSION_INITIAL,
            &cbh,
            (h - 1) as u32,
        );
        assert!(prover.verify(p_h.clone()), "Block {h} aggregate verifies");
        prev_p = p_h;
        prev_id = hdr_h.id();
    }
    eprintln!("PASS Blocks 2..={AGG_LAG}: conditional bridge socket with moved reg");

    let h7 = AGG_LAG + 1;
    let mk_batch = |grosses: &[u64], r: &mut Sm| -> (Vec<WireReleaseGross>, WireBatchWitness) {
        let mut items = Vec::new();
        let mut rels = Vec::new();
        for &g in grosses {
            let dest = r.word();
            let bid = r.word();
            let nf = expected_nf(&c, &chain_id, &bid);
            items.push(BatchBurnWitness { gross_amount: g, dest_owner: dest, burn_id: bid });
            rels.push(WireReleaseGross { chain_id, gross: g, dest, nf, idx: 0 });
        }
        let (bundle, _) = make_batch_burn_bundle(chain_id, params.anchor_genesis, params.burn_contract, &items);
        let (bd, bp) = wrap_real_batch_burn_cached(&bundle);
        let wb = ReleaseWitness { burn_vo: bd.verifier_only.clone(), burn_proof: bp, param_words }
            .to_batch_wire(grosses.len() as u32)
            .expect("batch wire");
        (rels, wb)
    };
    let (rels_b0, wb0) = mk_batch(&[25_000, 26_000], &mut r);
    let (rels_b1, wb1) = mk_batch(&[30_000], &mut r);
    let mut all_rels = rels_b0;
    all_rels.extend(rels_b1);
    let rel_fees: u64 = all_rels.iter().map(|rel| release_fee(h7, rel.gross)).sum();
    let cb7_amt = EMISSION_INITIAL + sec_l3 + rel_fees;
    let body7_raw = tx_wire::serialize_producer_body_batch_v2(
        &[(cb7_amt, r.word())],
        &[],
        &[tx_l3],
        &all_rels,
        &[wb0, wb1],
    );
    let body7 = prover.place_body(&body7_raw, CLASS).expect("place body7");
    let bundle7 = prover.derive_bundle_from_body(&body7, h7, CLASS).expect("derive bundle7");
    assert_eq!(bundle7.bridge.len(), 4, "Block 7 carries 4 sequential bridge witnesses");

    let (wrap7, ring7) = prover.build_block_from_body(&hdr, &body7, CLASS).expect("build block 7");
    let (r7, q7) = (prover.tree_root(), prover.ring_root());
    let bd7: Word12 = core::array::from_fn(|i| {
        wrap7.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]
    });
    let br7 = specie_prover::hash::bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &bd7);
    let hdr7 = mine_canonicity_header_ring_bridge(
        prev_id,
        word_bytes12_kb(&r7),
        word_bytes12_kb(&q7),
        word_bytes12_kb(&wrap7.public_inputs[42..54]),
        word_bytes12_kb(&br7),
        (h7 - 1) as u32,
    );
    let p7 = prover
        .prove_step(Some(&prev_p), &wrap7, &ring7, &hdr7.pow_words().unwrap(), 0, None)
        .expect("prove_step block 7");
    assert!(prover.verify(p7.clone()), "Block 7 aggregate verifies");

    let p7_stateless = prover
        .fold_stateless(Some(&prev_p), &hdr7.serialize(), &body7, &bundle7, CLASS)
        .expect("fold_stateless block 7");
    assert!(prover.verify(p7_stateless.clone()));
    assert_eq!(p7_stateless.public_inputs, p7.public_inputs, "Block 7 stateful == stateless PIs");
    assert_eq!(
        prover.registry().balance(&chain_id),
        l1_amt + l2_amt + l3_amt - (25_000 + 26_000 + 30_000)
    );
    eprintln!("PASS Block 7: K=4, M=2 [LOCK, Batch0(2), Batch1(1)] fold + stateless parity");

    let cb8 = r.word();
    let (p8, _hdr8) = fold_noop_coinbase_block(
        &mut prover,
        &hdr,
        CLASS,
        &p7,
        hdr7.id(),
        EMISSION_INITIAL,
        &cb8,
        h7 as u32,
    );
    assert!(prover.verify(p8), "Block 8 aggregate verifies after reg+null advanced");
    eprintln!("PASS Block 8: conditional bridge socket with moved reg + null");
}
