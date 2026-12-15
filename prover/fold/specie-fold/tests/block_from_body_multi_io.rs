//! Acceptance test that the class VK is shape-agnostic across multi-input and multi-output txs.
//! A real producer body mixing 1-in/1-out, 2-in/1-out, 1-in/2-out and 2-in/2-out txs is driven
//! through the stateful FoldProver, and the aggregate is verified through the
//! specie_verify_aggregate C-ABI path. The block is padded to the same class-128 VK that the
//! uniform 1-in/1-out chain uses, so one baked circuit verifies any op layout within the load
//! budget. Multi-output txs exercise the output-floor path. Dev FRI; run with --release.

use specie_fold::*;
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::sig::{SigScheme, WotsScheme};
use specie_prover::state_machine::{emission, realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, FLOOR};
use specie_prover::tx_wire::{self, dig, WireInput, WireOutput, WireTx};
use specie_prover::wots_w24::{keygen, sign, Keypair, CHAINS, KP};

use specie_fold::testkit::Sm;

const CLASS: usize = 128;

/// Builds one signed N-in/M-out tx over fresh one-time keys; returns spent coin commitments and tx.
fn make_tx(c: &Consts24, r: &mut Sm, ins: &[u64], outs: &[u64], fee_max: u64) -> (Vec<Word12>, WireTx) {
    let mut keys: Vec<Keypair> = Vec::new();
    let mut coins: Vec<Word12> = Vec::new();
    let mut wire_ins: Vec<WireInput> = Vec::new();
    let mut fxs: Vec<specie_fold::testkit::XmssFixture> = Vec::new();
    for &a_in in ins {
        let sk: [Word12; CHAINS] = core::array::from_fn(|_| r.word());
        let kp: [F; KP] = core::array::from_fn(|_| F::new(r.u32()));
        let key = keygen(c, sk, kp);
        let kp_tree: specie_prover::xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32()));
        let fx = specie_fold::testkit::xmss_fixture_owner(c, &key, r.u32(), || r.word(), kp_tree);
        let owner = fx.owner;
        let in_salt = r.word();
        coins.push(commitment_of_12(c, a_in, &owner, &in_salt));
        wire_ins.push(WireInput { amount: a_in, owner, salt: in_salt, idx: 0, sig: vec![] });
        keys.push(key);
        fxs.push(fx);
    }
    let wire_outs: Vec<WireOutput> = outs
        .iter()
        .map(|&a_out| WireOutput { amount: a_out, owner: r.word(), salt: r.word(), idx: 0 })
        .collect();
    let mut tx = WireTx::v1(fee_max, 1_000_000, wire_ins, wire_outs);
    let d = dig(c, &tx, specie_prover::signing_domain::trace_signing_domain()).expect("dig(tx)");
    let digits = specie_prover::digest_w24::message_digits(c, &d);
    for (i, key) in keys.iter().enumerate() {
        tx.inputs[i].sig = specie_fold::testkit::xmss_fixture_sig(c, &fxs[i], key, &digits);
    }
    (coins, tx)
}

/// Builds a producer body mixing tx shapes; returns the body and the genesis coins it spends.
fn build_mixed_block(c: &Consts24, r: &mut Sm, height: u64) -> (Vec<u8>, Vec<Word12>) {
    let fee_max = 1_000u64;
    let mut coins: Vec<Word12> = Vec::new();
    let mut txs: Vec<WireTx> = Vec::new();

    let mut security_total = 0;
    let mut push = |c: &Consts24, r: &mut Sm, ins: &[u64], n_out: usize, coins: &mut Vec<Word12>, txs: &mut Vec<WireTx>| {
        let gross: u64 = ins.iter().sum();
        let realized = realized_fee(BASE_FEE_GENESIS, vsize(1, ins.len(), n_out));
        let security = sec_fee(height, gross);
        assert!(realized + security <= fee_max, "fixture must clear the total signed ceiling");
        let surplus = gross.checked_sub(realized + security).expect("fixture funds both fees");
        let mut outs = vec![surplus / n_out as u64; n_out];
        *outs.last_mut().unwrap() += surplus % n_out as u64;
        assert!(n_out == 1 || outs.iter().all(|&a| a >= FLOOR));
        let (cn, tx) = make_tx(c, r, ins, &outs, fee_max);
        security_total += security;
        coins.extend_from_slice(&cn);
        txs.push(tx);
    };

    push(c, r, &[1_000], 1, &mut coins, &mut txs);
    push(c, r, &[1_500, 1_500], 1, &mut coins, &mut txs);
    push(c, r, &[50_000], 2, &mut coins, &mut txs);
    push(c, r, &[25_000, 25_000], 2, &mut coins, &mut txs);

    let cb_owner = r.word();
    let coinbase = vec![(emission(height) + security_total, cb_owner)];
    let body = tx_wire::serialize_producer_body(&coinbase, &txs);
    (body, coins)
}

#[test]
fn block_from_body_multi_io_roundtrip_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    use specie_prover::header::target_from_nbits;
    use specie_prover::mmr::{add_work, work_from_target};

    assert!(sec_fee(1, 50_000) > 0);
    assert_eq!(sec_fee(1, 1_500), 0);
    assert_eq!(sec_fee(1, 3_000), 1, "the fee is rounded per transaction, not per input");
    assert_eq!(realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1)), 1);
    assert_eq!(realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1)), 3);
    assert_eq!(realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 2)), 2);
    assert_eq!(realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 2)), 3);

    let c = Consts24::frozen();
    let mut r = Sm(0x5EED_1010);
    let mut prover = FoldProver::new(1);
    let (body1, coins1) = build_mixed_block(&c, &mut r, 1);

    let genesis_root: Word12 = prover.seed_genesis(&coins1);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let mut dummy_hdr = [0u8; specie_prover::header::HEADER_LEN];
    dummy_hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (wrap1, ring1) = prover
        .build_block_from_body(&dummy_hdr, &body1, CLASS)
        .expect("mixed N-in/M-out block reconstructs from its producer body");
    let r1 = prover.tree_root();
    let q1 = prover.ring_root();
    assert_eq!(prover.height(), 1, "producer tip advanced to height 1");

    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), 0);
    let pw1 = hdr1.pow_words().unwrap();
    let p1 = prover.prove_step(None, &wrap1, &ring1, &pw1, 0, Some((&genesis_root[..], &genesis_id))).expect("prove_step base");

    assert!(prover.verify(p1.clone()), "aggregate must verify under the fold VK");

    let agg = encode_aggregate(&p1);
    let target = target_from_nbits(HP_NBITS).unwrap();
    let cum = add_work(&[0u8; 32], &work_from_target(&target));
    let vk_bytes = prover.vk_bytes();
    let tip_bytes = hdr1.serialize();
    let groot = word_bytes12_kb(&genesis_root);
    let rc = unsafe {
        specie_verify_aggregate(
            vk_bytes.as_ptr(), vk_bytes.len(),
            tip_bytes.as_ptr(), 1,
            cum.as_ptr(), groot.as_ptr(), genesis_id.as_ptr(),
            agg.as_ptr(), agg.len(),
        )
    };
    assert_eq!(rc, 0, "specie_verify_aggregate must accept the multi-in/out producer aggregate (rc {rc})");
}
