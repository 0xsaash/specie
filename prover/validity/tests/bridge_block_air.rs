//! Standalone STARK and adversarial checks of `BridgeBlock24Air` (32 ops, 4 batches).
//! Constraint degree stays at `log_quotient_degree == 1`. An empty block, a mixed
//! register-plus-two-locks-plus-two-releases block (21,249 / 21,250 rounding pair),
//! and a full 32-op interleaved block (four registers, four locks, twenty-four
//! releases across four batches) all prove; roots and batch digests match the native
//! trees. Bad envelope version, a reserved cfg limb, gross above MAX_RELEASE_AMOUNT,
//! a skipped allocation slot, duplicate chain_id or nullifier, and tampered batch
//! public inputs all fail to verify.

use std::time::Instant;

use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;
use p3_uni_stark::{get_log_quotient_degree, prove, verify};

use specie_prover::air::bridge_block24::{
    build_trace_and_pis, pi_batch_off, BridgeBlock24Air, BridgeBlockPIs, BridgeBlockWitness,
    BridgeLockWitness, BridgeOpWitness, BridgeRegisterWitness, BridgeReleaseWitness,
    BATCH_OFF_ANCHOR, BATCH_OFF_BURN_CONTRACT, BATCH_OFF_DIGEST, BATCH_OFF_VK_COMMIT, CHAIN_ID_INV,
    MAX_BATCHES, MAX_OPS, NUM_PIS, TOTAL_ROWS, WIDTH,
};
use specie_prover::air::chain_id_fold24::NW as CID_NW;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_verify::{
    expected_nf, BatchBurnPIs, BurnItem, ENVELOPE_VERSION_V1,
};
use specie_prover::config::make_config;
use specie_prover::exec_root::exec_root_w24::{exec_leaf_12_release, exec_leaf_12_txbound};
use specie_prover::hash::{amount_word_12, bridge_released_coin_12, mint_commitment_12};
use specie_prover::nullifier_w24::{leaf_hash as null_leaf_hash, nf_key, Nullifier, DEPTH};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};
use specie_prover::registry_w24::{leaf_hash as reg_leaf_hash, Registry};
use specie_prover::state_machine::{release_fee, MAX_RELEASE_AMOUNT, MIN_LOCK_AMOUNT};

fn word(tag: u32) -> Word12 {
    let mut w = ZERO12;
    for i in 0..12 {
        w[i] = F::new(tag.wrapping_mul(1009).wrapping_add(i as u32 * 37 + 1));
    }
    w
}

fn make_params(tag: u32) -> [Word12; CID_NW] {
    let mut cfg = ZERO12;
    cfg[0] = F::new(ENVELOPE_VERSION_V1);
    cfg[1] = F::new(100);
    [
        word(tag * 10 + 1),
        word(tag * 10 + 2),
        word(tag * 10 + 3),
        word(tag * 10 + 4),
        cfg,
    ]
}

fn bits_of(idx: u64) -> Vec<bool> {
    (0..DEPTH).map(|l| ((idx >> l) & 1) == 1).collect()
}

fn step_register(
    c: &Consts24,
    reg: &mut Registry,
    tx_index: u32,
    param_words: [Word12; CID_NW],
) -> (Word12, BridgeRegisterWitness) {
    let cid = chain_id_12(c, &param_words);
    let anchor_gen = param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS];
    let low_idx = reg.low_leaf(&cid);
    let low_old = reg.leaves[&low_idx].clone();
    let low_sibs = reg.path(c, low_idx);
    let low_bits = bits_of(low_idx);

    let alloc_idx = reg.h;
    let mut mid_reg = reg.clone();
    {
        let lm = mid_reg.leaves.get_mut(&low_idx).unwrap();
        lm.next_value = cid;
        lm.next_index = alloc_idx;
    }
    let app_sibs = mid_reg.path(c, alloc_idx);
    let app_bits = bits_of(alloc_idx);
    let prev_idx = alloc_idx - 1;
    let prev_leaf = reg_leaf_hash(c, &mid_reg.leaves[&prev_idx]);
    let prev_sibs = mid_reg.path(c, prev_idx);

    let got_idx = reg.register(&cid, &anchor_gen).expect("register must succeed");
    assert_eq!(got_idx, alloc_idx);

    (
        cid,
        BridgeRegisterWitness {
            tx_index,
            param_words,
            low_old,
            low_sibs,
            low_bits,
            alloc_idx: alloc_idx as u32,
            app_sibs,
            app_bits,
            prev_leaf,
            prev_sibs,
        },
    )
}

fn step_lock(
    c: &Consts24,
    reg: &mut Registry,
    tx_index: u32,
    cid: &Word12,
    a_lock: u64,
    mint_selector: u32,
    dest: Word12,
    nonce: Word12,
) -> BridgeLockWitness {
    let idx = reg.index_of(cid).expect("chain registered");
    let entry_old = reg.leaves[&idx].clone();
    let reg_sibs = reg.path(c, idx);
    let reg_bits = bits_of(idx);
    reg.credit(cid, a_lock).expect("credit must succeed");
    let entry_new = reg.leaves[&idx].clone();
    BridgeLockWitness {
        tx_index,
        a_lock,
        mint_selector,
        dest,
        nonce,
        entry_old,
        entry_new,
        reg_sibs,
        reg_bits,
    }
}

#[allow(clippy::too_many_arguments)]
fn step_release(
    c: &Consts24,
    reg: &mut Registry,
    nulls: &mut Nullifier,
    tx_index: u32,
    coin_slot: u32,
    gross_amount: u64,
    net_amount: u64,
    dest: Word12,
    nf: Word12,
    batch_slot: usize,
    param_words: [Word12; CID_NW],
) -> BridgeReleaseWitness {
    let cid = chain_id_12(c, &param_words);
    let ridx = reg.index_of(&cid).expect("chain registered");
    let reg_old = reg.leaves[&ridx].clone();
    let reg_sibs = reg.path(c, ridx);
    let reg_bits = bits_of(ridx);
    reg.debit(&cid, gross_amount).expect("debit must succeed");
    let reg_new = reg.leaves[&ridx].clone();

    let v = nf_key(c, &cid, &nf);
    let nlow_idx = nulls.low_leaf(&v);
    let nlow_old = nulls.leaves[&nlow_idx].clone();
    let null_low_sibs = nulls.path(c, nlow_idx);
    let null_low_bits = bits_of(nlow_idx);

    let null_alloc_idx = nulls.h;
    let mut mid_null = nulls.clone();
    {
        let lm = mid_null.leaves.get_mut(&nlow_idx).unwrap();
        lm.next_value = v;
        lm.next_index = null_alloc_idx;
    }
    let null_app_sibs = mid_null.path(c, null_alloc_idx);
    let null_app_bits = bits_of(null_alloc_idx);
    let prev_idx = null_alloc_idx - 1;
    let null_prev_leaf = null_leaf_hash(c, &mid_null.leaves[&prev_idx]);
    let null_prev_sibs = mid_null.path(c, prev_idx);

    let got_idx = nulls.insert(c, &cid, &nf).expect("nullifier insert must succeed");
    assert_eq!(got_idx, null_alloc_idx);

    BridgeReleaseWitness {
        tx_index,
        coin_slot,
        gross_amount,
        net_amount,
        dest,
        nf,
        batch_slot,
        param_words,
        reg_old,
        reg_new,
        reg_sibs,
        reg_bits,
        null_low_v: nlow_old.v,
        null_low_next_val: nlow_old.next_value,
        null_low_next_idx: nlow_old.next_index as u32,
        null_low_sibs,
        null_low_bits,
        null_alloc_idx: null_alloc_idx as u32,
        null_app_sibs,
        null_app_bits,
        null_prev_leaf,
        null_prev_sibs,
    }
}

fn prove_and_verify(
    c: &Consts24,
    w: &BridgeBlockWitness,
) -> Result<(BridgeBlockPIs, f64), String> {
    let air = BridgeBlock24Air { c: c.clone() };
    let (trace, pis) = build_trace_and_pis(c, w);
    assert_eq!(trace.height(), TOTAL_ROWS);
    assert_eq!(trace.width(), WIDTH);
    let pi_vec = pis.to_vec();
    let cfg = make_config();
    let t0 = Instant::now();
    let proof = prove(&cfg, &air, trace, &pi_vec);
    let prove_s = t0.elapsed().as_secs_f64();
    verify(&cfg, &air, &proof, &pi_vec)
        .map_err(|e| format!("{e:?}"))?;
    Ok((pis, prove_s))
}

#[test]
fn bridge_block_air_degree_and_empty_block() {
    let c = Consts24::frozen();
    let air = BridgeBlock24Air { c: c.clone() };
    let lqd = get_log_quotient_degree::<KoalaBear, _>(&air, 0, NUM_PIS);
    eprintln!(
        "[bridge_block_air] BridgeBlock24Air: WIDTH={WIDTH}, TOTAL_ROWS={TOTAL_ROWS}, NUM_PIS={NUM_PIS}, log_quotient_degree={lqd}"
    );
    assert_eq!(
        lqd, 1,
        "BridgeBlock24Air must keep max constraint degree <= 3 (log_quotient_degree == 1)"
    );

    let reg = Registry::seeded();
    let nulls = Nullifier::seeded();
    let w = BridgeBlockWitness { height: 0,
        reg_in: reg.root(&c),
        null_in: nulls.root(&c),
        bd_in: ZERO12,
        ops: vec![],
    };
    let (pis, prove_s) = prove_and_verify(&c, &w).expect("empty 0-op block must verify");
    eprintln!("[bridge_block_air] empty block prove+verify OK in {prove_s:.3}s");
    assert_eq!(pis.reg_out, pis.reg_in);
    assert_eq!(pis.null_out, pis.null_in);
    assert_eq!(pis.bd_out, ZERO12);
    for m in 0..MAX_BATCHES {
        assert!(!pis.batches[m].active);
        assert_eq!(pis.batches[m].count, 0);
    }
}

#[test]
fn bridge_block_air_same_block_reg_multi_lock_release() {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let mut nulls = Nullifier::seeded();
    let reg_in = reg.root(&c);
    let null_in = nulls.root(&c);

    let params_a = make_params(1);
    let (cid_a, w_reg) = step_register(&c, &mut reg, 0, params_a);
    let lock1_amt = MIN_LOCK_AMOUNT + 50_000;
    let lock2_amt = MIN_LOCK_AMOUNT + 80_000;
    let w_lk1 = step_lock(&c, &mut reg, 1, &cid_a, lock1_amt, 7, word(201), word(202));
    let w_lk2 = step_lock(&c, &mut reg, 2, &cid_a, lock2_amt, 8, word(203), word(204));

    let height = 100u64;
    let gross1 = 21_249u64;
    let net1 = gross1 - release_fee(height, gross1);
    let gross2 = 21_250u64;
    let net2 = gross2 - release_fee(height, gross2);
    assert_eq!(net1, net2, "rounding pair 21,249 / 21,250 must share net");

    let burn1 = word(301);
    let burn2 = word(302);
    let nf1 = expected_nf(&c, &cid_a, &burn1);
    let nf2 = expected_nf(&c, &cid_a, &burn2);
    let dest1 = word(401);
    let dest2 = word(402);

    let w_rel1 = step_release(&c, &mut reg, &mut nulls, 3, 10, gross1, net1, dest1, nf1, 0, params_a);
    let w_rel2 = step_release(&c, &mut reg, &mut nulls, 3, 11, gross2, net2, dest2, nf2, 0, params_a);

    let w = BridgeBlockWitness { height: 0,
        reg_in,
        null_in,
        bd_in: ZERO12,
        ops: vec![
            BridgeOpWitness::Register(w_reg),
            BridgeOpWitness::Lock(w_lk1),
            BridgeOpWitness::Lock(w_lk2),
            BridgeOpWitness::Release(w_rel1),
            BridgeOpWitness::Release(w_rel2),
        ],
    };

    let (pis, prove_s) = prove_and_verify(&c, &w).expect("same-block reg+2xlock+2xrelease must verify");
    eprintln!("[bridge_block_air] mixed block (5 ops, 1 batch) prove+verify OK in {prove_s:.3}s");

    assert_eq!(pis.reg_out, reg.root(&c));
    assert_eq!(pis.null_out, nulls.root(&c));
    assert_eq!(reg.balance(&cid_a), lock1_amt + lock2_amt - gross1 - gross2);

    let leaves = [
        exec_leaf_12_txbound(&c, 5, 0, 0, &hash_two_n12(&c, &cid_a, &cid_a)),
        exec_leaf_12_txbound(
            &c,
            3,
            1,
            0,
            &hash_two_n12(
                &c,
                &amount_word_12(lock1_amt),
                &mint_commitment_12(&c, 7, &cid_a, &word(201), &word(202)),
            ),
        ),
        exec_leaf_12_txbound(
            &c,
            3,
            2,
            0,
            &hash_two_n12(
                &c,
                &amount_word_12(lock2_amt),
                &mint_commitment_12(&c, 8, &cid_a, &word(203), &word(204)),
            ),
        ),
        exec_leaf_12_release(
            &c,
            3,
            10,
            gross1,
            &hash_two_n12(&c, &bridge_released_coin_12(&c, net1, &dest1, &nf1), &nf1),
        ),
        exec_leaf_12_release(
            &c,
            3,
            11,
            gross2,
            &hash_two_n12(&c, &bridge_released_coin_12(&c, net2, &dest2, &nf2), &nf2),
        ),
    ];
    let expected_bd = leaves
        .iter()
        .fold(ZERO12, |acc, leaf| hash_two_n12(&c, &acc, leaf));
    assert_eq!(pis.bd_out, expected_bd);

    let expected_batch = BatchBurnPIs::from_items(
        &c,
        cid_a,
        params_a[specie_prover::tx_wire::pw::ANCHOR_GENESIS],
        params_a[specie_prover::tx_wire::pw::BURN_CONTRACT],
        &[
            BurnItem { gross_amount: gross1, dest_owner: dest1, nf: nf1 },
            BurnItem { gross_amount: gross2, dest_owner: dest2, nf: nf2 },
        ],
        specie_prover::signing_domain::trace_signing_domain(),
    );
    assert!(pis.batches[0].active);
    assert_eq!(pis.batches[0].count, 2);
    assert_eq!(pis.batches[0].digest, expected_batch.batch_digest);
    let other_domain = specie_prover::signing_domain::Network::Regtest.domain_limbs(0);
    let wrong_batch = BatchBurnPIs::from_items(
        &c,
        cid_a,
        params_a[specie_prover::tx_wire::pw::ANCHOR_GENESIS],
        params_a[specie_prover::tx_wire::pw::BURN_CONTRACT],
        &[
            BurnItem { gross_amount: gross1, dest_owner: dest1, nf: nf1 },
            BurnItem { gross_amount: gross2, dest_owner: dest2, nf: nf2 },
        ],
        other_domain,
    );
    assert_ne!(
        expected_batch.batch_digest, wrong_batch.batch_digest,
        "Mainnet and Regtest batch seeds must differ"
    );
    {
        let (tr, _) = build_trace_and_pis(&c, &w);
        let mut bad_pi = pis.to_vec();
        let off = pi_batch_off(0) + BATCH_OFF_DIGEST;
        bad_pi[off..off + 12].copy_from_slice(&wrong_batch.batch_digest);
        let air = BridgeBlock24Air { c: c.clone() };
        assert!(
            std::panic::catch_unwind(|| p3_uni_stark::check_constraints(&air, &tr, &bad_pi)).is_err(),
            "a batch digest naming the wrong domain must fail to prove"
        );
    }
    assert_eq!(pis.batches[0].chain_id, cid_a);
    assert_eq!(pis.batches[0].anchor, params_a[specie_prover::tx_wire::pw::ANCHOR_GENESIS]);
    assert_eq!(pis.batches[0].burn_contract, params_a[specie_prover::tx_wire::pw::BURN_CONTRACT]);
    assert_eq!(pis.batches[0].vk_commit, params_a[specie_prover::tx_wire::pw::RELEASE_VK_COMMIT]);
    for m in 1..MAX_BATCHES {
        assert!(!pis.batches[m].active);
    }
}

#[test]
fn bridge_block_air_full_k32_m4_partitioned() {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let mut nulls = Nullifier::seeded();
    let reg_in = reg.root(&c);
    let null_in = nulls.root(&c);

    let mut ops = Vec::with_capacity(MAX_OPS);
    let mut params = Vec::new();
    let mut cids = Vec::new();

    for m in 0..MAX_BATCHES {
        let p = make_params(10 + m as u32);
        let (cid, wr) = step_register(&c, &mut reg, m as u32, p);
        ops.push(BridgeOpWitness::Register(wr));
        params.push(p);
        cids.push(cid);
    }
    for m in 0..MAX_BATCHES {
        let wl = step_lock(
            &c,
            &mut reg,
            (4 + m) as u32,
            &cids[m],
            500_000,
            m as u32,
            word(500 + m as u32),
            word(600 + m as u32),
        );
        ops.push(BridgeOpWitness::Lock(wl));
    }

    // Releases group contiguously in slot order: the wire partition is in-order
    // and each batch is contiguous, so slot m takes releases [6m, 6m+6).
    let mut batch_items: [Vec<BurnItem>; MAX_BATCHES] = core::array::from_fn(|_| Vec::new());
    for j in 0..24u32 {
        let m = (j as usize) / 6;
        let gross = 25_000 + (j as u64) * 111;
        let net = gross - release_fee(100, gross);
        let dest = word(700 + j);
        let nf = expected_nf(&c, &cids[m], &word(800 + j));
        let w_rel = step_release(
            &c,
            &mut reg,
            &mut nulls,
            8,
            100 + j,
            gross,
            net,
            dest,
            nf,
            m,
            params[m],
        );
        batch_items[m].push(BurnItem { gross_amount: gross, dest_owner: dest, nf });
        ops.push(BridgeOpWitness::Release(w_rel));
    }
    assert_eq!(ops.len(), MAX_OPS);

    let w = BridgeBlockWitness { height: 0, reg_in, null_in, bd_in: ZERO12, ops };
    let (pis, prove_s) = prove_and_verify(&c, &w).expect("full K=32 M=4 block must verify");
    eprintln!("[bridge_block_air] full K=32 M=4 block prove+verify OK in {prove_s:.3}s");

    assert_eq!(pis.reg_out, reg.root(&c));
    assert_eq!(pis.null_out, nulls.root(&c));
    for m in 0..MAX_BATCHES {
        let expected = BatchBurnPIs::from_items(
            &c,
            cids[m],
            params[m][specie_prover::tx_wire::pw::ANCHOR_GENESIS],
            params[m][specie_prover::tx_wire::pw::BURN_CONTRACT],
            &batch_items[m],
            specie_prover::signing_domain::trace_signing_domain(),
        );
        assert!(pis.batches[m].active);
        assert_eq!(pis.batches[m].count, 6);
        assert_eq!(pis.batches[m].digest, expected.batch_digest);
    }
}

#[test]
fn active_lock_requires_a_nonzero_chain_id() {
    let kat: serde_json::Value = serde_json::from_str(include_str!(
        "../../../conformance/bridge_lock_kats.json"
    )).unwrap();
    let word_from = |v: &serde_json::Value| serde_json::from_value::<[u32; 12]>(v.clone()).unwrap().map(F::new);
    let zero = word_from(&kat["reserved"]["chain_id"]);
    let cid = word_from(&kat["registered"]["chain_id"]);
    let amount = kat["amount"].as_u64().unwrap();
    assert_eq!(zero, ZERO12);
    assert_eq!(amount, MIN_LOCK_AMOUNT);
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    reg.register(&cid, &word_from(&kat["anchor_genesis"])).unwrap();
    let reg_in = reg.root(&c);
    let root_hex = specie_prover::poseidon2_w24::hexw;
    assert_eq!(root_hex(&reg_in), kat["pre_root"].as_str().unwrap());
    let lock = step_lock(&c, &mut reg, 0, &cid, amount, 1, word(11), word(12));
    assert_eq!(root_hex(&reg.root(&c)), kat["registered"]["post_root"].as_str().unwrap());
    let witness = |op| BridgeBlockWitness { height: 0,
        reg_in, null_in: Nullifier::seeded().root(&c), bd_in: ZERO12,
        ops: vec![BridgeOpWitness::Lock(op)],
    };
    let air = BridgeBlock24Air { c: c.clone() };
    let (mut trace, pis) = build_trace_and_pis(&c, &witness(lock.clone()));
    let public = pis.to_vec();
    p3_uni_stark::check_constraints(&air, &trace, &public);
    // Mutate only the inverse witness. Every other constraint still has its honest input.
    // Limb 11 is the only nonzero chain-id limb; its inverse is at CHAIN_ID_INV+11
    // (A6 appended FD columns after the inverse, so WIDTH-1 is no longer that cell).
    trace.values[CHAIN_ID_INV + 11] = F::zero();
    assert!(std::panic::catch_unwind(|| p3_uni_stark::check_constraints(&air, &trace, &public)).is_err(),
        "a missing inverse on an active lock must be constraint-rejected");

    let mut zero_lock = lock;
    zero_lock.entry_old.chain_id = zero;
    zero_lock.entry_new.chain_id = zero;
    let (trace, pis) = build_trace_and_pis(&c, &witness(zero_lock));
    let public = pis.to_vec();
    assert!(std::panic::catch_unwind(|| p3_uni_stark::check_constraints(&air, &trace, &public)).is_err());
    // Release-mode proving defers this rejection to verification.
    #[cfg(not(debug_assertions))]
    {
        let cfg = make_config();
        let proof = prove(&cfg, &air, trace, &public);
        assert!(verify(&cfg, &air, &proof, &public).is_err());
    }
}

#[test]
fn bridge_block_air_adversarial_negatives() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let air = BridgeBlock24Air { c: c.clone() };

    let verify_trace = |trace: RowMajorMatrix<F>, pis: &Vec<F>| -> bool {
        let proof = prove(&cfg, &air, trace, pis);
        verify(&cfg, &air, &proof, pis).is_ok()
    };

    let mut base_reg = Registry::seeded();
    let base_nulls = Nullifier::seeded();
    let params = make_params(42);
    let (cid, _) = step_register(&c, &mut base_reg, 0, params);
    let _ = step_lock(&c, &mut base_reg, 1, &cid, 100_000, 1, word(11), word(12));

    {
        let mut reg = base_reg.clone();
        let reg_in = reg.root(&c);
        let mut bad_p = make_params(99);
        bad_p[specie_prover::tx_wire::pw::CFG][0] = F::new(ENVELOPE_VERSION_V1 + 1);
        let (_, wr) = step_register(&c, &mut reg, 0, bad_p);
        let w = BridgeBlockWitness { height: 0, reg_in, null_in: base_nulls.root(&c), bd_in: ZERO12, ops: vec![BridgeOpWitness::Register(wr)] };
        let (tr, pis) = build_trace_and_pis(&c, &w);
        assert!(!verify_trace(tr, &pis.to_vec()), "bad envelope version must be rejected");
    }

    {
        let mut reg = base_reg.clone();
        let reg_in = reg.root(&c);
        let mut bad_p = make_params(100);
        bad_p[specie_prover::tx_wire::pw::CFG][2] = F::new(1);
        let (_, wr) = step_register(&c, &mut reg, 0, bad_p);
        let w = BridgeBlockWitness { height: 0, reg_in, null_in: base_nulls.root(&c), bd_in: ZERO12, ops: vec![BridgeOpWitness::Register(wr)] };
        let (tr, pis) = build_trace_and_pis(&c, &w);
        assert!(!verify_trace(tr, &pis.to_vec()), "nonzero cfg reserved limb must be rejected");
    }

    {
        let mut reg = Registry::seeded();
        let mut nulls = Nullifier::seeded();
        let (_, _) = step_register(&c, &mut reg, 0, params);
        reg.credit(&cid, MAX_RELEASE_AMOUNT).unwrap();
        reg.credit(&cid, 10_000).unwrap();
        let reg_in = reg.root(&c);
        let null_in = nulls.root(&c);
        let over_gross = MAX_RELEASE_AMOUNT + 1;
        let net = over_gross - 1000;
        let nf = expected_nf(&c, &cid, &word(901));
        let w_rel = step_release(&c, &mut reg, &mut nulls, 0, 1, over_gross, net, word(902), nf, 0, params);
        let w = BridgeBlockWitness { height: 0, reg_in, null_in, bd_in: ZERO12, ops: vec![BridgeOpWitness::Release(w_rel)] };
        let (tr, pis) = build_trace_and_pis(&c, &w);
        assert!(!verify_trace(tr, &pis.to_vec()), "gross > MAX_RELEASE_AMOUNT must be rejected");
    }

    {
        let reg = base_reg.clone();
        let reg_in = reg.root(&c);
        let p_new = make_params(101);
        let cid_new = chain_id_12(&c, &p_new);
        let low_idx = reg.low_leaf(&cid_new);
        let low_old = reg.leaves[&low_idx].clone();
        let low_sibs = reg.path(&c, low_idx);
        let low_bits = bits_of(low_idx);
        let bad_alloc = reg.h + 1;
        let mut mid_reg = reg.clone();
        {
            let lm = mid_reg.leaves.get_mut(&low_idx).unwrap();
            lm.next_value = cid_new;
            lm.next_index = bad_alloc;
        }
        let app_sibs = mid_reg.path(&c, bad_alloc);
        let app_bits = bits_of(bad_alloc);
        let prev_sibs = mid_reg.path(&c, bad_alloc - 1);
        let wr = BridgeRegisterWitness {
            tx_index: 0,
            param_words: p_new,
            low_old,
            low_sibs,
            low_bits,
            alloc_idx: bad_alloc as u32,
            app_sibs,
            app_bits,
            prev_leaf: ZERO12,
            prev_sibs,
        };
        let w = BridgeBlockWitness { height: 0, reg_in, null_in: base_nulls.root(&c), bd_in: ZERO12, ops: vec![BridgeOpWitness::Register(wr)] };
        let (tr, pis) = build_trace_and_pis(&c, &w);
        assert!(!verify_trace(tr, &pis.to_vec()), "a skipped allocation slot must be rejected");
    }

    {
        let reg = base_reg.clone();
        let reg_in = reg.root(&c);
        let low_old = reg.leaves[&0].clone();
        let low_sibs = reg.path(&c, 0);
        let low_bits = bits_of(0);
        let alloc_idx = reg.h;
        let mut mid_reg = reg.clone();
        {
            let lm = mid_reg.leaves.get_mut(&0).unwrap();
            lm.next_value = cid;
            lm.next_index = alloc_idx;
        }
        let app_sibs = mid_reg.path(&c, alloc_idx);
        let app_bits = bits_of(alloc_idx);
        let prev_idx = alloc_idx - 1;
        let prev_leaf = reg_leaf_hash(&c, &mid_reg.leaves[&prev_idx]);
        let prev_sibs = mid_reg.path(&c, prev_idx);
        let wr = BridgeRegisterWitness {
            tx_index: 0,
            param_words: params,
            low_old,
            low_sibs,
            low_bits,
            alloc_idx: alloc_idx as u32,
            app_sibs,
            app_bits,
            prev_leaf,
            prev_sibs,
        };
        let w = BridgeBlockWitness { height: 0, reg_in, null_in: base_nulls.root(&c), bd_in: ZERO12, ops: vec![BridgeOpWitness::Register(wr)] };
        let (tr, pis) = build_trace_and_pis(&c, &w);
        assert!(!verify_trace(tr, &pis.to_vec()), "duplicate chain_id registration must be rejected");
    }

    {
        let mut reg = base_reg.clone();
        let mut nulls = base_nulls.clone();
        let reg_in = reg.root(&c);
        let null_in = nulls.root(&c);
        let nf = expected_nf(&c, &cid, &word(950));
        let gross = 25_000u64;
        let net = gross - release_fee(100, gross);
        let r1 = step_release(&c, &mut reg, &mut nulls, 0, 1, gross, net, word(951), nf, 0, params);

        let ridx = reg.index_of(&cid).unwrap();
        let reg_old = reg.leaves[&ridx].clone();
        let reg_sibs = reg.path(&c, ridx);
        let reg_bits = bits_of(ridx);
        reg.debit(&cid, gross).unwrap();
        let reg_new = reg.leaves[&ridx].clone();

        let v = nf_key(&c, &cid, &nf);
        let nlow_old = nulls.leaves[&0].clone();
        let null_low_sibs = nulls.path(&c, 0);
        let null_low_bits = bits_of(0);
        let null_alloc_idx = nulls.h;
        let mut mid_null = nulls.clone();
        {
            let lm = mid_null.leaves.get_mut(&0).unwrap();
            lm.next_value = v;
            lm.next_index = null_alloc_idx;
        }
        let null_app_sibs = mid_null.path(&c, null_alloc_idx);
        let null_app_bits = bits_of(null_alloc_idx);
        let prev_idx = null_alloc_idx - 1;
        let null_prev_leaf = null_leaf_hash(&c, &mid_null.leaves[&prev_idx]);
        let null_prev_sibs = mid_null.path(&c, prev_idx);

        let r2 = BridgeReleaseWitness {
            tx_index: 0,
            coin_slot: 2,
            gross_amount: gross,
            net_amount: net,
            dest: word(952),
            nf,
            batch_slot: 0,
            param_words: params,
            reg_old,
            reg_new,
            reg_sibs,
            reg_bits,
            null_low_v: nlow_old.v,
            null_low_next_val: nlow_old.next_value,
            null_low_next_idx: nlow_old.next_index as u32,
            null_low_sibs,
            null_low_bits,
            null_alloc_idx: null_alloc_idx as u32,
            null_app_sibs,
            null_app_bits,
            null_prev_leaf,
            null_prev_sibs,
        };
        let w = BridgeBlockWitness { height: 0,
            reg_in,
            null_in,
            bd_in: ZERO12,
            ops: vec![BridgeOpWitness::Release(r1), BridgeOpWitness::Release(r2)],
        };
        let (tr, pis) = build_trace_and_pis(&c, &w);
        assert!(!verify_trace(tr, &pis.to_vec()), "duplicate nullifier in same block must be rejected");
    }

    {
        let mut reg = base_reg.clone();
        let mut nulls = base_nulls.clone();
        let reg_in = reg.root(&c);
        let null_in = nulls.root(&c);
        let gross = 25_000u64;
        let net = gross - release_fee(100, gross);
        let nf = expected_nf(&c, &cid, &word(960));
        let r1 = step_release(&c, &mut reg, &mut nulls, 0, 1, gross, net, word(961), nf, 0, params);
        let w = BridgeBlockWitness { height: 0, reg_in, null_in, bd_in: ZERO12, ops: vec![BridgeOpWitness::Release(r1)] };
        let (tr, pis) = build_trace_and_pis(&c, &w);
        let base_pi = pis.to_vec();
        assert!(verify_trace(tr.clone(), &base_pi), "honest baseline must verify");

        let off = pi_batch_off(0);
        for (name, idx) in [
            ("batch_vk_commit", off + BATCH_OFF_VK_COMMIT),
            ("batch_anchor", off + BATCH_OFF_ANCHOR),
            ("batch_burn_contract", off + BATCH_OFF_BURN_CONTRACT),
            ("batch_digest", off + BATCH_OFF_DIGEST),
        ] {
            let mut bad_pi = base_pi.clone();
            bad_pi[idx] += F::one();
            assert!(!verify_trace(tr.clone(), &bad_pi), "tampered {name} PI must be rejected");
        }
    }

    {
        let reg = base_reg.clone();
        let nulls = base_nulls.clone();
        let reg_in = reg.root(&c);
        let null_in = nulls.root(&c);
        let nf = expected_nf(&c, &cid, &word(970));
        let ridx = reg.index_of(&cid).unwrap();
        let reg_old = reg.leaves[&ridx].clone();
        let reg_sibs = reg.path(&c, ridx);
        let reg_bits = bits_of(ridx);
        let bad_gross = 150_000u64;
        let bad_net = bad_gross - 500;
        let mut reg_new = reg_old.clone();
        reg_new.balance = reg_old.balance.wrapping_sub(bad_gross);

        let v = nf_key(&c, &cid, &nf);
        let nlow_idx = nulls.low_leaf(&v);
        let nlow_old = nulls.leaves[&nlow_idx].clone();
        let null_low_sibs = nulls.path(&c, nlow_idx);
        let null_low_bits = bits_of(nlow_idx);
        let null_alloc_idx = nulls.h;
        let mut mid_null = nulls.clone();
        {
            let lm = mid_null.leaves.get_mut(&nlow_idx).unwrap();
            lm.next_value = v;
            lm.next_index = null_alloc_idx;
        }
        let null_app_sibs = mid_null.path(&c, null_alloc_idx);
        let null_app_bits = bits_of(null_alloc_idx);
        let prev_idx = null_alloc_idx - 1;
        let null_prev_leaf = null_leaf_hash(&c, &mid_null.leaves[&prev_idx]);
        let null_prev_sibs = mid_null.path(&c, prev_idx);

        let w_rel = BridgeReleaseWitness {
            tx_index: 0,
            coin_slot: 1,
            gross_amount: bad_gross,
            net_amount: bad_net,
            dest: word(971),
            nf,
            batch_slot: 0,
            param_words: params,
            reg_old,
            reg_new,
            reg_sibs,
            reg_bits,
            null_low_v: nlow_old.v,
            null_low_next_val: nlow_old.next_value,
            null_low_next_idx: nlow_old.next_index as u32,
            null_low_sibs,
            null_low_bits,
            null_alloc_idx: null_alloc_idx as u32,
            null_app_sibs,
            null_app_bits,
            null_prev_leaf,
            null_prev_sibs,
        };
        let w = BridgeBlockWitness { height: 0, reg_in, null_in, bd_in: ZERO12, ops: vec![BridgeOpWitness::Release(w_rel)] };
        let (tr, pis) = build_trace_and_pis(&c, &w);
        assert!(!verify_trace(tr, &pis.to_vec()), "reserve underflow must be rejected");
    }

    {
        let make_single = |gross: u64| {
            let mut reg = base_reg.clone();
            let mut nulls = base_nulls.clone();
            let reg_in = reg.root(&c);
            let null_in = nulls.root(&c);
            let net = gross - release_fee(100, gross);
            let nf = expected_nf(&c, &cid, &word(980));
            let r = step_release(&c, &mut reg, &mut nulls, 0, 5, gross, net, word(981), nf, 0, params);
            let w = BridgeBlockWitness { height: 0, reg_in, null_in, bd_in: ZERO12, ops: vec![BridgeOpWitness::Release(r)] };
            prove_and_verify(&c, &w).expect("rounding pair block must verify").0
        };
        let p1 = make_single(21_249);
        let p2 = make_single(21_250);
        assert_ne!(p1.bd_out, p2.bd_out, "21,249 vs 21,250 must yield distinct bd_out");
        assert_ne!(p1.batches[0].digest, p2.batches[0].digest, "21,249 vs 21,250 must yield distinct batch_digest");
    }

    eprintln!("[bridge_block_air] ALL 12 adversarial negatives PASSED!");
}
