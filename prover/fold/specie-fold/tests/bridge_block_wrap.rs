//! End-to-end wrap of `BridgeBlock24Air` (32 ops, 4 `Π_meta` batch slots, 76 public inputs).
//! A five-op block (register, two locks, two releases) and a full 32-op block (four
//! registers, four locks, twenty-four interleaved releases across four batches) both
//! prove under the cached uniform outer circuit and share one verifying key.
//! A missing active batch slot, a wrong batch proof, a forged preprocessed table,
//! and a swapped `anchor` or `burn_contract` fail in-circuit Stage-2 and the native
//! pre-check.

use std::time::Instant;

use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use plonky2::plonk::circuit_data::VerifierCircuitData;

use specie_fold::pipeline::{
    bridge_block_stage1_data, bridge_block_uniform_circuit, dummy_batch_burn_wrap,
    make_batch_burn_bundle, make_batch_burn_bundle_with_forged_table, make_bridge_block_bundle,
    prove_bridge_block_uniform_raw, wrap_bridge_block_uniform_cached, wrap_real_batch_burn,
    wrap_real_batch_burn_cached, wrap_real_bridge_block_cached, ReleaseBatchSlot,
};
use specie_fold::vk::verifier_only_commit_field;
use specie_fold::{C, D, NHO};

use specie_prover::air::bridge_block24::{
    BridgeBlockWitness, BridgeLockWitness, BridgeOpWitness, BridgeRegisterWitness,
    BridgeReleaseWitness, MAX_BATCHES, MAX_OPS, PI_CORE_COUNT,
};
use specie_prover::air::chain_id_fold24::NW as CID_NW;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_verify::{expected_nf, BatchBurnWitness, ENVELOPE_VERSION_V1};
use specie_prover::nullifier_w24::{leaf_hash as null_leaf_hash, nf_key, Nullifier, DEPTH};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::registry_w24::{leaf_hash as reg_leaf_hash, Registry};
use specie_prover::state_machine::{release_fee, MIN_LOCK_AMOUNT};

fn word(tag: u32) -> Word12 {
    let mut w = ZERO12;
    for i in 0..12 {
        w[i] = F::new(tag.wrapping_mul(1009).wrapping_add(i as u32 * 37 + 1));
    }
    w
}

fn bits_of(idx: u64) -> Vec<bool> {
    (0..DEPTH).map(|l| ((idx >> l) & 1) == 1).collect()
}

fn make_params(tag: u32, vk_commit: Word12) -> [Word12; CID_NW] {
    let mut cfg = ZERO12;
    cfg[0] = F::new(ENVELOPE_VERSION_V1);
    cfg[1] = F::new(100);
    [
        word(tag * 10 + 1),
        word(tag * 10 + 2),
        word(tag * 10 + 3),
        vk_commit,
        cfg,
    ]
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

#[test]
fn bridge_block_uniform_wrap_end_to_end_and_adversarial() {
    let c = Consts24::frozen();

    let t0 = Instant::now();
    let (batch_data, _) = dummy_batch_burn_wrap();
    let rel_vk_commit = verifier_only_commit_field(&batch_data.verifier_only);
    eprintln!(
        "[bridge_block_wrap] warmup[1/3] dummy Π_meta built in {:.2}s (deg=2^{})",
        t0.elapsed().as_secs_f64(),
        batch_data.common.degree_bits()
    );
    let t1 = Instant::now();
    let s1_warm = bridge_block_stage1_data();
    eprintln!(
        "[bridge_block_wrap] warmup[2/3] Stage-1 BridgeBlock24Air wrap built in {:.2}s (deg=2^{}, num_pis={})",
        t1.elapsed().as_secs_f64(),
        s1_warm.common.degree_bits(),
        s1_warm.common.num_public_inputs
    );
    let t2 = Instant::now();
    let uniform = bridge_block_uniform_circuit();
    eprintln!(
        "[bridge_block_wrap] warmup[3/3] Stage-2 uniform circuit built in {:.2}s (deg=2^{}, num_pis={}, expected {})",
        t2.elapsed().as_secs_f64(),
        uniform.data.common.degree_bits(),
        uniform.data.common.num_public_inputs,
        PI_CORE_COUNT + 4
    );
    assert_eq!(uniform.data.common.num_public_inputs, PI_CORE_COUNT + 4);

    let mut reg_a = Registry::seeded();
    let mut null_a = Nullifier::seeded();
    let reg_in_a = reg_a.root(&c);
    let null_in_a = null_a.root(&c);
    let params_a = make_params(1, rel_vk_commit);
    let (cid_a, w_reg_a) = step_register(&c, &mut reg_a, 0, params_a);
    let w_lk1 = step_lock(&c, &mut reg_a, 1, &cid_a, MIN_LOCK_AMOUNT + 50_000, 1, word(201), word(202));
    let w_lk2 = step_lock(&c, &mut reg_a, 2, &cid_a, MIN_LOCK_AMOUNT + 80_000, 2, word(203), word(204));
    let burns_a = vec![
        BatchBurnWitness::new(21_249, word(401), word(301) ),
        BatchBurnWitness::new(21_250, word(402), word(302) ),
    ];
    let nf1 = expected_nf(&c, &cid_a, &burns_a[0].burn_id);
    let nf2 = expected_nf(&c, &cid_a, &burns_a[1].burn_id);
    let w_rel1 = step_release(&c, &mut reg_a, &mut null_a, 3, 10, 21_249, 21_249 - release_fee(100, 21_249), burns_a[0].dest_owner, nf1, 0, params_a);
    let w_rel2 = step_release(&c, &mut reg_a, &mut null_a, 3, 11, 21_250, 21_250 - release_fee(100, 21_250), burns_a[1].dest_owner, nf2, 0, params_a);

    let (b_bundle_a, _) = make_batch_burn_bundle(
        cid_a,
        params_a[specie_prover::tx_wire::pw::ANCHOR_GENESIS],
        params_a[specie_prover::tx_wire::pw::BURN_CONTRACT],
        &burns_a,
    );
    let (bd_a, bp_a) = wrap_real_batch_burn_cached(&b_bundle_a);

    let wit_a = BridgeBlockWitness { height: 0,
        reg_in: reg_in_a,
        null_in: null_in_a,
        bd_in: ZERO12,
        ops: vec![
            BridgeOpWitness::Register(w_reg_a),
            BridgeOpWitness::Lock(w_lk1),
            BridgeOpWitness::Lock(w_lk2),
            BridgeOpWitness::Release(w_rel1),
            BridgeOpWitness::Release(w_rel2),
        ],
    };
    let slots_a = [
        Some(ReleaseBatchSlot { verifier_only: &bd_a.verifier_only, proof: &bp_a }),
        None,
        None,
        None,
    ];
    let t_a = Instant::now();
    let (data_a, proof_a) = wrap_bridge_block_uniform_cached(&wit_a, &slots_a)
        .expect("Block A (5 ops, 1 batch) uniform wrap must succeed");
    let prove_a_s = t_a.elapsed().as_secs_f64();
    let tv_a = Instant::now();
    let vd = VerifierCircuitData::<KoalaBear, C, D, NHO> {
        verifier_only: data_a.verifier_only.clone(),
        common: data_a.common.clone(),
    };
    vd.verify(proof_a.clone()).expect("Block A uniform proof must verify");
    let ver_a_ms = tv_a.elapsed().as_secs_f64() * 1000.0;
    eprintln!(
        "[bridge_block_wrap] Block A (5 ops, 1 batch): cached_prove={prove_a_s:.2}s  verify={ver_a_ms:.1}ms  proof_bytes={}",
        proof_a.to_bytes().len()
    );
    assert_eq!(&proof_a.public_inputs[0..12], &reg_in_a[..]);
    assert_eq!(&proof_a.public_inputs[12..24], &null_in_a[..]);
    assert_eq!(&proof_a.public_inputs[24..36], &ZERO12[..]);
    assert_eq!(&proof_a.public_inputs[36..48], &reg_a.root(&c)[..]);
    assert_eq!(&proof_a.public_inputs[48..60], &null_a.root(&c)[..]);

    let mut reg_b = Registry::seeded();
    let mut null_b = Nullifier::seeded();
    let reg_in_b = reg_b.root(&c);
    let null_in_b = null_b.root(&c);

    let mut ops_b = Vec::with_capacity(MAX_OPS);
    let mut params_b = Vec::new();
    let mut cids_b = Vec::new();
    for m in 0..MAX_BATCHES {
        let p = make_params(10 + m as u32, rel_vk_commit);
        let (cid, wr) = step_register(&c, &mut reg_b, m as u32, p);
        ops_b.push(BridgeOpWitness::Register(wr));
        params_b.push(p);
        cids_b.push(cid);
    }
    for m in 0..MAX_BATCHES {
        let wl = step_lock(&c, &mut reg_b, (4 + m) as u32, &cids_b[m], 500_000, m as u32, word(500 + m as u32), word(600 + m as u32));
        ops_b.push(BridgeOpWitness::Lock(wl));
    }
    let mut batch_burns: [Vec<BatchBurnWitness>; MAX_BATCHES] = core::array::from_fn(|_| Vec::new());
    // Releases group contiguously in slot order: the wire partition is in-order and each
    // batch contiguous, so slot m takes releases [6m, 6m+6).
    for j in 0..24u32 {
        let m = (j as usize) / 6;
        let gross = 25_000 + (j as u64) * 111;
        let net = gross - release_fee(100, gross);
        let dest = word(700 + j);
        let burn_id = word(800 + j);
        let nf = expected_nf(&c, &cids_b[m], &burn_id);
        let w_rel = step_release(&c, &mut reg_b, &mut null_b, 8, 100 + j, gross, net, dest, nf, m, params_b[m]);
        batch_burns[m].push(BatchBurnWitness { gross_amount: gross, dest_owner: dest, burn_id,
            domain: specie_prover::signing_domain::trace_signing_domain(),
        });
        ops_b.push(BridgeOpWitness::Release(w_rel));
    }
    assert_eq!(ops_b.len(), MAX_OPS);

    let mut batch_wraps = Vec::with_capacity(MAX_BATCHES);
    for m in 0..MAX_BATCHES {
        let (bb, _) = make_batch_burn_bundle(
            cids_b[m],
            params_b[m][specie_prover::tx_wire::pw::ANCHOR_GENESIS],
            params_b[m][specie_prover::tx_wire::pw::BURN_CONTRACT],
            &batch_burns[m],
        );
        batch_wraps.push(wrap_real_batch_burn_cached(&bb));
    }
    let slots_b: [Option<ReleaseBatchSlot<'_>>; 4] = core::array::from_fn(|m| {
        Some(ReleaseBatchSlot {
            verifier_only: &batch_wraps[m].0.verifier_only,
            proof: &batch_wraps[m].1,
        })
    });

    let wit_b = BridgeBlockWitness { height: 0, reg_in: reg_in_b, null_in: null_in_b, bd_in: ZERO12, ops: ops_b };
    let t_b0 = Instant::now();
    let (bb_bundle_b, _) = make_bridge_block_bundle(&wit_b).expect("Block B STARK must verify");
    let stark_b_s = t_b0.elapsed().as_secs_f64();
    let t_s1 = Instant::now();
    let (s1_data, s1_proof_b) = wrap_real_bridge_block_cached(&bb_bundle_b);
    let s1_s = t_s1.elapsed().as_secs_f64();
    let t_s2 = Instant::now();
    let (data_b, proof_b) = prove_bridge_block_uniform_raw(&s1_proof_b, &slots_b)
        .expect("Block B (K=32, M=4) uniform wrap must succeed");
    let s2_s = t_s2.elapsed().as_secs_f64();
    let tv_b = Instant::now();
    vd.verify(proof_b.clone()).expect("Block B uniform proof must verify under identical VK");
    let ver_b_ms = tv_b.elapsed().as_secs_f64() * 1000.0;
    eprintln!(
        "[bridge_block_wrap] Block B (K=32, M=4): stark={stark_b_s:.2}s  stage1(2^{})={s1_s:.2}s  stage2(2^{})={s2_s:.2}s  total={:.2}s  verify={ver_b_ms:.1}ms",
        s1_data.common.degree_bits(),
        data_b.common.degree_bits(),
        stark_b_s + s1_s + s2_s
    );
    assert_eq!(data_a.verifier_only, data_b.verifier_only, "uniform VK must be identical across all K & M");
    assert_eq!(&proof_b.public_inputs[36..48], &reg_b.root(&c)[..]);
    assert_eq!(&proof_b.public_inputs[48..60], &null_b.root(&c)[..]);

    let (bb_bundle_a, _) = make_bridge_block_bundle(&wit_a).unwrap();
    let (_, s1_proof_a) = wrap_real_bridge_block_cached(&bb_bundle_a);

    assert!(
        prove_bridge_block_uniform_raw(&s1_proof_a, &[None, None, None, None]).is_err(),
        "missing active batch slot must fail in-circuit"
    );

    let bad_swap = [
        Some(ReleaseBatchSlot { verifier_only: &batch_wraps[0].0.verifier_only, proof: &batch_wraps[0].1 }),
        None,
        None,
        None,
    ];
    assert!(
        prove_bridge_block_uniform_raw(&s1_proof_a, &bad_swap).is_err(),
        "wrong Π_meta batch proof must fail in-circuit"
    );
    assert!(
        wrap_bridge_block_uniform_cached(&wit_a, &bad_swap).is_err(),
        "native pre-check must also reject wrong Π_meta cleanly"
    );

    let (forged_bundle, _) = make_batch_burn_bundle_with_forged_table(
        cid_a,
        params_a[specie_prover::tx_wire::pw::ANCHOR_GENESIS],
        params_a[specie_prover::tx_wire::pw::BURN_CONTRACT],
        &burns_a,
    );
    let (forged_data, forged_proof) = wrap_real_batch_burn(&forged_bundle);
    let forged_slots = [
        Some(ReleaseBatchSlot { verifier_only: &forged_data.verifier_only, proof: &forged_proof }),
        None,
        None,
        None,
    ];
    assert!(
        prove_bridge_block_uniform_raw(&s1_proof_a, &forged_slots).is_err(),
        "forged D_release must fail in-circuit"
    );

    let (bad_anc_bundle, _) = make_batch_burn_bundle(
        cid_a,
        word(9991),
        params_a[specie_prover::tx_wire::pw::BURN_CONTRACT],
        &burns_a,
    );
    let (bad_anc_data, bad_anc_proof) = wrap_real_batch_burn_cached(&bad_anc_bundle);
    let bad_anc_slots = [
        Some(ReleaseBatchSlot { verifier_only: &bad_anc_data.verifier_only, proof: &bad_anc_proof }),
        None,
        None,
        None,
    ];
    assert!(
        prove_bridge_block_uniform_raw(&s1_proof_a, &bad_anc_slots).is_err(),
        "swapped ANCHOR Π_meta must fail in-circuit Stage-2"
    );
    assert!(
        wrap_bridge_block_uniform_cached(&wit_a, &bad_anc_slots).is_err(),
        "swapped ANCHOR Π_meta must also fail native pre-check"
    );

    let (bad_burn_bundle, _) = make_batch_burn_bundle(
        cid_a,
        params_a[specie_prover::tx_wire::pw::ANCHOR_GENESIS],
        word(9992),
        &burns_a,
    );
    let (bad_burn_data, bad_burn_proof) = wrap_real_batch_burn_cached(&bad_burn_bundle);
    let bad_burn_slots = [
        Some(ReleaseBatchSlot { verifier_only: &bad_burn_data.verifier_only, proof: &bad_burn_proof }),
        None,
        None,
        None,
    ];
    assert!(
        prove_bridge_block_uniform_raw(&s1_proof_a, &bad_burn_slots).is_err(),
        "swapped BURN_CONTRACT Π_meta must fail in-circuit Stage-2"
    );
    assert!(
        wrap_bridge_block_uniform_cached(&wit_a, &bad_burn_slots).is_err(),
        "swapped BURN_CONTRACT Π_meta must also fail native pre-check"
    );

    eprintln!("[bridge_block_wrap] ALL end-to-end & adversarial circuit checks PASSED!");
}
