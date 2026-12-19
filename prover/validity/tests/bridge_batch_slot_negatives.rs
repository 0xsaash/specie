//! Forged-witness negatives for the bridge-block batch-slot partition weld.
//! Spec: a block's releases are partitioned in order across the batch slots, each
//! batch contiguous in the release section (release-proof subsection), and an
//! occupied slot has `b_cnt >= 1` (spec def:release states `1 <= b_cnt`). The AIR now
//! enforces both: BDIFF0/BDIFF1 on the last row of each release segment encode the
//! slot step to the next release segment as `bd0 + 2*bd1`, so a release whose slot
//! is lower than the previous release's fails the transition weld with a residual
//! no boolean pair can absorb; an active PI summary with count 0 fails the
//! `active * (1 - count * inv)` weld on the last row. Each forgery keeps every
//! honest column consistent (a test-only seam overrides only the recorded slot, or
//! only the PI active flag is flipped), so exactly one weld discriminates.
mod common;

use p3_matrix::Matrix as _;
use specie_prover::air::bridge_block24::{
    build_trace_and_pis, set_forge_release_slots_for_test, BridgeBlock24Air, BridgeBlockWitness,
    BridgeLockWitness, BridgeOpWitness, BridgeRegisterWitness, BridgeReleaseWitness, TOTAL_ROWS,
    WIDTH,
};
use specie_prover::air::chain_id_fold24::NW as CID_NW;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_verify::{expected_nf, ENVELOPE_VERSION_V1};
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

/// One registered chain, one lock funding it, and `release_slots.len()` releases
/// with the given batch slots (all balances, fees and nullifier paths honest).
fn mixed_block(release_slots: &[usize]) -> BridgeBlockWitness {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let mut nulls = Nullifier::seeded();
    let reg_in = reg.root(&c);
    let null_in = nulls.root(&c);
    let params = make_params(1);
    let (cid, w_reg) = step_register(&c, &mut reg, 0, params);
    let lock_amt = MIN_LOCK_AMOUNT + 200_000;
    let w_lk = step_lock(&c, &mut reg, 1, &cid, lock_amt, 7, word(201), word(202));

    let mut ops = vec![BridgeOpWitness::Register(w_reg), BridgeOpWitness::Lock(w_lk)];
    for (j, &slot) in release_slots.iter().enumerate() {
        let gross = 21_249u64 + j as u64;
        let net = gross - release_fee(0, gross);
        let nf = expected_nf(&c, &cid, &word(300 + j as u32));
        let dest = word(400 + j as u32);
        let rel = step_release(
            &c,
            &mut reg,
            &mut nulls,
            2,
            10 + j as u32,
            gross,
            net,
            dest,
            nf,
            slot,
            params,
        );
        ops.push(BridgeOpWitness::Release(rel));
    }
    BridgeBlockWitness { height: 0, reg_in, null_in, bd_in: ZERO12, ops }
}

/// Builds the trace and PIs, then runs the native constraint check. A construction
/// panic is a harness fault: the seam must let the generator construct the forgery
/// so the constraints alone deliver the verdict.
fn stages(w: &BridgeBlockWitness) -> common::Outcome {
    let c = Consts24::frozen();
    let air = BridgeBlock24Air { c: c.clone() };
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| build_trace_and_pis(&c, w)));
    let (trace, pis) = match built {
        Ok(x) => x,
        Err(e) => panic!(
            "the forgery must BUILD a trace (the seam is on) — a construction panic is a harness fault, not a verdict: {}",
            common::panic_msg(e)
        ),
    };
    assert_eq!(trace.height(), TOTAL_ROWS);
    assert_eq!(trace.width(), WIDTH);
    common::constraint_outcome(&air, &trace, &pis.to_vec())
}

/// Control: releases in slots 0,0,1,1 (contiguous, in order, both slots occupied) satisfy every constraint.
#[test]
fn control_in_order_slots_accepted() {
    let w = mixed_block(&[0, 0, 1, 1]);
    common::assert_proves("releases in slots 0,0,1,1 (contiguous, in order)", stages(&w));
}

/// A release whose slot is lower than the previous release's breaks the contiguous
/// in-order partition: the slot-step weld at the segment boundary fires.
#[test]
fn decreasing_slot_rejected_mutation_proven() {
    let w = mixed_block(&[0, 0, 1]);
    let prev = set_forge_release_slots_for_test(Some(vec![0, 0, 0, 1, 0]));
    let o = stages(&w);
    let _ = set_forge_release_slots_for_test(prev);
    common::assert_constraint_rejected_fmt!(
        o,
        "a release in a slot lower than the previous release's must be REJECTED (slot-step weld)"
    );
}

/// An active batch summary must count at least one release: flipping the active PI
/// flag of an empty slot leaves count 0 and no BSEL bit, so only the
/// active * (1 - count * inv) weld on the last row discriminates.
#[test]
fn active_slot_without_count_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let air = BridgeBlock24Air { c: c.clone() };
    let w = mixed_block(&[0, 1]);
    let (trace, mut pis) = build_trace_and_pis(&c, &w);
    assert!(!pis.batches[2].active && pis.batches[2].count == 0, "slot 2 starts empty (control)");
    common::assert_proves("slots 0 and 1 occupied, slot 2 honestly empty", common::constraint_outcome(&air, &trace, &pis.to_vec()));
    pis.batches[2].active = true;
    common::assert_rejects!(
        common::constraint_rejects(&air, &trace, &pis.to_vec()),
        "an active batch summary with b_cnt = 0 must be REJECTED (active*(1 - count*inv) weld)"
    );
}
