//! Soundness negatives for the witnessed bridge selectors and the register fee burn in the
//! block circuit (BlockAir). A forged selector, or a register that escapes the burn, must be
//! unprovable. Covers: a release selector on a v1 delete (violates srel*(1-sins)==0 and diverges
//! the execution root leaf), a lock selector on a v1 tx, the registration-fee surplus weld, the
//! register fee escape pins, and the forward pin on the register selector. Each test has an honest
//! control that proves.
//! Run with `--release`: v3 soundness negatives panic under debug check_constraints.

mod common;
use p3_matrix::Matrix as _;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg, PI_BLOCK_LOAD, PI_FEE, PI_PAYLOAD_LEN, SRELW_COL, STXLOCKW_COL, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

#[allow(clippy::ptr_arg)]
fn prove_verify(air: &BlockAir, _depth: usize, _n_segs: usize, trace: p3_matrix::dense::RowMajorMatrix<F>, pis: &Vec<F>) -> common::Outcome {
    common::constraint_outcome(air, &trace, pis)
}

fn build_honest_v1(depth: usize) -> (p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, BlockAir, usize) {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_5E1_EC7);
    let a_in = 500_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    assert_eq!(trace.width(), WIDTH);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    (trace, pis, air, segs.len())
}

#[test]
fn srel_on_v1_delete_is_unprovable() {
    let depth = 14usize;
    let h = depth + 2;
    let (trace, pis, air, n) = build_honest_v1(depth);
    common::assert_proves("the honest v1 block proves", prove_verify(&air, depth, n, trace, &pis));

    let (mut trace, pis, air, n) = build_honest_v1(depth);
    for rr in 0..h {
        trace.values[(h + rr) * WIDTH + SRELW_COL] = F::new(1);
    }
    common::assert_constraint_rejected(
        "srel=1 on a v1 delete (sins=0) is the type/behaviour mismatch and must be UNPROVABLE",
        prove_verify(&air, depth, n, trace, &pis),
    );
}

fn build_funded_register(depth: usize, under_burn: bool) -> (p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, BlockAir, usize) {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_5E9_1274);
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in = reg_fee + rfee + 500_000;
    let a_out = if under_burn { a_in - rfee } else { a_in - reg_fee - rfee };
    let chain_id = nd12(&mut r);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_out, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeRegister, amount: 0, owner: chain_id, salt: ZERO12 },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    (trace, pis, air, segs.len())
}

#[test]
fn register_registration_fee_surplus_weld() {
    let depth = 14usize;
    let (trace, pis, air, n) = build_funded_register(depth, false);
    common::assert_proves(
        "a register burning the exact REGISTRATION_FEE must prove",
        prove_verify(&air, depth, n, trace, &pis),
    );
    let (trace, pis, air, n) = build_funded_register(depth, true);
    common::assert_constraint_rejected(
        "a register that under-burns REGISTRATION_FEE must be UNPROVABLE (SRGTX surplus weld)",
        prove_verify(&air, depth, n, trace, &pis),
    );
}

#[test]
fn stxlock_on_v1_tx_is_unprovable() {
    let depth = 14usize;
    let h = depth + 2;
    let (trace, pis, air, n) = build_honest_v1(depth);
    common::assert_proves("STXLOCK control: the honest v1 block proves", prove_verify(&air, depth, n, trace, &pis));

    let (mut trace, pis, air, n) = build_honest_v1(depth);
    let tx_end_row = 2 * h + (h - 1);
    trace.values[tx_end_row * WIDTH + STXLOCKW_COL] = F::new(1);
    common::assert_constraint_rejected(
        "STXLOCK=1 on a v1 tx (no lock seg) must break LKD==LK2D ⇒ UNPROVABLE",
        prove_verify(&air, depth, n, trace, &pis),
    );
}

fn build_register_v1_escape(depth: usize) -> (p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, BlockAir, usize) {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_B3_5CADE);
    let a_in = 500_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_out = a_in - rfee;
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out = Seg { op: Op::OutputInsert, amount: a_out, owner: nd12(&mut r), salt: nd12(&mut r) };
    let reg = Seg { op: Op::BridgeRegister, amount: 0, owner: nd12(&mut r), salt: ZERO12 };
    let mut segs_v1 = vec![cb.clone(), del.clone(), out.clone()];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_v1, 0);
    let mut segs_v3 = vec![cb, del, out, reg];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_v3, 0);
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds_v1 = block::block_tx_dig_seeds(&c, &segs_v1, &txfe);
    let v1_msg = tx_message(&c, &seeds_v1[0]);
    let msgs = vec![v1_msg];
    block::set_escape_v1_register_for_test(true);
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs_v3, &msgs, 0, &[], &txfe, 0);
    block::set_escape_v1_register_for_test(false);
    let ops: Vec<Op> = segs_v3.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth, segs: segs_v3.len(), ops, economics: true, derive_emission: false, height: 0 };
    let prev_slots = block::set_trace_slots(Some(block::last_trace_slots()[..segs_v1.len()].to_vec()));
    let pis_v1 = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs_v1, &msgs);
    block::set_trace_slots(prev_slots);
    let mut pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs_v3, &msgs);
    let fee_off = PI_FEE + 4;
    for i in 0..12 {
        pis[fee_off + i] = pis_v1[fee_off + i];
    }
    pis[PI_PAYLOAD_LEN] = pis_v1[PI_PAYLOAD_LEN];
    pis[PI_BLOCK_LOAD] = pis_v1[PI_BLOCK_LOAD];
    (trace, pis, air, segs_v3.len())
}

#[test]
fn srgtx0_register_escape_is_unprovable() {
    let depth = 14usize;
    let (trace, pis, air, n) = build_funded_register(depth, false);
    common::assert_proves("an honest register (SRGTX=1, burns the fee) proves", prove_verify(&air, depth, n, trace, &pis));

    let (trace, pis, air, n) = build_register_v1_escape(depth);
    common::assert_constraint_rejected(
        "a v1-consistent tx carrying a register op-leaf with SRGTX=0 (SREGW=1) must be UNPROVABLE — only the converse pin forbids it",
        prove_verify(&air, depth, n, trace, &pis),
    );
}

fn build_register_escape_matured_sep(depth: usize) -> (p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, BlockAir, usize) {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_A19_ABAD);
    let a_in = 500_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_out = a_in - rfee;
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out = Seg { op: Op::OutputInsert, amount: a_out, owner: nd12(&mut r), salt: nd12(&mut r) };
    let matured = Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: nd12(&mut r), salt: nd12(&mut r) };
    let reg = Seg { op: Op::BridgeRegister, amount: 0, owner: nd12(&mut r), salt: ZERO12 };
    let mut segs_v1 = vec![cb.clone(), del.clone(), out.clone()];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_v1, 0);
    let mut segs_v3 = vec![cb, del, out, matured, reg];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_v3, 0);
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds_v1 = block::block_tx_dig_seeds(&c, &segs_v1, &txfe);
    let msgs = vec![tx_message(&c, &seeds_v1[0])];
    block::set_escape_v1_register_for_test(true);
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs_v3, &msgs, 0, &[], &txfe, 0);
    block::set_escape_v1_register_for_test(false);
    let ops: Vec<Op> = segs_v3.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth, segs: segs_v3.len(), ops, economics: true, derive_emission: false, height: 0 };
    let prev_slots = block::set_trace_slots(Some(block::last_trace_slots()[..segs_v1.len()].to_vec()));
    let pis_v1 = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs_v1, &msgs);
    block::set_trace_slots(prev_slots);
    let mut pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs_v3, &msgs);
    let fee_off = PI_FEE + 4;
    for i in 0..12 { pis[fee_off + i] = pis_v1[fee_off + i]; }
    pis[PI_PAYLOAD_LEN] = pis_v1[PI_PAYLOAD_LEN];
    pis[PI_BLOCK_LOAD] = pis_v1[PI_BLOCK_LOAD];
    (trace, pis, air, segs_v3.len())
}

fn build_register_escape_orphan_del(depth: usize) -> (p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, BlockAir, usize) {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_A19_B00);
    let a_in = 500_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_out = a_in - rfee;
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out = Seg { op: Op::OutputInsert, amount: a_out, owner: nd12(&mut r), salt: nd12(&mut r) };
    let del2 = Seg { op: Op::InputDelete, amount: 1_000u64, owner: nd12(&mut r), salt: nd12(&mut r) };
    let reg = Seg { op: Op::BridgeRegister, amount: 0, owner: nd12(&mut r), salt: ZERO12 };
    let mut segs_v1 = vec![cb.clone(), del.clone(), out.clone()];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_v1, 0);
    let mut segs_v3 = vec![cb, del, out, del2, reg];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_v3, 0);
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds_v1 = block::block_tx_dig_seeds(&c, &segs_v1, &txfe);
    let msgs = vec![tx_message(&c, &seeds_v1[0])];
    block::set_escape_v1_register_for_test(true);
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs_v3, &msgs, 0, &[], &txfe, 0);
    block::set_escape_v1_register_for_test(false);
    let ops: Vec<Op> = segs_v3.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth, segs: segs_v3.len(), ops, economics: true, derive_emission: false, height: 0 };
    let prev_slots = block::set_trace_slots(Some(block::last_trace_slots()[..segs_v1.len()].to_vec()));
    let pis_v1 = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs_v1, &msgs);
    block::set_trace_slots(prev_slots);
    let mut pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs_v3, &msgs);
    let fee_off = PI_FEE + 4;
    for i in 0..12 { pis[fee_off + i] = pis_v1[fee_off + i]; }
    pis[PI_PAYLOAD_LEN] = pis_v1[PI_PAYLOAD_LEN];
    pis[PI_BLOCK_LOAD] = pis_v1[PI_BLOCK_LOAD];
    (trace, pis, air, segs_v3.len())
}

#[test]
fn register_fee_escape_via_active_separator_unprovable() {
    let depth = 14usize;
    let (trace, pis, air, n) = build_register_escape_matured_sep(depth);
    common::assert_constraint_rejected(
        "A19(a): register-fee escape via a MATURED-coinbase separator (SRGTX=0) must be UNPROVABLE (register-predecessor pin)",
        prove_verify(&air, depth, n, trace, &pis),
    );
    let (trace, pis, air, n) = build_register_escape_orphan_del(depth);
    common::assert_constraint_rejected(
        "A19(b): register-fee escape via an ORPHAN-delete separator (SRGTX=0) must be UNPROVABLE (register-predecessor pin)",
        prove_verify(&air, depth, n, trace, &pis),
    );
}



#[test]
fn srgtx_forward_pin_sregw0_forge_is_unprovable() {
    let depth = 14usize;
    let h = depth + 2;
    let (trace, pis, air, n) = build_funded_register(depth, false);
    common::assert_proves("control: an honest register block proves", prove_verify(&air, depth, n, trace, &pis));

    let (mut trace, pis, air, n) = build_funded_register(depth, false);
    for rr in 0..h {
        trace.values[(3 * h + rr) * WIDTH + block::SREGW_COL] = F::new(0);
    }
    common::assert_constraint_rejected(
        "a register tx-end with SRGTX=1 but SREGW=0 on the following seg MUST be UNPROVABLE (the forward weld fires; op-digest backstops)",
        prove_verify(&air, depth, n, trace, &pis),
    );
}

