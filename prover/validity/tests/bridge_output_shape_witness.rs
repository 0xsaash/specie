//! Executes the output-count rules for bridge transactions against the block AIR.
//!
//! A v2 bridge lock must have exactly one output (the AIR cap allows at most one, and the change-output
//! rule requires one), and a v3 registration must have exactly one output. The AIR enforces these at
//! the transaction-end row. Each shape is built in forge mode (generator shape checks skipped) and
//! staged strictly at constraint level, with the block conserving at its own derived fee, so the AIR
//! cap is the only rejector. The two-output cases are mutation-checked in ci/mutants_block_tx24.py.
//! Run with --release; depth 14, no FRI.
mod common;
use common::*;
use specie_prover::air::block_tx24::{self as block, standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::bridge_register::REGISTRATION_FEE;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL, FLOOR};

const DEPTH: usize = 14;

fn w(seed: u32) -> Word12 { core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1))) }

/// Builds a coinbase plus one bridge tx (lock or registration) with n_out outputs, fee-conserving.
fn bridge_block(v3: bool, n_out: usize) -> (Vec<Seg>, Vec<Word12>, Vec<(u64, u64)>) {
    let c = Consts24::frozen();
    let version: u8 = if v3 { 3 } else { 2 };
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(version, 1, n_out));
    let out_amt = FLOOR + 50_000;
    let burn = if v3 { REGISTRATION_FEE } else { FLOOR + 100_000 };
    let a_in = burn + rfee + out_amt * n_out as u64;
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: w(0x1), salt: standalone_cb_salt(&c, 0) }];
    segs.push(Seg { op: if v3 { Op::InputDelete } else { Op::InputDeleteLock }, amount: a_in, owner: w(0xD1), salt: w(0xD2) });
    for i in 0..n_out { segs.push(Seg { op: Op::OutputInsert, amount: out_amt, owner: w(0xE1 + i as u32), salt: w(0xE9 + i as u32) }); }
    segs.push(if v3 { Seg { op: Op::BridgeRegister, amount: 0, owner: w(0xC1), salt: ZERO12 } }
              else { Seg { op: Op::BridgeLock, amount: burn, owner: w(0xB1), salt: ZERO12 } });
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let txfe = vec![(rfee + 10_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    (segs, msgs, txfe)
}

/// Stages the block in forge mode at constraint level and returns the outcome.
fn outcome(v3: bool, n_out: usize) -> Outcome {
    let c = Consts24::frozen();
    let (segs, msgs, txfe) = bridge_block(v3, n_out);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    stage(&air, move || {
        let prev_bf = block::set_trace_base_fee(BASE_FEE_GENESIS);
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, DEPTH, EMISSION_INITIAL, &segs, &msgs, 0, &[], &txfe, 0);
        block::set_trace_base_fee(prev_bf);
        (trace, block::public_inputs_fee_msgs(&c, &r_old, &r_new, EMISSION_INITIAL, BASE_FEE_GENESIS, &segs, &msgs))
    }, true, false)
}

#[test]
fn controls_one_output_lock_and_register_prove() {
    assert_eq!(outcome(false, 1).tag(), "proves", "the honest 1-output lock block must satisfy the constraints");
    assert_eq!(outcome(true, 1).tag(), "proves", "the honest 1-output register block must satisfy the constraints");
}

#[test]
fn lock_zero_outputs_rejected() {
    let o = outcome(false, 0);
    println!("v2 lock, 0 outputs: {}", o.tag());
    common::assert_rejects!(matches!(o, Outcome::ConstraintRejected(_)) || { assert_eq!(o.tag(), "proves", "harness fault: {o:?}"); false },
        "a v2 lock with no floating output must be REJECTED: {o:?}");
}

#[test]
fn lock_two_outputs_rejected_mutation_proven() {
    let o = outcome(false, 2);
    println!("v2 lock, 2 outputs: {}", o.tag());
    common::assert_rejects!(matches!(o, Outcome::ConstraintRejected(_)) || { assert_eq!(o.tag(), "proves", "harness fault: {o:?}"); false },
        "a lock tx with two outputs must be REJECTED (SLKTX ⇒ NOUT == 1; note the v2 digest lane \
         independently rejects a second output, so this direction is backstopped)");
}

#[test]
fn register_zero_outputs_rejected() {
    let o = outcome(true, 0);
    println!("v3 register, 0 outputs: {}", o.tag());
    assert!(matches!(o, Outcome::ConstraintRejected(_)), "a register with no output must be REJECTED (gc470): {o:?}");
}

#[test]
fn register_two_outputs_rejected_mutation_proven() {
    let o = outcome(true, 2);
    println!("v3 register, 2 outputs: {}", o.tag());
    common::assert_rejects!(matches!(o, Outcome::ConstraintRejected(_)) || { assert_eq!(o.tag(), "proves", "harness fault: {o:?}"); false },
        "a register tx with two outputs must be REJECTED");
}
