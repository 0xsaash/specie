//! Mutation-attribution tests for the block AIR: two malicious witnesses that each violate
//! exactly one constraint while every other weld still holds.
//!   * Forged executionRoot: skip the last op's digest-accumulator fold advance and pin the forged
//!     final digest as the public input, so only the accumulator advance constraint fails.
//!   * Merged transaction index: merge two txs' index at their boundary and refold the op digest,
//!     so only the boundary carry (and the tx-end balance) fails.
//! Neutralizing the target constraint in the mutation harness must make the witness provable.
//! Run with --release; soundness negatives panic under debug constraint checking.

mod common;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix as _;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg, TXIDX_COL, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

const EXEC_PI: usize = 3 * 12 + 6;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

/// Native constraint check of a trace. Only ConstraintRejected is a soundness verdict.
#[allow(clippy::ptr_arg)]
fn prove_verify(air: &BlockAir, _depth: usize, _n_segs: usize, trace: RowMajorMatrix<F>, pis: &Vec<F>) -> common::Outcome {
    common::constraint_outcome(air, &trace, pis)
}


/// Builds an honest block with one 2-input, 1-output transaction.
fn build_1tx_2in(depth: usize) -> (RowMajorMatrix<F>, Vec<F>, BlockAir, Vec<Seg>, Consts24) {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_A77_16);
    let (x, y) = (100_000u64, 100_000u64);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
    let z = x + y - rfee;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: x, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: y, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: z, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msg = tx_message(&c, &seeds[0]);
    let msgs = vec![msg, msg];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    assert_eq!(trace.width(), WIDTH);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    (trace, pis, air, segs, c)
}

#[test]
fn forged_execroot_dacc_fold_is_unprovable() {
    let depth = 14usize;
    let (trace, pis, air, segs, _c) = build_1tx_2in(depth);
    common::assert_proves("the honest block proves", prove_verify(&air, depth, segs.len(), trace, &pis));

    let (mut trace, mut pis, air, segs, c) = build_1tx_2in(depth);
    let forged = block::forge_skip_last_fold_for_test(&c, &mut trace, &segs, depth, &[]);
    for (i, f) in forged.iter().enumerate() {
        pis[EXEC_PI + i] = *f;
    }
    common::assert_constraint_rejected(
        "a forged executionRoot (last DACC fold advance skipped) must be UNPROVABLE",
        prove_verify(&air, depth, segs.len(), trace, &pis),
    );
}


/// Builds an honest block of a coinbase and two independent 1-in/1-out transactions.
fn build_2tx(depth: usize) -> (RowMajorMatrix<F>, Vec<F>, BlockAir, Vec<Seg>, Consts24) {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x_2B_2B2B);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (a_in, b_in) = (500_000u64, 400_000u64);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: b_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: b_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64), (rfee + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0]), tx_message(&c, &seeds[1])];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    (trace, pis, air, segs, c)
}

#[test]
fn merged_txidx_boundary_is_unprovable() {
    let depth = 14usize;
    let h = depth + 2;
    let (trace, pis, air, segs, _c) = build_2tx(depth);
    common::assert_proves("the honest 2-tx block proves", prove_verify(&air, depth, segs.len(), trace, &pis));

    let (mut trace, mut pis, air, segs, c) = build_2tx(depth);
    let total = trace.values.len() / WIDTH;
    for row in (3 * h)..total {
        trace.values[row * WIDTH + TXIDX_COL] = F::new(1);
    }
    let forged = block::refold_op_digest_for_test(&c, &mut trace, &segs, depth, &[]);
    for (i, f) in forged.iter().enumerate() {
        pis[EXEC_PI + i] = *f;
    }
    common::assert_constraint_rejected(
        "merged-txidx (boundary carry violated, op-digest refolded to match) must be UNPROVABLE",
        prove_verify(&air, depth, segs.len(), trace, &pis),
    );
}
