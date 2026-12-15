//! Checks the signed head counts weld in the block circuit.
//! The head of each tx's signed message carries n_in and n_out. The circuit carries them to the tx end
//! and welds them to the derived input and output counts, so a signed field is never left unread by
//! the circuit. The tests build a 2-in/2-out tx, confirm the honest trace satisfies every constraint,
//! and show that a head naming the wrong n_in or n_out is rejected.
//! Uses native constraint evaluation with a strict verdict.

mod common;

use p3_field::AbstractField;
use p3_matrix::Matrix as _;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg, DIGIN_COL, SDIGRST_COL, W0F_COL, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF)) }

fn two_in_two_out() -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, Vec<Seg>, usize) {
    let c = Consts24::frozen();
    let depth = 30usize; let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x5E9_D00);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 2));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 300_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: 200_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 250_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 250_000 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let m = tx_message(&c, &seeds[0]);
    let msgs = vec![m, m];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    (air, trace, pis, segs, depth)
}

fn forged_head_counts(n_in: u32, n_out: u32) -> common::Outcome {
    let (air, mut trace, pis, segs, depth) = two_in_two_out();
    let c = Consts24::frozen();
    let h = depth + 2;
    let a = h + 1;
    let v = trace.values.as_mut_slice();
    assert_eq!(v[a * WIDTH + SDIGRST_COL], F::one(), "the reset row");
    assert_eq!(v[a * WIDTH + W0F_COL], F::new(2), "the honest head signs n_in = 2");
    assert_eq!(v[a * WIDTH + W0F_COL + 1], F::new(2), "the honest head signs n_out = 2");
    v[a * WIDTH + W0F_COL] = F::new(n_in); v[a * WIDTH + W0F_COL + 1] = F::new(n_out);
    v[a * WIDTH + DIGIN_COL + 1] = F::new(n_in); v[a * WIDTH + DIGIN_COL + 2] = F::new(n_out);
    let new_msg = block::refold_dig_and_lane_for_test(&c, v, depth, segs.len());
    let r_old: Word12 = core::array::from_fn(|i| pis[i]);
    let r_new: Word12 = core::array::from_fn(|i| pis[12 + i]);
    let pis2 = block::public_inputs_msgs(&c, &r_old, &r_new, 50, &segs, &[new_msg, new_msg]);
    let o = common::constraint_outcome(&air, &trace, &pis2);
    eprintln!("head counts signed as (n_in, n_out) = ({n_in}, {n_out}) for a 2-in / 2-out tx: verdict = {} {:?}", o.tag(), o);
    o
}

#[test]
fn honest_two_in_two_out_proves() {
    let (air, trace, pis, _, _) = two_in_two_out();
    common::assert_proves("control: the honest 2-in / 2-out v1 block holds every constraint", common::constraint_outcome(&air, &trace, &pis));
}

#[test]
fn signed_n_in_mismatch_is_rejected() {
    common::assert_constraint_rejected("a signed head naming n_in = 1 for a 2-input tx must be rejected (HCNT weld: NIN = signed n_in)", forged_head_counts(1, 2));
}

#[test]
fn signed_n_out_mismatch_is_rejected() {
    common::assert_constraint_rejected("a signed head naming n_out = 1 for a 2-output tx must be rejected (HCNT weld: NOUT = signed n_out)", forged_head_counts(2, 1));
}
