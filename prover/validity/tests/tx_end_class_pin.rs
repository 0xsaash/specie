//! Checks pin 2 of the block AIR, STXEW*(1 - OUT - DEL) == 0: a transaction must end on an
//! output or a delete row.
//! The end flag STXE is derived only on transition rows and forbidden off segment-last rows,
//! both transition constraints, and the padding-tail rule covers only padded traces. So on an
//! exactly filled trace, whose final row is a segment-last row, STXE is a free witness there.
//! The test uses the one-output lock block [CB][DEL][OUT][LOCK] at depth 14 (64 rows, exact
//! fill). Its last row is in the LOCK segment (OUT = 0, DEL = 0); setting STXE there is the
//! end-class violation pin 2 must refuse.
//! Run with --release (debug check_constraints panics on the intentional negative).

mod common;

use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, STXEW_COL, WIDTH};
use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, FLOOR, F_FEE};

const DEPTH: usize = 14;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

fn lock_block_outcome(patch: impl Fn(&mut Vec<F>)) -> (common::Outcome, usize) {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x9_1_2_0);
    let mut tree = BlockStateTree::new(c.clone(), DEPTH);
    let a_lock = F_FEE + FLOOR + 50_000;
    let change = 100_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let a_in = a_lock + rfee + change;
    let (ow, sa) = (nd12(&mut r), nd12(&mut r));
    tree.insert(commitment_of_12(&c, a_in, &ow, &sa));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, 0, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: ow, salt: sa },
        Seg { op: Op::OutputInsert, amount: change, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 },
    ];
    block::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, DEPTH, emission, &segs);
    let rows = trace.height();
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let air = BlockAir {
        c: c.clone(), depth: DEPTH, segs: segs.len(), ops,
        economics: true, derive_emission: false, height: 0,
    };
    let mut values = trace.values;
    patch(&mut values);
    (common::constraint_outcome(&air, &RowMajorMatrix::new(values, WIDTH), &pis), rows)
}

#[test]
fn forged_tx_end_on_the_lock_segment_is_rejected() {
    let (honest, rows) = lock_block_outcome(|_| {});
    common::assert_proves("the honest one-output lock block", honest);
    assert_eq!(rows, 4 * (DEPTH + 2), "the block must be an EXACT FILL — that is where STXE is free");

    let last = rows - 1;
    let (o, _) = lock_block_outcome(|v| v[last * WIDTH + STXEW_COL] = F::new(1));
    common::assert_constraint_rejected(
        "a tx-end forged onto the lock segment's exact-fill final row (OUT = DEL = 0) must be refused",
        o,
    );
}

#[test]
fn pin2_refuses_the_forged_end_with_the_tx_end_check_as_the_backstop() {
    let (_, rows) = lock_block_outcome(|_| {});
    let last = rows - 1;
    let (o, _) = lock_block_outcome(|v| v[last * WIDTH + STXEW_COL] = F::new(1));
    let site = common::rejection_site(&o);
    let msg = match &o {
        common::Outcome::ConstraintRejected(m) => m.clone(),
        other => panic!("the forgery must be refused BY THE CONSTRAINTS, got {other:?}"),
    };
    eprintln!("pin 2 probe: forged end on row {last} refused at {site:?}\n  {msg}");
    common::assert_rejected_at(
        "pin 2 must be the gate that refuses a forged end on a non-output, non-delete segment",
        o,
        last,
        1,
    );
}
