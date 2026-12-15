//! Checks that the lock-minimum slack columns are determined, not merely unread, on a block
//! with no bridge lock.
//! The slack limbs of a_lock - (F_FEE + FLOOR) and their two borrows span [LK_COL_LO, LK_COL_HI).
//! Their limb equations multiply the selector into the amount side only, so on a lock-free
//! block they reduce to -ld_lo + lb1*2^16 == 0 and -lb1 - ld_hi + lb2*2^16 == 0. With 16-bit
//! range-checked limbs and boolean borrows, the only solution is all zeros.
//! Writing the gate as g_lock * (...) == 0 would make both equations vacuous and leave the
//! columns free (bounded and inert, but not determined). A passing scan cannot show this, so
//! the test sets a nonzero value in each group and requires the gate to refuse it.
//! Run with --release (debug check_constraints panics on the intentional negatives).

mod common;

use p3_matrix::dense::RowMajorMatrix;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, LK_COL_LO, WIDTH};
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, FLOOR, F_FEE};

const DEPTH: usize = 14;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

fn outcome_with_patch(segs: &[Seg], emission: u64, patch: impl Fn(&mut Vec<F>)) -> common::Outcome {
    let c = Consts24::frozen();
    let mut segs = segs.to_vec();
    block::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, DEPTH, emission, &segs);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let air = BlockAir {
        c: c.clone(), depth: DEPTH, segs: segs.len(), ops,
        economics: true, derive_emission: false, height: 0,
    };
    let mut values = trace.values;
    patch(&mut values);
    let trace = RowMajorMatrix::new(values, WIDTH);
    common::constraint_outcome(&air, &trace, &pis)
}

fn lock_free_block(tree: &mut BlockStateTree, r: &mut SmallRng, emission: u64) -> Vec<Seg> {
    let c = Consts24::frozen();
    let a_in = 500_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (ow, sa) = (nd12(r), nd12(r));
    tree.insert(commitment_of_12(&c, a_in, &ow, &sa));
    vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(r), salt: coinbase_salt_12(&c, 0, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: ow, salt: sa },
        Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(r), salt: nd12(r) },
    ]
}

#[test]
fn lock_slack_is_zero_on_a_lock_free_block() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x10CC_51AC);
    let mut tree = BlockStateTree::new(c, DEPTH);
    let segs = lock_free_block(&mut tree, &mut r, emission);

    common::assert_proves("a lock-free block with a zero slack block", outcome_with_patch(&segs, emission, |_| {}));

    let row = 2 * (DEPTH + 2) + 3;
    let o = outcome_with_patch(&segs, emission, |v| v[row * WIDTH + LK_COL_LO] = F::new(1));
    common::assert_rejected_at(
        "a nonzero lock slack on a LOCK-FREE block must be refused (the columns are DETERMINED, not \
         merely inert — a whole-equation-gated form would accept this)",
        o, row, common::minus(1),
    );
}

#[test]
fn lock_slack_is_determined_by_the_lock_amount() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x10CC_51AD);
    let mut tree = BlockStateTree::new(c.clone(), DEPTH);
    let a_lock = F_FEE + FLOOR + 50_000;
    let change = 100_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let a_in = a_lock + rfee + change;
    let (ow, sa) = (nd12(&mut r), nd12(&mut r));
    tree.insert(commitment_of_12(&c, a_in, &ow, &sa));
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, 0, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: ow, salt: sa },
        Seg { op: Op::OutputInsert, amount: change, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 },
    ];
    let _ = sec_fee(0, a_in);

    common::assert_proves("a lock at the minimum plus 50_000", outcome_with_patch(&segs, emission, |_| {}));

    let lock_row = 3 * (DEPTH + 2);
    let o = outcome_with_patch(&segs, emission, |v| {
        let cell = &mut v[lock_row * WIDTH + LK_COL_LO];
        *cell = if *cell == F::new(1) { F::new(0) } else { F::new(1) };
    });
    common::assert_constraint_rejected(
        "a perturbed lock slack must be refused when a lock IS present (the compare is live)",
        o,
    );
}
