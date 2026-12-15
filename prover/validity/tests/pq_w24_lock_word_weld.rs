//! Checks the block AIR weld that ties the transaction-side lock word to the lock-segment lock word.
//! The tx side folds the signed lock amount into one accumulator, the lock segment folds its own
//! lock word into another; the weld forces them equal. Without it a block could sign one lock
//! amount and record a different lock operation.
//! The negative uses a builder seam so the segment records the lock word plus one while the tx side
//! stays honest, a fully consistent trace that only this weld rejects. Runs at constraint level
//! (no FRI); the mutation harness must see the test accept once the weld is neutralized.
mod common;
use common::constraint_rejects;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

/// Builds a coinbase plus one lock tx whose lock segment word is offset by delta.
fn lock_block(delta: u32) -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>) {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xA51_B001);
    let rfee2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let a_in = 500_000u64;
    let a_lock = 100_000u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee2 - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock + delta as u64, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let prev = block::set_forge_lock_word_delta_for_test(delta);
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    block::set_forge_lock_word_delta_for_test(prev);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c, depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    (air, trace, pis)
}

#[test]
fn honest_lock_block_satisfies_the_weld() {
    let (air, trace, pis) = lock_block(0);
    common::assert_unprovable!(constraint_rejects(&air, &trace, &pis), "the honest lock block satisfies every constraint");
}

#[test]
fn forged_tx_side_lock_word_is_rejected_by_the_weld() {
    let (air, trace, pis) = lock_block(1);
    common::assert_rejects!(constraint_rejects(&air, &trace, &pis), "a lock segment amount ≠ the tx-side a_lock must be rejected (the tx-end / lock-segment boundary tie LKA == next.INO; the signed lock word == the segment's via LKD == LK2D)");
}
