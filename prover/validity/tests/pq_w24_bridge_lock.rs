//! Block-AIR integration tests for the bridge lock operation (op type 3) in `block_tx24`, width 24.
//! A v2 transaction spends through `InputDeleteLock` (plus optional change). Its op-type-3 leaf is a
//! trailing `BridgeLock` segment (amount = a_lock, owner = mint commitment) that touches no tree rail
//! but joins the op digest with a boundary-aware leaf. Surplus equals realized fee plus a_lock and is
//! bound to the trailing segment by the lock seed fold.
//! Negatives: a v2 tx without its lock segment, and a lock with no v2 tx, cannot be proven.
//! Verdicts use `common::constraint_outcome`: only a constraint rejection counts, not any panic.
//! Run with `--release`: debug constraint checking panics on the intentional negatives.

mod common;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::exec_root::exec_root_w24::exec_leaf_12_txbound;
use specie_prover::hash::commitment_of_12;
use specie_prover::digest_w24::lock_word;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, N2, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

fn signed_msgs(segs: &[Seg]) -> Vec<Word12> {
    let c = Consts24::frozen();
    let txfe = vec![(1_000_000u64, 1_000_000u64); 8];
    block::block_tx_dig_seeds(&c, segs, &txfe).iter().map(|sd| specie_prover::air::multi_wots_batch24::tx_message(&c, sd)).collect()
}

/// Native constraint check of a signed body. Construction panics are classified; only
/// `ConstraintRejected` is a soundness verdict.
fn lock_outcome(segs: &[Seg], msgs: Option<Vec<Word12>>) -> common::Outcome {
    let c = Consts24::frozen();
    let (depth, emission) = (30usize, 50u64);
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let msgs = msgs.clone().unwrap_or_else(|| signed_msgs(segs));
        let txfe = vec![(1_000_000u64, 1_000_000u64); msgs.len()];
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, segs, &msgs, 0, &[], &txfe, 0);
        let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, segs, &msgs);
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        (trace, pis, air)
    }));
    match built {
        Err(e) => common::classify_construction(e),
        Ok((trace, pis, air)) => common::constraint_outcome(&air, &trace, &pis),
    }
}

#[test]
fn w24_bridge_lock_weld_negatives() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xDEAD_10CC);
    let (a_in, a_lock) = (500_000u64, 25_000u64);
    let rfee2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let cb = Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) };
    let (in_o, in_s, out_o, out_s) = (nd12(&mut r), nd12(&mut r), nd12(&mut r), nd12(&mut r));
    let lock = Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: nd12(&mut r) };

    let mut v2 = vec![
        cb.clone(),
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: in_o, salt: in_s },
        Seg { op: Op::OutputInsert, amount: a_in - rfee2 - a_lock, owner: out_o, salt: out_s },
        lock.clone(),
    ];
    block::balance_sec_fees_for_test(&mut v2, 0);
    common::assert_proves("control: the v2 lock block must prove", lock_outcome(&v2, None));

    let mut missing = v2[..3].to_vec();
    block::balance_sec_fees_for_test(&mut missing, 0);
    common::assert_constraint_rejected(
        "v2 tx without its lock, under the signed v2 message, must be rejected by the circuit",
        lock_outcome(&missing, Some(signed_msgs(&v2))),
    );

    let mut v1 = vec![
        cb.clone(),
        Seg { op: Op::InputDelete, amount: a_in, owner: in_o, salt: in_s },
        Seg { op: Op::OutputInsert, amount: a_in - rfee1, owner: out_o, salt: out_s },
    ];
    block::balance_sec_fees_for_test(&mut v1, 0);
    common::assert_proves("control: the v1 block must prove", lock_outcome(&v1, None));

    let mut stray = v1.clone();
    stray.push(lock);
    block::balance_sec_fees_for_test(&mut stray, 0);
    common::assert_constraint_rejected(
        "a lock with no v2 tx must be rejected by the circuit",
        lock_outcome(&stray, None),
    );
}

#[test]
fn w24_bridge_lock_op_digest_matches_exec_encoding() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x0D16_E57);
    let rfee2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 0));
    let a_in = 5000u64;
    let a_lock = a_in - rfee2;
    let mint = nd12(&mut r);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: ZERO12 },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let (_, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    // spec: def:execroot
    let slots = block::last_trace_slots();
    let mut d = ZERO12;
    for (si, s) in segs.iter().enumerate() {
        if s.op == Op::CoinbaseInsert { continue; }
        let leaf = match s.op {
            Op::BridgeLock => {
                let pair = hash_two_n12(&c, &lock_word(s.amount), &mint);
                exec_leaf_12_txbound(&c, 3, 1, 0, &pair)
            }
            _ => exec_leaf_12_txbound(&c, 0, 1, slots[si], &commitment_of_12(&c, s.amount, &s.owner, &s.salt)),
        };
        d = hash_two_n12(&c, &d, &leaf);
    }
    assert_eq!(&pis[3 * N2 + 6..4 * N2 + 6], &d[..], "op_digest PI == boundary-aware exec_root_w24 leaf encoding");
}
