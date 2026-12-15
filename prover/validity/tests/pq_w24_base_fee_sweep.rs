//! Drives a varying baseFee through the block proof. Other end-to-end tests pin baseFee to
//! BASE_FEE_GENESIS, so none exercised the conservation weld of `block_tx24` at other values.
//! A block's realized fee `realized_fee(baseFee, vsize)` is welded to the `fee_digest` public input
//! (FEED), which is derived from the header baseFee. A block proves only if its fees were computed
//! for the same baseFee its public inputs declare.
//!
//! - `base_fee_proof_sweep_conserves`: an EIP-1559 baseFee walk (floor, mid, up-cap, up-cap,
//!   down-cap); each value drives a conserving block that proves and verifies.
//! - `base_fee_proof_declared_mismatch_is_unprovable`: fees computed for one baseFee but public
//!   inputs declaring another break the FEED weld, so the block cannot be proven.
//! Run with --release (the debug constraint check panics on the intentional negative).

mod common;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{base_fee_next, realized_fee, vsize, BASE_FEE_GENESIS, MAX_PAYLOAD};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

/// Native constraint check of a 1-in/1-out block priced at fee_base while declaring pi_base.
fn prove_block(fee_base: u64, pi_base: u64) -> common::Outcome {
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let c = Consts24::frozen();
        let depth = 14usize;
        let emission = 50u64;
        let a_in = 30_000_000u64;
        let rfee = realized_fee(fee_base, vsize(1, 1, 1));
        let out = a_in - rfee;
        let mut r = SmallRng::seed_from_u64(0xBF_5EED ^ fee_base ^ (pi_base << 1));
        let mut segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: out, owner: nd12(&mut r), salt: nd12(&mut r) },
        ];
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let sec = specie_prover::state_machine::sec_fee(0, a_in);
        // The signed fee ceiling must cover both realized_fee and the security fee, or the proof
        // fails for an unrelated reason.
        let txfe = vec![(rfee + sec + 1_000, 1_000_000u64)];
        let seed = block::block_tx_dig_seeds(&c, &segs, &txfe)[0];
        let msgs = vec![tx_message(&c, &seed)];
        // The fee-division witness is priced at this thread-local baseFee; the public input still
        // declares pi_base, so a mismatch is rejected by the weld.
        let prev_bf = block::set_trace_base_fee(fee_base);
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
        block::set_trace_base_fee(prev_bf);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        let pis = block::public_inputs_fee_msgs(&c, &r_old, &r_new, emission, pi_base, &segs, &msgs);
        (air, trace, pis)
    }));
    match built {
        Err(e) => common::classify_construction(e),
        Ok((air, trace, pis)) => common::constraint_outcome(&air, &trace, &pis),
    }
}

#[test]
fn base_fee_proof_sweep_conserves() {
    let mut b = 8_000_000u64;
    let mut sweep = vec![BASE_FEE_GENESIS, 100u64, 21_000u64, b];
    b = base_fee_next(b, MAX_PAYLOAD, 0);
    sweep.push(b);
    b = base_fee_next(b, MAX_PAYLOAD, 0);
    sweep.push(b);
    b = base_fee_next(b, 0, 0);
    sweep.push(b);
    for &bf in &sweep {
        common::assert_proves(
            &format!("a conserving block at baseFee={bf} must prove (FEED weld pins the fee to baseFee)"),
            prove_block(bf, bf),
        );
    }
}

#[test]
fn base_fee_proof_declared_mismatch_is_unprovable() {
    common::assert_proves("control: matching baseFee proves", prove_block(100_000, 100_000));
    common::assert_constraint_rejected(
        "PIs declaring a HIGHER baseFee than the fees were computed for must be UNPROVABLE (FEED weld)",
        prove_block(100_000, 200_000),
    );
    common::assert_constraint_rejected(
        "PIs declaring a LOWER baseFee than the fees were computed for must be UNPROVABLE (FEED weld)",
        prove_block(200_000, 100_000),
    );
}
