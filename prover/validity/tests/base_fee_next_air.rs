//! Checks the in-circuit next-base-fee rule of the block AIR against the native rule.
//!
//! Uses `check_constraints` only (no FRI proving), so a pass or fail is attributable to the AIR.
//!   * parity: for parent (base fee, payload, load) triples across every branch of the rule
//!     (byte- or load-dominant, equal to target, the +1 floor, +/-1/8 steps, fee floor bootstrap,
//!     the BASE_FEE_MAX cap), a block whose header baseFee equals `base_fee_next(parent)` satisfies it.
//!   * rejection: header baseFees that differ from the rule (not raising, not lowering, zero fee,
//!     over-charging, off-by-one, fake cap) are rejected by the AIR.
//! Run with `--release`.

mod common;
use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{base_fee_next, emission, realized_fee, vsize, BASE_FEE_MAX, TARGET_LOAD, TARGET_PAYLOAD};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

/// Builds a consensus-mode block for the parent triple and reports whether the AIR accepts it.
fn constraints_hold(parent: (u64, u64, u64), header_bf: u64) -> common::Outcome {
    let c = Consts24::frozen();
    let depth = 14usize;
    let em = emission(0);
    let mut r = SmallRng::seed_from_u64(0xA21 ^ parent.0 ^ (parent.1 << 3) ^ (parent.2 << 7) ^ (header_bf << 11));
    let rfee = realized_fee(header_bf, vsize(1, 1, 1));
    let (del_amt, del_owner, del_salt) = (u32::MAX as u64, nd12(&mut r), nd12(&mut r));
    let mut tree = BlockStateTree::new(c.clone(), depth);
    tree.insert(commitment_of_12(&c, del_amt, &del_owner, &del_salt));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: em, owner: nd12(&mut r), salt: specie_prover::hash::coinbase_salt_12(&c, 0, 0) },
        Seg { op: Op::InputDelete, amount: del_amt, owner: del_owner, salt: del_salt },
        Seg { op: Op::OutputInsert, amount: del_amt - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let prev_p = block::set_trace_parent_triple(parent.0, parent.1, parent.2);
    let prev_bf = block::set_trace_base_fee(header_bf);
    let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, em, &segs, &tree, 0);
    let pis = block::public_inputs_fee(&c, &r_old, &r_new, em, header_bf, &segs);
    block::set_trace_base_fee(prev_bf);
    block::set_trace_parent_triple(prev_p.0, prev_p.1, prev_p.2);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: true, height: 0 };
    common::constraint_outcome(&air, &trace, &pis)
}

/// Header baseFee equal to the native next-fee rule is accepted on every branch.
#[test]
fn air_parity_with_native_rule() {
    let tp = TARGET_PAYLOAD;
    let cases: &[((u64, u64, u64), u64)] = &[
        ((2, 0, 0), 2),
        ((2, 7692, 1), 2),
        ((1000, tp, 0), 1000),
        ((500, 0, TARGET_LOAD), 500),
        ((1000, 2 * tp, 0), 1125),
        ((1000, 0, 2 * TARGET_LOAD), 1125),
        ((1000, 0, 0), 875),
        ((1000, tp + 1, 0), 1001),
        ((16, 0, TARGET_LOAD + 1), 17),
        ((2000, tp / 2, 0), 1875),
        ((1, 0, 0), 2),
        ((7, tp + 1, 0), 8),
        ((7, 0, 0), 6),
        ((3, 0, 0), 2),
        ((1000, tp - 1, 0), 999),
        ((1000, 0, TARGET_LOAD - 1), 999),
        ((BASE_FEE_MAX, 2 * tp, 0), BASE_FEE_MAX),
        ((BASE_FEE_MAX - 10, 0, 2 * TARGET_LOAD), BASE_FEE_MAX),
        ((BASE_FEE_MAX - 1, tp + 1, 0), BASE_FEE_MAX),
        ((BASE_FEE_MAX, tp, 0), BASE_FEE_MAX),
        ((BASE_FEE_MAX, 0, 0), BASE_FEE_MAX - BASE_FEE_MAX / 8),
    ];
    assert_eq!(base_fee_next(0, 0, 0), specie_prover::state_machine::F_FEE,
               "native still clamps a zero parent to the floor");
    for &(parent, want) in cases {
        assert_eq!(base_fee_next(parent.0, parent.1, parent.2), want, "native rule mismatch for {parent:?}");
        common::assert_proves(&format!("parity: header baseFee {want} == base_fee_next{parent:?} MUST satisfy the AIR"), constraints_hold(parent, want));
    }
}

/// Header baseFees that differ from the next-fee rule are rejected.
#[test]
fn air_rejects_off_rule_base_fee() {
    let tp = TARGET_PAYLOAD;
    let reject = |parent: (u64, u64, u64), header_bf: u64, label: &str| {
        common::assert_constraint_rejected(label, constraints_hold(parent, header_bf));
    };
    reject((1000, 2 * tp, 0), 1000, "refusing the +1/8 raise MUST be rejected");
    reject((1000, 0, 0), 1000, "refusing the −1/8 cut MUST be rejected");
    reject((2, 0, 0), 0, "a baseFee=0 header MUST be rejected (floor)");
    reject((0, 0, 0), 0, "a baseFee=0 header off a zero parent MUST be rejected (floor)");
    reject((2, 0, 0), 3, "block 1 with baseFee 3 MUST be rejected");
    reject((1000, tp + 1, 0), 1000, "dropping the +1 floor MUST be rejected");
    reject((1000, 0, 2 * TARGET_LOAD), 1124, "off-by-one under the load-dominant raise MUST be rejected");
    reject((1000, 0, 2 * TARGET_LOAD), 1126, "off-by-one over the load-dominant raise MUST be rejected");
    reject((7, 0, 0), 7, "an empty block must not leave a base fee of 7 standing");
    reject((3, 0, 0), 3, "an empty block must not leave a base fee of 3 standing");
    reject((1000, tp - 1, 0), 1000, "a one-unit byte deficit must lower the fee");
    reject((1000, 0, TARGET_LOAD - 1), 1000, "a one-unit load deficit must lower the fee");
    reject((7, 0, 0), 5, "the minimum step is ONE, not two");
    reject((1000, tp - 1, 0), 998, "the minimum step is ONE, not two");
    reject((1000, tp, 0), 999, "an at-target parent must not be walked down");
    reject((1000, 0, TARGET_LOAD), 999, "an at-target parent must not be walked down");
    reject((BASE_FEE_MAX - 10, 0, 2 * TARGET_LOAD), BASE_FEE_MAX - 1, "cap: under-cap on a saturating parent MUST be rejected");
    reject((BASE_FEE_MAX - 10, 0, 2 * TARGET_LOAD), BASE_FEE_MAX - 9, "cap: the uncapped-then-wrapped value MUST be rejected");
    reject((BASE_FEE_MAX, 0, 0), BASE_FEE_MAX, "cap: refusing the −1/8 cut at the cap MUST be rejected");
    reject((1000, 0, 2 * TARGET_LOAD), BASE_FEE_MAX, "cap: a fake cap MUST be rejected");
}
