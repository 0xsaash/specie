//! Forged-witness negatives for slot uniqueness within a block.
//! Behind `formal/Specie/Machines/SlotUniqueness.lean` (T1 `no_double_delete`, T2 `no_double_insert`,
//! T3 `no_insert_at_delete`): a block whose recorded placement re-deletes a slot, re-writes a slot, or
//! writes a slot consumed earlier in the block must be rejected by the constraints alone. Identity is
//! the slot, never the commitment: equal commitments at distinct slots are two honest ops.
//! Each forgery keeps every honest column consistent (a test-only seam lets witness generation take
//! the forged placement), so exactly one weld discriminates:
//!   T1/T2: the running-root continuity weld `smlast*(next.CR - NNODE)`.
//!   T3: the fixed-R fold weld `smlast*(sdel+sins+smat)*(RPO - R)`, for outputs, matured coins and
//!   bridge releases at a consumed slot.
mod common;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::hash::{bridge_derived_salt_12, coinbase_salt_12};
use specie_prover::state_machine::{realized_fee, vsize, AGG_LAG, BASE_FEE_GENESIS};

const DEPTH: usize = 14;
const EMISSION: u64 = 50;

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

fn rejects(segs: &[Seg], start: &BlockStateTree, slots: Option<Vec<u32>>, unchecked: bool, height: u64) -> bool {
    let c = Consts24::frozen();
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let prev_slots = block::set_trace_slots(slots);
    let prev_forge = block::set_forge_unchecked_placement_for_test(unchecked);
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (trace, r_old, r_new) = block::build_trace_on_height(&c, DEPTH, EMISSION, segs, start, height);
        let mut pis = block::public_inputs(&c, &r_old, &r_new, EMISSION, segs);
        pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
        pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
        (trace, pis)
    }));
    block::set_forge_unchecked_placement_for_test(prev_forge);
    block::set_trace_slots(prev_slots);
    let (trace, pis) = match built {
        Ok(x) => x,
        Err(e) => panic!("the placement must BUILD a trace (the seam is on) — a construction panic is a harness fault, not a verdict: {}", common::panic_msg(e)),
    };
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height };
    common::constraint_rejects(&air, &trace, &pis)
}

fn cb(c: &Consts24, r: &mut SmallRng) -> Seg { Seg { op: Op::CoinbaseInsert, amount: EMISSION, owner: nd12(r), salt: block::standalone_cb_salt(c, 0) } }
fn del(r: &mut SmallRng, amount: u64) -> Seg { Seg { op: Op::InputDelete, amount, owner: nd12(r), salt: nd12(r) } }
fn out(r: &mut SmallRng, amount: u64) -> Seg { Seg { op: Op::OutputInsert, amount, owner: nd12(r), salt: nd12(r) } }
fn leaf(c: &Consts24, s: &Seg) -> Word12 { commitment_of_12(c, s.amount, &s.owner, &s.salt) }

fn two_coin_start(c: &Consts24, r: &mut SmallRng, amount: u64) -> (BlockStateTree, Seg, Seg) {
    let (a, b) = (del(r, amount), del(r, amount));
    let mut start = BlockStateTree::new(c.clone(), DEPTH);
    let ia = start.insert(leaf(c, &a));
    let ib = start.insert(leaf(c, &b));
    assert_eq!((ia, ib), (0, 1));
    (start, a, b)
}

#[test]
fn control_two_txs_accepted_at_the_reference_placement() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x51_0001);
    let (start, a, b) = two_coin_start(&c, &mut r, 100);
    let segs = vec![cb(&c, &mut r), a, out(&mut r, 99), b, out(&mut r, 99)];
    assert!(!rejects(&segs, &start, None, false, 0), "the honest block must satisfy the constraints (control)");
    let policy = block::policy_slots(&c, &segs, &start, &[]);
    assert!(!rejects(&segs, &start, Some(policy), false, 0), "the same placement recorded explicitly (control)");
}

#[test]
fn double_delete_across_txs_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x51_0002);
    let (start, a, b) = two_coin_start(&c, &mut r, 100);
    let (x, y) = (out(&mut r, 99), out(&mut r, 99));
    let honest = vec![cb(&c, &mut r), a.clone(), x.clone(), b, y.clone()];
    let policy = block::policy_slots(&c, &honest, &start, &[]);
    assert_eq!(&policy[1..], &[0, 2, 1, 3]);
    let segs = vec![honest[0].clone(), a.clone(), x, a, y];
    let forged = vec![policy[0], 0, policy[2], 0, policy[4]];
    common::assert_rejects!(rejects(&segs, &start, Some(forged), true, 0), "a slot consumed twice in one block must be REJECTED (CR continuity)");
}

#[test]
fn double_write_in_block_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x51_0003);
    let (start, a, _b) = two_coin_start(&c, &mut r, 100_000);
    let fee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 2));
    let segs = vec![cb(&c, &mut r), a, out(&mut r, 50_000), out(&mut r, 50_000 - fee)];
    let policy = block::policy_slots(&c, &segs, &start, &[]);
    assert_ne!(policy[2], policy[3], "the reference placement gives the two outputs distinct slots");
    let forged = vec![policy[0], policy[1], policy[2], policy[2]];
    common::assert_rejects!(rejects(&segs, &start, Some(forged), true, 0), "a slot written twice in one block must be REJECTED (CR continuity)");
}

#[test]
fn output_at_consumed_slot_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x51_0004);
    let (start, a, _b) = two_coin_start(&c, &mut r, 100);
    let segs = vec![cb(&c, &mut r), a, out(&mut r, 99)];
    let policy = block::policy_slots(&c, &segs, &start, &[]);
    assert_ne!(policy[2], 0, "the reference placement never re-uses a slot freed this block (deferred-free)");
    let forged = vec![policy[0], policy[1], 0];
    common::assert_rejects!(rejects(&segs, &start, Some(forged), true, 0), "an output at a slot consumed this block must be REJECTED (fixed-R fold)");
}

#[test]
fn matured_coin_spent_in_its_block_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x51_0005);
    let (start, _a, _b) = two_coin_start(&c, &mut r, 100);
    let m = Seg { op: Op::MaturedCoinbaseInsert, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) };
    let m_del = Seg { op: Op::InputDelete, amount: 100, owner: m.owner, salt: m.salt };
    let segs = vec![cb(&c, &mut r), m, m_del, out(&mut r, 99)];
    common::assert_rejects!(rejects(&segs, &start, None, false, 0), "a matured coin spent in its own block must be REJECTED (fixed-R fold)");
}

#[test]
fn release_at_consumed_slot_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x51_0006);
    let h = AGG_LAG + 1;
    let (start, a, _b) = two_coin_start(&c, &mut r, 100);
    let nf = nd12(&mut r);
    let rel = Seg::bridge_release(&c, nf, 25_000, h, nd12(&mut r));
    let cbh = Seg { op: Op::CoinbaseInsert, amount: EMISSION, owner: nd12(&mut r), salt: coinbase_salt_12(&c, h, 0) };
    let mut segs = vec![cbh, a, out(&mut r, 99), rel];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, h);
    assert!(!rejects(&segs, &start, None, false, h), "the honest release block must satisfy the constraints (control)");
    let policy = block::policy_slots(&c, &segs, &start, &[]);
    assert_ne!(policy[3], 0, "the reference placement never re-uses a slot freed this block");
    let forged = vec![policy[0], policy[1], policy[2], 0];
    common::assert_rejects!(rejects(&segs, &start, Some(forged), true, h), "a release at a slot consumed this block must be REJECTED (fixed-R fold)");
}
