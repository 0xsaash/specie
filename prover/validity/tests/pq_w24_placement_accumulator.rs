//! Independent negative tests for the block AIR's slot accumulators (explicit placement).
//! The accumulators bind the op word's slot limbs to the Merkle path each segment walks, so the
//! executionRoot a proof attests names the slots the proof walked.
//!
//! Each negative is a fully perm-consistent forgery built through the ForgeLeafSlots seam: the
//! leaf slot the op word commits differs from the slot the path walks, and the public inputs are
//! built from the same forged slots. The digest weld holds, so only the targeted accumulator
//! constraint can reject; every other cell is honest. Cases cover the weld, IDX reset, advance
//! recurrence, final F, hold across commit rows, held limbs, non-slot ops and padding carrying 0,
//! the high-limb twins at depth 30, a delete at slot 2^29, and a forged last segment.
mod common;
use common::constraint_rejects;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{
    self as block, BlockAir, ForgeLeafSlots, Op, Seg, IDXFHI_COL, IDXFLO_COL, IDXHI_COL, IDXLO_COL, SOPW_COL, WIDTH,
};
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, EMISSION_INITIAL, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }
fn cell(t: &mut RowMajorMatrix<F>, r: usize, col: usize) -> &mut F { &mut t.values[r * WIDTH + col] }
fn get(t: &RowMajorMatrix<F>, r: usize, col: usize) -> F { t.values[r * WIDTH + col] }

struct Fx { air: BlockAir, trace: RowMajorMatrix<F>, pis: Vec<F>, slots: Vec<u32>, h: usize, segs: Vec<Seg>, active: Vec<bool> }

fn committed(f: &Fx) -> Vec<u32> {
    f.segs.iter().enumerate().map(|(si, s)| {
        let act = f.active.is_empty() || f.active[si];
        let s_op = matches!(s.op, Op::InputDelete | Op::InputDeleteLock | Op::OutputInsert | Op::MaturedCoinbaseInsert | Op::BridgeRelease(..));
        if act && s_op { f.slots[si] } else { 0 }
    }).collect()
}

fn segs_basic(c: &Consts24, seed: u64) -> (Vec<Seg>, BlockStateTree, usize) {
    let mut r = SmallRng::seed_from_u64(seed);
    let a = Seg { op: Op::InputDelete, amount: 400_000, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: nd12(&mut r), salt: block::standalone_cb_salt(c, 0) },
        a.clone(),
        Seg { op: Op::OutputInsert, amount: 200_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 199_000, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    (segs, BlockStateTree::new(c.clone(), 0), 0)
}

fn build(c: &Consts24, depth: usize, segs: &[Seg], start: &BlockStateTree, active: &[bool], forge: Option<ForgeLeafSlots>) -> Fx {
    let prev = block::set_forge_leaf_slots_for_test(forge);
    let (trace, r_old, r_new) = if active.is_empty() {
        block::build_trace_on(c, depth, EMISSION_INITIAL, segs, start)
    } else {
        block::build_trace_msgs_min_active(c, depth, EMISSION_INITIAL, segs, &[], 0, active)
    };
    let slots = block::last_trace_slots();
    let pis = if active.is_empty() {
        block::public_inputs(c, &r_old, &r_new, EMISSION_INITIAL, segs)
    } else {
        block::public_inputs_msgs_active(c, &r_old, &r_new, EMISSION_INITIAL, segs, &[], active)
    };
    block::set_forge_leaf_slots_for_test(prev);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    Fx { air, trace, pis, slots, h: depth + 2, segs: segs.to_vec(), active: active.to_vec() }
}

fn fixture(depth: usize, forge: impl FnOnce(&Fx) -> Option<ForgeLeafSlots>) -> Fx {
    let c = Consts24::frozen();
    let (mut segs, _, _) = segs_basic(&c, 0xA53_0001);
    let mut start = BlockStateTree::new(c.clone(), depth);
    for k in 0..5u32 { start.insert(commitment_of_12(&c, 1_000 + k as u64, &ZERO12, &ZERO12)); }
    start.insert(commitment_of_12(&c, segs[1].amount, &segs[1].owner, &segs[1].salt));
    start.commit_block();
    let honest = build(&c, depth, &segs, &start, &[], None);
    let f = forge(&honest);
    if f.is_none() { return honest; }
    build(&c, depth, &segs, &start, &[], f)
}
fn rejects(f: &Fx, trace: &RowMajorMatrix<F>, pis: &Vec<F>) -> bool { constraint_rejects(&f.air, trace, pis) }
fn forged(f: &Fx, seg: usize, delta: u32) -> Option<ForgeLeafSlots> {
    let mut leaf = committed(f);
    leaf[seg] += delta;
    Some(ForgeLeafSlots { leaf, row_override: vec![] })
}
fn shift_chain(f: &Fx, t: &mut RowMajorMatrix<F>, seg: usize, from: usize, dlo: u32, dhi: u32) {
    let row0 = seg * f.h;
    for r in from..f.h {
        *cell(t, row0 + r, IDXLO_COL) += F::new(dlo);
        *cell(t, row0 + r, IDXHI_COL) += F::new(dhi);
    }
    *cell(t, row0 + f.h - 1, IDXFLO_COL) += F::new(dlo);
    *cell(t, row0 + f.h - 1, IDXFHI_COL) += F::new(dhi);
}

const SEG: usize = 2;
const D14: usize = 14;
const D30: usize = 30;

#[test]
fn honest_placement_proves_at_both_depths() {
    for depth in [D14, D30] {
        let f = fixture(depth, |_| None);
        assert_eq!(f.slots[1], 5, "the delete walks slot 5 (seeded)");
        assert!(f.slots[SEG] >= 6 && f.slots[3] == f.slots[SEG] + 1, "outputs land at fresh slots {:?}", f.slots);
        common::assert_unprovable!(rejects(&f, &f.trace, &f.pis), "honest trace satisfies every constraint at depth {depth}");
        let sm = SEG * f.h + f.h - 1;
        assert_eq!(get(&f.trace, sm, IDXFLO_COL), F::new(f.slots[SEG] & 0xFFFF), "final helper == the walked slot");
        assert_eq!(get(&f.trace, sm, SOPW_COL), F::new(1), "an active output segment is an S-op");
    }
}

#[test]
fn n1_forged_leaf_slot_is_rejected_by_the_weld() {
    let f = fixture(D14, |h| forged(h, SEG, 3));
    assert_eq!(committed(&f)[0], 0, "the coinbase's committed limb is zero in the forgery too");
    common::assert_rejects!(rejects(&f, &f.trace, &f.pis), "leaf slot ≠ walked slot (output) must be rejected");
    let g = fixture(D14, |h| forged(h, 1, 7));
    common::assert_rejects!(rejects(&g, &g.trace, &g.pis), "leaf slot ≠ walked slot (delete) must be rejected");
}

#[test]
fn n2_reset_is_the_sole_rejector() {
    let f = fixture(D14, |h| forged(h, SEG, 3));
    let mut t = f.trace.clone();
    shift_chain(&f, &mut t, SEG, 0, 3, 0);
    common::assert_rejects!(rejects(&f, &t, &f.pis), "an IDX chain starting at δ must be rejected (reset)");
}

#[test]
fn n3_advance_is_the_sole_rejector() {
    let f = fixture(D14, |h| forged(h, SEG, 3));
    let mut t = f.trace.clone();
    let k = 7;
    assert!(k > 2 && k + 1 < f.h - 1);
    shift_chain(&f, &mut t, SEG, k + 1, 3, 0);
    common::assert_rejects!(rejects(&f, &t, &f.pis), "an IDX jump inside the segment must be rejected (advance)");
}

#[test]
fn n4_final_is_the_sole_rejector() {
    let f = fixture(D14, |h| forged(h, SEG, 3));
    let mut t = f.trace.clone();
    let sm = SEG * f.h + f.h - 1;
    *cell(&mut t, sm, IDXFLO_COL) += F::new(3);
    common::assert_rejects!(rejects(&f, &t, &f.pis), "a final helper off the chain must be rejected (final)");
}

#[test]
fn n5_commit_hold_is_the_sole_rejector() {
    let f = fixture(D14, |h| forged(h, SEG, 3));
    let mut t = f.trace.clone();
    shift_chain(&f, &mut t, SEG, 1, 3, 0);
    common::assert_rejects!(rejects(&f, &t, &f.pis), "an IDX step between the commit rows must be rejected (hold)");
}

#[test]
fn n6_held_limbs_hold_is_the_sole_rejector() {
    let f = fixture(D14, |h| {
        let mut fr = forged(h, SEG, 3).unwrap();
        fr.row_override.push((SEG, D14 + 1, h.slots[SEG]));
        Some(fr)
    });
    let sm = SEG * f.h + f.h - 1;
    assert_eq!(get(&f.trace, sm, block::IDXLO_W_COL), F::new(f.slots[SEG]), "smlast holds the walked slot");
    assert_eq!(get(&f.trace, sm - 1, block::IDXLO_W_COL), F::new(f.slots[SEG] + 3), "the row before holds the forged slot");
    common::assert_rejects!(rejects(&f, &f.trace, &f.pis), "held limbs changing inside the segment must be rejected (hold)");
}

#[test]
fn n7_lock_segment_slot_is_rejected() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xA53_0007);
    let rfee2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: 500_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 500_000 - rfee2 - 300_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: 300_000, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);

    let mut start = BlockStateTree::new(c.clone(), D14);
    start.insert(commitment_of_12(&c, segs[1].amount, &segs[1].owner, &segs[1].salt));
    start.commit_block();
    let honest = build(&c, D14, &segs, &start, &[], None);
    common::assert_unprovable!(rejects(&honest, &honest.trace, &honest.pis), "honest lock block proves");
    let mut leaf = committed(&honest);
    assert_eq!(leaf, vec![0, honest.slots[1], honest.slots[2], 0], "honest committed limbs: coinbase 0, the delete's slot, the output's slot, lock 0");
    leaf[3] = 5;
    let f = build(&c, D14, &segs, &start, &[], Some(ForgeLeafSlots { leaf, row_override: vec![] }));
    common::assert_rejects!(rejects(&f, &f.trace, &f.pis), "a lock op word carrying a slot must be rejected (non-S zero)");
}

#[test]
fn n7_hi_lock_segment_high_slot_is_rejected() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xA53_0007);
    let rfee2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: 500_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 500_000 - rfee2 - 300_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: 300_000, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);

    let mut start = BlockStateTree::new(c.clone(), D14);
    start.insert(commitment_of_12(&c, segs[1].amount, &segs[1].owner, &segs[1].salt));
    start.commit_block();
    let honest = build(&c, D14, &segs, &start, &[], None);
    let mut leaf = committed(&honest);
    assert_eq!(leaf[3], 0, "honest committed lock limbs are zero");
    leaf[3] = 1 << 16;
    let f = build(&c, D14, &segs, &start, &[], Some(ForgeLeafSlots { leaf, row_override: vec![] }));
    common::assert_rejects!(rejects(&f, &f.trace, &f.pis), "a lock op word carrying a HIGH-limb slot must be rejected (non-S zero hi)");
}

#[test]
fn n8_padding_segment_slot_is_rejected() {
    let c = Consts24::frozen();
    let (mut segs, _, _) = segs_basic(&c, 0xA53_0008);
    let mut r = SmallRng::seed_from_u64(0xA53_0009);
    segs.push(Seg { op: Op::InputDelete, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
    segs.push(Seg { op: Op::OutputInsert, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
    let active = vec![true, true, true, true, false, false];
    let start = BlockStateTree::new(c.clone(), D14);
    let honest = build(&c, D14, &segs, &start, &active, None);
    common::assert_unprovable!(rejects(&honest, &honest.trace, &honest.pis), "honest padded block proves");
    let mut leaf = committed(&honest);
    assert_eq!((leaf[0], leaf[4], leaf[5]), (0, 0, 0), "honest committed limbs: coinbase and padding are zero");
    leaf[4] = 9;
    let f = build(&c, D14, &segs, &start, &active, Some(ForgeLeafSlots { leaf, row_override: vec![] }));
    common::assert_rejects!(rejects(&f, &f.trace, &f.pis), "a padding segment carrying a slot must be rejected (padding zero)");
}

#[test]
fn n8_hi_padding_segment_high_slot_is_rejected() {
    let c = Consts24::frozen();
    let (mut segs, _, _) = segs_basic(&c, 0xA53_0008);
    let mut r = SmallRng::seed_from_u64(0xA53_0009);
    segs.push(Seg { op: Op::InputDelete, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
    segs.push(Seg { op: Op::OutputInsert, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
    let active = vec![true, true, true, true, false, false];
    let start = BlockStateTree::new(c.clone(), D14);
    let honest = build(&c, D14, &segs, &start, &active, None);
    let mut leaf = committed(&honest);
    assert_eq!((leaf[4], leaf[5]), (0, 0), "honest committed padding limbs are zero");
    leaf[4] = 1 << 16;
    let f = build(&c, D14, &segs, &start, &active, Some(ForgeLeafSlots { leaf, row_override: vec![] }));
    common::assert_rejects!(rejects(&f, &f.trace, &f.pis), "a padding segment carrying a HIGH-limb slot must be rejected (padding zero hi)");
}

#[test]
fn n9_sopw_definition_is_the_sole_rejector() {
    let f = fixture(D14, |h| forged(h, SEG, 3));
    let mut t = f.trace.clone();
    let sm = SEG * f.h + f.h - 1;
    *cell(&mut t, sm, SOPW_COL) = F::new(0);
    common::assert_rejects!(rejects(&f, &t, &f.pis), "SOPW ≠ ia·(1−scb−scb2−slock−sreg) must be rejected");
}

#[test]
fn hi_limb_weld_reset_advance_final_hold_are_rejected() {
    const DELTA: u32 = 1 << 16;
    let f = fixture(D30, |h| forged(h, SEG, DELTA));
    common::assert_rejects!(rejects(&f, &f.trace, &f.pis), "hi: forged leaf slot (weld)");
    let mut t = f.trace.clone();
    shift_chain(&f, &mut t, SEG, 0, 0, 1);
    common::assert_rejects!(rejects(&f, &t, &f.pis), "hi: chain offset from the first row (reset)");
    let mut t = f.trace.clone();
    shift_chain(&f, &mut t, SEG, 9, 0, 1);
    common::assert_rejects!(rejects(&f, &t, &f.pis), "hi: chain jump at an interior fold row (advance)");
    let mut t = f.trace.clone();
    let sm = SEG * f.h + f.h - 1;
    *cell(&mut t, sm, IDXFHI_COL) += F::new(1);
    common::assert_rejects!(rejects(&f, &t, &f.pis), "hi: final helper off the chain (final)");
    let mut t = f.trace.clone();
    shift_chain(&f, &mut t, SEG, 1, 0, 1);
    common::assert_rejects!(rejects(&f, &t, &f.pis), "hi: step between the commit rows (hold)");
    let g = fixture(D30, |h| {
        let mut fr = forged(h, SEG, DELTA).unwrap();
        fr.row_override.push((SEG, D30 + 1, h.slots[SEG]));
        Some(fr)
    });
    common::assert_rejects!(rejects(&g, &g.trace, &g.pis), "hi: held limbs changing inside the segment (hold W)");
}

#[test]
fn bit29_delete_honest_proves_and_forged_rejects() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xA53_0029);
    let a = Seg { op: Op::InputDelete, amount: 400_000, owner: nd12(&mut r), salt: nd12(&mut r) };
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        a.clone(),
        Seg { op: Op::OutputInsert, amount: 399_000, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let mut start = BlockStateTree::new(c.clone(), 30);
    start.insert_at(1 << 29, commitment_of_12(&c, a.amount, &a.owner, &a.salt));
    start.commit_block();
    let honest = build(&c, 30, &segs, &start, &[], None);
    assert_eq!(honest.slots[1], 1 << 29, "the delete walks slot 2^29");
    common::assert_unprovable!(rejects(&honest, &honest.trace, &honest.pis), "honest bit-29 block proves");
    let mut leaf = committed(&honest);
    leaf[1] = 0;
    let f = build(&c, 30, &segs, &start, &[], Some(ForgeLeafSlots { leaf, row_override: vec![] }));
    common::assert_rejects!(rejects(&f, &f.trace, &f.pis), "leaf slot 0 for a path walking 2^29 must be rejected");
}

#[test]
fn forged_final_segment_without_padding_rows_is_rejected() {
    let f = fixture(D14, |_| None);
    assert_eq!(f.trace.height(), 4 * f.h, "no padding rows: 4 segments × 16 rows = 64");
    let g = fixture(D14, |h| forged(h, 3, 2));
    common::assert_rejects!(rejects(&g, &g.trace, &g.pis), "forged leaf slot on the trace's final segment must be rejected");
}
