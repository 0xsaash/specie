//! Tests the derived binding of extra-fold (SLF) rows in the block_tx24 AIR.
//!
//! SLF = HOST*(P2 + (P3 + P4)*(1 - SRGTX)), where HOST is a per-segment witness pinned on the segment's
//! last row to next.SLOCKW + next.SREGW and zero on the trace's last row. A lock tx's host (the segment
//! before its BridgeLock) folds on rows 2, 3, 4 (mint, chain_id, lock_word); a register tx's host (its
//! output) folds on row 2 (chain_id); nothing else folds. The order and identity of the folded words
//! are bound by the LKD = LK2D weld.
//!
//! Each honest block satisfies every constraint; each adversarial surgery (moved, added, removed,
//! duplicated, reordered or transferred folds; forged or moved host flags; padding-tail host or fold)
//! must be rejected by native constraint evaluation (`check_constraints`), not by a STARK proof.

mod common;

use p3_field::AbstractField;
use p3_matrix::Matrix as _;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg, CPERM_COL, HOSTW_COL, SLF_COL, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, WIRE_FIXED, WIRE_LOCK_EXTRA, WIRE_PER_INPUT};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF)) }

struct Blk { air: BlockAir, trace: p3_matrix::dense::RowMajorMatrix<F>, pis: Vec<F>, segs: Vec<Seg>, h: usize, depth: usize, msgs: Vec<Word12> }

fn build(c: &Consts24, depth: usize, mut segs: Vec<Seg>, txfe: Vec<(u64, u64)>) -> Blk {
    let emission = 50u64;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let seeds = block::block_tx_dig_seeds(c, &segs, &txfe);
    let msgs: Vec<Word12> = seeds.iter().map(|s| tx_message(c, s)).collect();
    let (trace, r_old, r_new) = block::build_trace_expiry(c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(c, &r_old, &r_new, emission, &segs, &msgs);
    Blk { air, trace, pis, segs, h: depth + 2, depth, msgs }
}

fn lock_block(c: &Consts24, r: &mut SmallRng) -> Blk {
    let (a_in, a_lock) = (500_000u64, 25_000u64);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(r), salt: standalone_cb_salt(c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(r), salt: nd12(r) },
    ];
    build(c, 30, segs, vec![(rfee + 1_000, 1_000_000)])
}


fn register_block(c: &Consts24, r: &mut SmallRng) -> Blk {
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in = reg_fee + rfee + 500_000;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(r), salt: standalone_cb_salt(c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::OutputInsert, amount: a_in - reg_fee - rfee, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::BridgeRegister, amount: 0, owner: nd12(r), salt: ZERO12 },
    ];
    build(c, 30, segs, vec![(rfee + 1_000, 1_000_000)])
}

fn v1_then_lock_block(c: &Consts24, r: &mut SmallRng) -> Blk {
    let (a_in, a_lock) = (500_000u64, 25_000u64);
    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let rfee2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(r), salt: standalone_cb_salt(c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee1, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee2 - a_lock, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(r), salt: nd12(r) },
    ];
    build(c, 30, segs, vec![(rfee1 + 1_000, 1_000_000), (rfee2 + 1_000, 1_000_000)])
}

fn padded_lock_block(c: &Consts24, r: &mut SmallRng) -> Blk {
    let (a_in, a_lock) = (500_000u64, 25_000u64);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(r), salt: standalone_cb_salt(c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(r), salt: nd12(r) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: nd12(r), salt: nd12(r) },
    ];
    build(c, 30, segs, vec![(rfee + 1_000, 1_000_000)])
}

fn slf_rows(b: &Blk, seg: usize) -> Vec<usize> {
    (0..b.h).map(|k| seg * b.h + k).filter(|&row| b.trace.values[row * WIDTH + SLF_COL] == F::one()).collect()
}
fn word_at(v: &[F], row: usize) -> Word12 { core::array::from_fn(|i| v[row * WIDTH + CPERM_COL + i]) }
fn put_word(v: &mut [F], row: usize, w: &Word12) { for i in 0..12 { v[row * WIDTH + CPERM_COL + i] = w[i]; } }

fn verdict(b: &Blk, name: &str, surgery: &dyn Fn(&mut [F], &Blk)) -> common::Outcome {
    let c = Consts24::frozen();
    let mut t = b.trace.clone();
    let v = t.values.as_mut_slice();
    surgery(v, b);
    block::refold_tx_side_lock_digest_for_test(v);
    let new_msg = block::refold_dig_and_lane_for_test(&c, v, b.depth, b.segs.len());
    let mut msgs = b.msgs.clone();
    msgs[0] = new_msg;
    let r_old: Word12 = core::array::from_fn(|i| b.pis[i]);
    let r_new: Word12 = core::array::from_fn(|i| b.pis[12 + i]);
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, 50, &b.segs, &msgs);
    let o = common::constraint_outcome(&b.air, &t, &pis);
    eprintln!("SLF binding [{name}]: verdict = {} {:?}", o.tag(), o);
    o
}

#[test]
fn honest_controls_prove() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x5E9_B00);
    for (name, b) in [("lock 1-out", lock_block(&c, &mut r)), ("register", register_block(&c, &mut r)), ("v1 then lock", v1_then_lock_block(&c, &mut r)), ("padded lock", padded_lock_block(&c, &mut r))] {
        common::assert_proves(&format!("control: the honest {name} block holds every constraint"), common::constraint_outcome(&b.air, &b.trace, &b.pis));
        let hosts: Vec<usize> = (0..b.segs.len()).filter(|&s| b.trace.values[s * b.h * WIDTH + HOSTW_COL] == F::one()).collect();
        eprintln!("{name}: host segments {hosts:?}, SLF rows {:?}", hosts.iter().map(|&s| slf_rows(&b, s)).collect::<Vec<_>>());
    }
}

#[test]
fn lock_fold_moved_within_host_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B01));
    let rows = slf_rows(&b, 2);
    assert_eq!(rows, vec![2 * b.h + 2, 2 * b.h + 3, 2 * b.h + 4]);
    let o = verdict(&b, "move: lock_word fold row 4 -> row 5 of the same host", &|v, b| {
        let (from, to) = (2 * b.h + 4, 2 * b.h + 5);
        let w = word_at(v, from);
        v[from * WIDTH + SLF_COL] = F::zero(); v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &w);
    });
    common::assert_constraint_rejected("a lock fold on a non-position row of its own host must be rejected (SLF = HOST·position)", o);
}

#[test]
fn lock_fold_moved_to_pre_reset_row_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B02));
    let o = verdict(&b, "move: mint fold -> coinbase row 2 (before the tx's reset)", &|v, b| {
        let from = 2 * b.h + 2; let w = word_at(v, from);
        v[from * WIDTH + SLF_COL] = F::zero(); v[2 * WIDTH + SLF_COL] = F::one(); put_word(v, 2, &w);
    });
    common::assert_constraint_rejected("a fold on a pre-reset (coinbase) row must be rejected: the coinbase is no host", o);
}

#[test]
fn lock_fold_added_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B03));
    let extra = nd12(&mut SmallRng::seed_from_u64(7));
    let o = verdict(&b, "add: a 4th fold on host row 5", &|v, b| { let to = 2 * b.h + 5; v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &extra); });
    common::assert_constraint_rejected("a 4th extra fold must be rejected", o);
}

#[test]
fn lock_fold_removed_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B04));
    let o = verdict(&b, "remove: the chain_id fold (host row 3)", &|v, b| { v[(2 * b.h + 3) * WIDTH + SLF_COL] = F::zero(); });
    common::assert_constraint_rejected("a missing extra fold must be rejected (the host's row 3 MUST fold)", o);
}

#[test]
fn lock_fold_duplicated_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B05));
    let o = verdict(&b, "duplicate: the lock_word fold repeated on host row 5", &|v, b| { let w = word_at(v, 2 * b.h + 4); let to = 2 * b.h + 5; v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &w); });
    common::assert_constraint_rejected("a duplicated extra fold must be rejected", o);
}

#[test]
fn lock_folds_reordered_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B06));
    let o = verdict(&b, "reorder: mint and chain_id words swapped in place (rows 2 <-> 3)", &|v, b| {
        let (r2, r3) = (2 * b.h + 2, 2 * b.h + 3); let (w2, w3) = (word_at(v, r2), word_at(v, r3)); put_word(v, r2, &w3); put_word(v, r3, &w2);
    });
    common::assert_constraint_rejected("reordered lock words must be rejected (LKD = LK2D is order-sensitive)", o);
}

#[test]
fn lock_folds_transferred_to_another_tx_is_rejected() {
    let c = Consts24::frozen();
    let b = v1_then_lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B07));
    assert_eq!(slf_rows(&b, 2), Vec::<usize>::new()); assert_eq!(slf_rows(&b, 4).len(), 3);
    let o = verdict(&b, "transfer: the lock tx's three folds moved onto the PRECEDING v1 tx's output (rows 2..4, HOST left as generated)", &|v, b| {
        for k in 2..=4 { let (from, to) = (4 * b.h + k, 2 * b.h + k); let w = word_at(v, from); v[from * WIDTH + SLF_COL] = F::zero(); v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &w); }
    });
    common::assert_constraint_rejected("lock words folded by another tx must be rejected", o);
    let o2 = verdict(&b, "transfer + forged HOST on the v1 output, un-flagged on the real host", &|v, b| {
        for k in 2..=4 { let (from, to) = (4 * b.h + k, 2 * b.h + k); let w = word_at(v, from); v[from * WIDTH + SLF_COL] = F::zero(); v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &w); }
        for k in 0..b.h { v[(2 * b.h + k) * WIDTH + HOSTW_COL] = F::one(); v[(4 * b.h + k) * WIDTH + HOSTW_COL] = F::zero(); }
    });
    common::assert_constraint_rejected("a host flag transferred with the folds must be rejected (the v1 output's successor is not a bridge segment)", o2);
}

#[test]
fn forged_host_without_folds_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B08));
    let o = verdict(&b, "forge: HOST = 1 on the delete segment (no folds there)", &|v, b| { for k in 0..b.h { v[(b.h + k) * WIDTH + HOSTW_COL] = F::one(); } });
    common::assert_constraint_rejected("a segment flagged host that is not followed by a bridge segment must be rejected", o);
}

#[test]
fn real_host_unflagged_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B09));
    let o = verdict(&b, "forge: HOST = 0 on the real host (folds kept)", &|v, b| { for k in 0..b.h { v[(2 * b.h + k) * WIDTH + HOSTW_COL] = F::zero(); } });
    common::assert_constraint_rejected("the real host un-flagged must be rejected (its last row precedes the lock)", o);
}

#[test]
fn padding_tail_host_flag_is_rejected() {
    let c = Consts24::frozen();
    let b = padded_lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B0A));
    assert!(b.trace.height() > b.segs.len() * b.h, "the production shape pads");
    let o = verdict(&b, "padding tail: HOST = 1 on every padding row", &|v, b| { for row in (b.segs.len() * b.h)..(v.len() / WIDTH) { v[row * WIDTH + HOSTW_COL] = F::one(); } });
    common::assert_constraint_rejected("a padding-tail host must be rejected (the last-row pin grounds the tail's HOST)", o);
}

#[test]
fn padding_tail_fold_is_rejected() {
    let c = Consts24::frozen();
    let b = padded_lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B0A));
    let o = verdict(&b, "padding tail: HOST = 1 + a fold on the first padding segment's row 2", &|v, b| {
        let base = b.segs.len() * b.h; for row in base..(v.len() / WIDTH) { v[row * WIDTH + HOSTW_COL] = F::one(); }
        v[(base + 2) * WIDTH + SLF_COL] = F::one(); let w = word_at(v, 2 * b.h + 2); put_word(v, base + 2, &w);
    });
    common::assert_constraint_rejected("a padding-tail fold must be rejected", o);
}

#[test]
fn host_moved_to_delete_with_folds_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B0D));
    let o = verdict(&b, "host + folds moved from the output (seg 2) onto the delete (seg 1)", &|v, b| {
        for k in 2..=4 { let (from, to) = (2 * b.h + k, b.h + k); let w = word_at(v, from); v[from * WIDTH + SLF_COL] = F::zero(); v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &w); }
        for k in 0..b.h { v[(b.h + k) * WIDTH + HOSTW_COL] = F::one(); v[(2 * b.h + k) * WIDTH + HOSTW_COL] = F::zero(); }
    });
    common::assert_constraint_rejected("a host that does not precede the bridge segment must be rejected", o);
}

#[test]
fn host_flag_on_part_of_a_segment_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B0E));
    let o = verdict(&b, "host flag + folds on the delete's rows 2..4 only; the output's flag cleared on rows 2..4 only", &|v, b| {
        for k in 2..=4 { let (from, to) = (2 * b.h + k, b.h + k); let w = word_at(v, from); v[from * WIDTH + SLF_COL] = F::zero(); v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &w);
            v[to * WIDTH + HOSTW_COL] = F::one(); v[from * WIDTH + HOSTW_COL] = F::zero(); }
    });
    common::assert_constraint_rejected("a host flag that is not constant across its segment must be rejected", o);
}

#[test]
fn lock_folds_moved_onto_the_lock_segment_is_rejected() {
    let c = Consts24::frozen();
    let b = lock_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B0B));
    assert_eq!(slf_rows(&b, 2), vec![2 * b.h + 2, 2 * b.h + 3, 2 * b.h + 4], "the lock tx's host is its output");
    let o = verdict(&b, "lock: the three folds moved from the output (host) onto the lock segment's rows 2..4", &|v, b| {
        for k in 2..=4 { let (from, to) = (2 * b.h + k, 3 * b.h + k); let w = word_at(v, from); v[from * WIDTH + SLF_COL] = F::zero(); v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &w); }
    });
    common::assert_constraint_rejected("folds on the lock segment itself must be rejected (the lock is no host)", o);
}

#[test]
fn register_fold_moved_or_added_is_rejected() {
    let c = Consts24::frozen();
    let b = register_block(&c, &mut SmallRng::seed_from_u64(0x5E9_B0C));
    assert_eq!(slf_rows(&b, 2), vec![2 * b.h + 2], "the register's host folds once, on row 2");
    let o = verdict(&b, "register: the chain_id fold moved row 2 -> row 3", &|v, b| { let (from, to) = (2 * b.h + 2, 2 * b.h + 3); let w = word_at(v, from); v[from * WIDTH + SLF_COL] = F::zero(); v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &w); });
    common::assert_constraint_rejected("a register fold off row 2 must be rejected (a register host folds ONLY on row 2)", o);
    let extra = nd12(&mut SmallRng::seed_from_u64(9));
    let o2 = verdict(&b, "register: a 2nd fold added on row 3", &|v, b| { let to = 2 * b.h + 3; v[to * WIDTH + SLF_COL] = F::one(); put_word(v, to, &extra); });
    common::assert_constraint_rejected("a 2nd register fold must be rejected", o2);
}
