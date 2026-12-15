#![recursion_limit = "512"]
//! Adversarial tests of the block AIR's security-fee and release-fee constraints.
//! Each test supplies a witness a malicious prover could try, and checks the constraints refuse it:
//!   - the security-fee accumulator needs an initial value, or a constant offset inflates the coinbase;
//!   - the release-height slack must not reach p-1, or a release is admitted a block early;
//!   - the coinbase carry is sized for the block-wide transaction bound, not the per-transaction cap.
//! Further tests cover floor rounding of the derived fee, its epoch-dependent rate, wide input sums,
//! the release fee paid to the producer, and the coinbase identity over split outputs.
//! Verdicts use `common::constraint_outcome`, which separates a constraint rejection from any other
//! panic. These are native row-by-row constraint checks (no FRI), not proofs. Run with `--release`.

use p3_field::{AbstractField, PrimeField32};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS};
mod common;

const P: u64 = 2_130_706_433;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

/// Builds a coinbase plus n spends at height 0 and returns whether all constraints hold.
fn block_outcome(n: usize, a_in: u64, cb_extra: i64, depth: usize,
                 patch: impl Fn(&mut Vec<F>, usize)) -> common::Outcome {
    block_outcome_at(0, n, a_in, sec_fee(0, a_in), cb_extra, depth, patch)
}

/// Like block_outcome with explicit height and the per-transaction security fee the fixture pays.
fn block_outcome_at(height: u64, n: usize, a_in: u64, sec: u64, cb_extra: i64, depth: usize,
                    patch: impl Fn(&mut Vec<F>, usize)) -> common::Outcome {
    let c = Consts24::frozen();
    let emission = specie_prover::state_machine::emission(height);
    let mut r = SmallRng::seed_from_u64(0x4D4 ^ n as u64 ^ a_in ^ height);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut tree = BlockStateTree::new(c.clone(), depth);
    let mut segs: Vec<Seg> = Vec::new();
    let cb_amt = (emission as i64 + (n as i64) * sec as i64 + cb_extra) as u64;
    segs.push(Seg { op: Op::CoinbaseInsert, amount: cb_amt, owner: nd12(&mut r),
                    salt: coinbase_salt_12(&c, height, 0) });
    for _ in 0..n {
        let (ow, sa) = (nd12(&mut r), nd12(&mut r));
        tree.insert(commitment_of_12(&c, a_in, &ow, &sa));
        segs.push(Seg { op: Op::InputDelete, amount: a_in, owner: ow, salt: sa });
        segs.push(Seg { op: Op::OutputInsert, amount: a_in - rfee - sec,
                        owner: nd12(&mut r), salt: nd12(&mut r) });
    }
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (mut trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, height);
    patch(&mut trace.values, block::WIDTH);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops,
                         economics: true, derive_emission: false, height };
    let mut pis = block::public_inputs_fee(&c, &r_old, &r_new, emission, BASE_FEE_GENESIS, &segs);
    pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn asec_constant_offset_cannot_buy_coinbase_overpayment() {
    let a_in = 50_000_000u64;
    common::assert_proves("control: the honest single-tx block",
                          block_outcome(1, a_in, 0, 14, |_, _| {}));
    common::assert_constraint_rejected("a coinbase paying one unit over emission + Σsec",
                                       block_outcome(1, a_in, 1, 14, |_, _| {}));
    common::assert_constraint_rejected(
        "ASEC offset by a constant to buy the over-payment (the first-row anchor refuses it; the two \
         recurrences alone are satisfied by ANY offset)",
        block_outcome(1, a_in, 1, 14, |v, w| {
            for row in 0..(v.len() / w) { v[row * w + block::ASEC_COL] += F::one(); }
        }));
    common::assert_constraint_rejected(
        "the same offset on ASEC's HIGH limb, which buys 2^16 units at a time",
        block_outcome(1, a_in, 65_536, 14, |v, w| {
            for row in 0..(v.len() / w) { v[row * w + block::ASEC_COL + 1] += F::one(); }
        }));
}

#[test]
fn forged_slack_cannot_admit_an_early_release() {
    use specie_prover::hash::bridge_derived_salt_12;
    use specie_prover::state_machine::AGG_LAG;
    let c = Consts24::frozen();
    let depth = 14usize;
    let run = |height: u64, forge_slack: Option<u64>| -> common::Outcome {
        let mut r = SmallRng::seed_from_u64(0xA24F ^ height);
        let nf: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let a_in = 50_000_000u64;
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
        let sec = sec_fee(height, a_in);
        let mut tree = BlockStateTree::new(c.clone(), depth);
        let (ow, sa) = (nd12(&mut r), nd12(&mut r));
        tree.insert(commitment_of_12(&c, a_in, &ow, &sa));
        let rel_gross = 25_000u64;
        let rel_fee = specie_prover::state_machine::release_fee(height, rel_gross);
        let segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: 50 + sec + rel_fee,
                  owner: nd12(&mut r), salt: coinbase_salt_12(&c, height, 0) },
            Seg { op: Op::InputDelete, amount: a_in, owner: ow, salt: sa },
            Seg { op: Op::OutputInsert, amount: a_in - rfee - sec, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg::bridge_release(&c, nf, rel_gross, height, nd12(&mut r)),
        ];
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let (mut trace, r_old, r_new) = block::build_trace_on_height(&c, depth, 50, &segs, &tree, height);
        if let Some(d) = forge_slack {
            let w = block::WIDTH;
            for row in 0..(trace.values.len() / w) {
                for i in 0..29 {
                    trace.values[row * w + block::RLHD2_COL + i] = F::from_bool((d >> i) & 1 == 1);
                }
            }
        }
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops,
                             economics: true, derive_emission: false, height };
        let mut pis = block::public_inputs_fee(&c, &r_old, &r_new, 50, BASE_FEE_GENESIS, &segs);
        pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
        pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
        common::constraint_outcome(&air, &trace, &pis)
    };
    common::assert_proves("control: a release at AGG_LAG+1", run(AGG_LAG + 1, None));
    common::assert_constraint_rejected("a release at h == AGG_LAG", run(AGG_LAG, None));
    common::assert_constraint_rejected("an early release with the slack FORGED to its maximum",
                                       run(AGG_LAG, Some((1u64 << 29) - 1)));
    common::assert_constraint_rejected(
        "an early release with the slack forged to the low 29 bits of p − 1 (the witness a 32-bit slack accepted)",
        run(AGG_LAG, Some((P - 1) & ((1u64 << 29) - 1))));
}

#[test]
fn ramp_slack_cannot_wrap_the_field() {
    assert!(P - 1 >= (1u64 << 29), "p − 1 must NOT be representable in the slack's 29 bits");
    assert!(P - 1 < (1u64 << 32), "…but it IS representable in 32, which is why 32 was the hole");
    let worst = (1u64 << 29) + 7;
    assert!(worst < P, "with 29 bits the identity's magnitude stays under p, so field-zero is integer-zero");
}

#[test]
fn many_transaction_block_has_a_representable_coinbase_carry() {
    let a_in = 65_535u64 * 2_500;
    assert_eq!(sec_fee(0, a_in), 65_535, "the fixture must pay the maximum low-limb contribution");
    common::assert_proves(
        "a 129-transaction block (CONSTRAINT check, not a proof — no FRI is run here)",
        block_outcome(129, a_in, 0, 14, |_, _| {}));
}


/// Builds a block with spends and bridge releases, with the coinbase perturbed by cb_extra.
fn release_fee_outcome(n_tx: usize, n_rel: usize, cb_extra: i64) -> common::Outcome {
    use specie_prover::state_machine::release_fee;
    let c = Consts24::frozen();
    let (depth, height, emission) = (14usize, specie_prover::state_machine::AGG_LAG + 1, 50u64);
    let mut r = SmallRng::seed_from_u64(0xB7 ^ (n_tx as u64) ^ ((n_rel as u64) << 8));
    let a_in = 50_000_000u64;
    let rel_gross = 25_000u64;
    let rel_f = release_fee(height, rel_gross);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let sec = sec_fee(height, a_in);
    let mut tree = BlockStateTree::new(c.clone(), depth);
    let cb = (emission as i64 + (n_tx as i64) * sec as i64
              + (n_rel as i64) * rel_f as i64 + cb_extra) as u64;
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: cb, owner: nd12(&mut r),
                              salt: coinbase_salt_12(&c, height, 0) }];
    for _ in 0..n_tx {
        let (ow, sa) = (nd12(&mut r), nd12(&mut r));
        tree.insert(commitment_of_12(&c, a_in, &ow, &sa));
        segs.push(Seg { op: Op::InputDelete, amount: a_in, owner: ow, salt: sa });
        segs.push(Seg { op: Op::OutputInsert, amount: a_in - rfee - sec,
                        owner: nd12(&mut r), salt: nd12(&mut r) });
    }
    for _ in 0..n_rel {
        let nf: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        segs.push(Seg::bridge_release(&c, nf, rel_gross, height, nd12(&mut r)));
    }
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, height);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops,
                         economics: true, derive_emission: false, height };
    let mut pis = block::public_inputs_fee(&c, &r_old, &r_new, emission, BASE_FEE_GENESIS, &segs);
    pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn release_fee_is_paid_to_the_producer_and_cannot_be_overclaimed() {
    use specie_prover::state_machine::{release_fee, AGG_LAG};
    let f = release_fee(AGG_LAG + 1, 25_000) as i64;
    common::assert_proves("a release-bearing block paying emission + release_fee", release_fee_outcome(0, 1, 0));
    common::assert_constraint_rejected("a release whose fee the coinbase OMITS", release_fee_outcome(0, 1, -f));
    common::assert_constraint_rejected("one release's fee paid TWICE", release_fee_outcome(0, 1, f));
    common::assert_constraint_rejected("a release fee claimed with NO release present", release_fee_outcome(0, 0, f));
    common::assert_proves("three releases, three fees", release_fee_outcome(0, 3, 0));
    common::assert_constraint_rejected("three releases paid as two", release_fee_outcome(0, 3, -f));
    common::assert_proves("a MIXED block: one spend and one release, both components",
                          release_fee_outcome(1, 1, 0));
    common::assert_constraint_rejected("the mixed block with the release fee dropped",
                                       release_fee_outcome(1, 1, -f));
    common::assert_constraint_rejected("the mixed block with the SECURITY fee dropped",
                                       release_fee_outcome(1, 1, -(sec_fee(0, 50_000_000) as i64)));
}


/// Row index of the last transaction's output end, where the fee gate fires.
fn tx_end_row(n: usize, depth: usize) -> usize { (2 * n) * (depth + 2) + (depth + 1) }

#[test]
fn security_fee_rounds_down_and_rounding_up_is_refused() {
    for (a_in, want) in [(2_500_000u64, 1_000u64), (2_502_499u64, 1_000u64), (2_502_500u64, 1_001u64)] {
        assert_eq!(sec_fee(0, a_in), want, "the schedule's floor division at {a_in}");
        common::assert_proves(
            "a block paying exactly ⌊4·Σin/10^4⌋",
            block_outcome_at(0, 1, a_in, want, 0, 14, |_, _| {}));
    }
    assert_eq!(sec_fee(0, 2_502_500) - sec_fee(0, 2_502_499), 1, "the fixture must straddle a step");
    let a_in = 2_502_499u64;
    let up = sec_fee(0, a_in) + 1;
    common::assert_rejected_at(
        "a prover rounding its own security fee UP by one unit (range bits kept consistent)",
        block_outcome_at(0, 1, a_in, up, 0, 14, |v, w| {
            for row in 0..(v.len() / w) {
                let b = row * w;
                let lo = v[b + block::SEC_LO_COL].as_canonical_u32() as u64;
                if lo == 0 { continue; }
                put16(v, b + block::SECBITS_COL, lo + 1);
                v[b + block::SEC_LO_COL] = F::from_canonical_u64(lo + 1);
            }
        }),
        tx_end_row(1, 14),
        common::minus(1));
}

#[test]
fn the_security_fee_rate_follows_the_epoch_boundary() {
    use specie_prover::state_machine::{sec_fee_bps, HALVING_INTERVAL};
    let (last6, first7) = (7 * HALVING_INTERVAL - 1, 7 * HALVING_INTERVAL);
    assert_eq!((sec_fee_bps(last6), sec_fee_bps(first7)), (4, 12), "the boundary the schedule declares");
    let a_in = 50_000_000u64;
    let (s6, s7) = (sec_fee(last6, a_in), sec_fee(first7, a_in));
    assert_eq!((s6, s7), (20_000, 60_000), "the two rates on this input, stated before the run");
    common::assert_proves("the last block of epoch 6, paying 4 bps",
                          block_outcome_at(last6, 1, a_in, s6, 0, 14, |_, _| {}));
    common::assert_proves("the first block of epoch 7, paying 12 bps",
                          block_outcome_at(first7, 1, a_in, s7, 0, 14, |_, _| {}));
    common::assert_constraint_rejected(
        "epoch 7 charged at epoch 6's rate — the circuit derives 12 bps from the height, so the block \
         under-pays and cannot balance",
        block_outcome_at(first7, 1, a_in, s6, 0, 14, |_, _| {}));
    common::assert_constraint_rejected(
        "epoch 6 charged at epoch 7's rate — over-paying is refused by the same identity",
        block_outcome_at(last6, 1, a_in, s7, 0, 14, |_, _| {}));
}

#[test]
fn wide_input_sums_derive_the_fee_through_the_high_limb() {
    use specie_prover::state_machine::MAX_INPUTS;
    let a_each = 134_217_727u64;
    let sin = a_each * MAX_INPUTS as u64;
    assert!(sin < (1u64 << 32), "Σin must stay inside the per-transaction 32-bit amount cap");
    let sec = sec_fee(0, sin);
    assert_eq!(sec, 1_717_986, "the derived fee on a cap-filling Σin, stated before the run");
    assert!(sec >> 16 != 0, "the fixture must reach SEC's HIGH limb — else the wide path is untested");
    common::assert_proves("a 32-input transaction whose Σin fills the amount cap",
                          wide_tx_outcome(MAX_INPUTS, a_each, sec, |_, _| {}));
    common::assert_constraint_rejected(
        "a prover shaving 2^16 off the DERIVED fee (its range bits kept consistent) — conservation is \
         short by one in the high limb",
        wide_tx_outcome(MAX_INPUTS, a_each, sec, |v, w| {
            for row in 0..(v.len() / w) {
                let b = row * w;
                let hi = v[b + block::SEC_HI_COL].as_canonical_u32() as u64;
                if hi == 0 { continue; }
                put16(v, b + block::SECBITS_COL + 16, hi - 1);
                v[b + block::SEC_HI_COL] = F::from_canonical_u64(hi - 1);
            }
        }));
}

#[test]
fn the_coinbase_takes_the_reward_once_however_it_is_split() {
    let a_in = 50_000_000u64;
    let sec = sec_fee(0, a_in);
    common::assert_proves("control: one coinbase output taking emission + Σsec",
                          block_outcome_at(0, 1, a_in, sec, 0, 14, |_, _| {}));
    common::assert_constraint_rejected("a coinbase UNDER-paying by one unit",
                                       block_outcome_at(0, 1, a_in, sec, -1, 14, |_, _| {}));
    common::assert_constraint_rejected("a coinbase OVER-paying by one unit",
                                       block_outcome_at(0, 1, a_in, sec, 1, 14, |_, _| {}));
    let emission = specie_prover::state_machine::emission(0);
    let total = emission + sec;
    common::assert_proves("the same reward SPLIT across two coinbase outputs",
                          two_cb_outcome(a_in, sec, total / 3, total - total / 3));
    common::assert_constraint_rejected(
        "two coinbase outputs EACH taking the whole emission + Σsec — the identity is over their sum, \
         so a per-output check would have admitted this",
        two_cb_outcome(a_in, sec, total, total));
}

/// Writes the low 16 bits of val as boolean columns starting at base.
fn put16(v: &mut [F], base: usize, val: u64) {
    for k in 0..16 { v[base + k] = F::from_canonical_u64((val >> k) & 1); }
}

fn wide_tx_outcome(n_in: usize, a_each: u64, sec: u64, patch: impl Fn(&mut Vec<F>, usize)) -> common::Outcome {
    let c = Consts24::frozen();
    let (depth, height) = (14usize, 0u64);
    let emission = specie_prover::state_machine::emission(height);
    let mut r = SmallRng::seed_from_u64(0x_B16_5EC ^ n_in as u64 ^ a_each);
    let sin = a_each * n_in as u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, n_in, 1));
    let mut tree = BlockStateTree::new(c.clone(), depth);
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r),
                              salt: coinbase_salt_12(&c, height, 0) }];
    for _ in 0..n_in {
        let (ow, sa) = (nd12(&mut r), nd12(&mut r));
        tree.insert(commitment_of_12(&c, a_each, &ow, &sa));
        segs.push(Seg { op: Op::InputDelete, amount: a_each, owner: ow, salt: sa });
    }
    segs.push(Seg { op: Op::OutputInsert, amount: sin - rfee - sec, owner: nd12(&mut r), salt: nd12(&mut r) });
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (mut trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, height);
    patch(&mut trace.values, block::WIDTH);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops,
                         economics: true, derive_emission: false, height };
    let mut pis = block::public_inputs_fee(&c, &r_old, &r_new, emission, BASE_FEE_GENESIS, &segs);
    pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    common::constraint_outcome(&air, &trace, &pis)
}

fn two_cb_outcome(a_in: u64, sec: u64, cb0: u64, cb1: u64) -> common::Outcome {
    let c = Consts24::frozen();
    let (depth, height) = (14usize, 0u64);
    let emission = specie_prover::state_machine::emission(height);
    let mut r = SmallRng::seed_from_u64(0x2CB ^ cb0 ^ cb1);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut tree = BlockStateTree::new(c.clone(), depth);
    let (ow, sa) = (nd12(&mut r), nd12(&mut r));
    tree.insert(commitment_of_12(&c, a_in, &ow, &sa));
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: cb0, owner: nd12(&mut r), salt: coinbase_salt_12(&c, height, 0) },
        Seg { op: Op::CoinbaseInsert, amount: cb1, owner: nd12(&mut r), salt: coinbase_salt_12(&c, height, 1) },
        Seg { op: Op::InputDelete, amount: a_in, owner: ow, salt: sa },
        Seg { op: Op::OutputInsert, amount: a_in - rfee - sec, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let ops: Vec<Op> = segs.iter().enumerate()
        .map(|(i, sg)| if i == 1 { Op::OutputInsert } else { sg.op }).collect();
    let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, height);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops,
                         economics: true, derive_emission: false, height };
    let mut pis = block::public_inputs_fee(&c, &r_old, &r_new, emission, BASE_FEE_GENESIS, &segs);
    pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn the_division_carry_reaches_minus_9999_at_19_bps() {
    use specie_prover::state_machine::{sec_fee_bps, HALVING_INTERVAL};
    use std::cell::RefCell;
    let height = 10 * HALVING_INTERVAL;
    let a_in = 551_878_656u64;
    assert_eq!(sec_fee_bps(height), 19, "epoch 10's rate");
    assert_eq!(a_in >> 16, 8421, "IAMT_hi");
    assert_eq!(a_in & 0xFFFF, 0, "IAMT_lo — the extreme needs the low limb empty");
    let sec = sec_fee(height, a_in);
    assert_eq!((sec, sec >> 16, sec & 0xFFFF), (1_048_569, 15, 65_529), "the derived fee and its limbs");
    let want_c: i64 = 15 * 10_000 - 19 * 8421;
    assert_eq!(want_c, -9_999);
    assert!(want_c > -10_000, "c = −10_000 is unreachable: SEC_LO·10^4 + R < 10_000·2^16");

    let seen: RefCell<Option<u64>> = RefCell::new(None);
    let o = block_outcome_at(height, 1, a_in, sec, 0, 14, |v, _w| {
        let row = block::economics_row_for_test(v, tx_end_row(1, 14));
        let secc = row.iter().find(|(n, _)| *n == "rc15(SECC)").expect("SECC in the dump").1;
        *seen.borrow_mut() = Some(secc);
    });
    common::assert_proves("the 19 bps block whose division carry is −9999", o);
    let secc = seen.borrow().expect("the patch ran");
    assert_eq!(secc as i64 - (1 << 14), want_c,
               "the TRACE's own carry must be the −9999 the schedule forces (SECC is stored shifted by 2^14)");
}

#[test]
fn the_terminal_era_slot_and_its_padding_tail_slack() {
    use specie_prover::state_machine::{emission, sec_fee_bps, HALVING_INTERVAL, SEC_FEE_BPS_MAX};
    let t0 = 27 * HALVING_INTERVAL;
    let last26 = t0 - 1;
    assert_eq!((sec_fee_bps(last26), sec_fee_bps(t0)), (SEC_FEE_BPS_MAX, SEC_FEE_BPS_MAX),
               "r_bps saturated long before the terminal slot");
    assert_eq!((emission(last26), emission(t0)), (0, 0), "emission is 0 from era 26 on");
    let a_in = 50_000_000u64;
    assert_eq!(sec_fee(t0, a_in), 100_000, "20 bps of 50_000_000, stated before the run");

    for h in [last26, t0, t0 + HALVING_INTERVAL] {
        common::assert_proves("a block at or past the terminal-era boundary",
                              block_outcome_at(h, 1, a_in, sec_fee(h, a_in), 0, 14, |_, _| {}));
    }

    let term_at = |h: u64| -> u64 {
        let seen = std::cell::Cell::new(u64::MAX);
        let _ = block_outcome_at(h, 1, a_in, sec_fee(h, a_in), 0, 14, |v, _w| {
            seen.set(v[block::ERA2_TERM_COL].as_canonical_u32() as u64);
        });
        seen.get()
    };
    assert_eq!((term_at(last26), term_at(t0)), (0, 1),
               "the TERMINAL slot is the column that moves across the boundary");

    let pad = 60usize;
    let flip = move |v: &mut Vec<F>, w: usize| {
        let i = pad * w + block::ERATS_COL;
        v[i] = F::one() - v[i];
    };
    common::assert_constraint_rejected(
        "a forged terminal slack on a PADDING-TAIL row at a terminal height — term = 1 there, so the \
         borrow determines it and the forgery has nowhere to hide",
        block_outcome_at(t0, 1, a_in, sec_fee(t0, a_in), 0, 14, flip));
    common::assert_proves(
        "the same forged slack at the last NON-terminal height is inert (term = 0 ⇒ the term-gated \
         borrow vanishes, and the flipped bit is still boolean)",
        block_outcome_at(last26, 1, a_in, sec_fee(last26, a_in), 0, 14, flip));
}
