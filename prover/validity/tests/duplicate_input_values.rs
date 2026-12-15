//! Checks that the block circuit accepts two distinct live leaves with the same commitment value.
//! The two leaves have the same amount, owner and salt but sit at different slots.
//! They are consumed by one transaction, and by two transactions of one block.
//! Native consensus identifies an input by its slot, so both spends are valid. The circuit's
//! carried-root continuity weld rejects consuming the same slot twice, but two distinct slots
//! holding equal values are two valid deletes; these tests confirm the circuit permits both layouts.
//! Constraint-level only (`check_constraints`, no FRI); depth 14; runs in seconds.
mod common;
use common::*;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, PI_HEIGHT};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};

const DEPTH: usize = 14;

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

fn outcome(c: &Consts24, segs: &[Seg], txfe: &[(u64, u64)], h: u64) -> Outcome {
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: true, height: h };
    let (mut segs, txfe, c2) = (segs.to_vec(), txfe.to_vec(), c.clone());
    stage(&air, move || {
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, h);
        let seeds = block::block_tx_dig_seeds(&c2, &segs, &txfe);
        let mut msgs: Vec<Word12> = Vec::new();
        let mut tx = 0usize;
        for (i, s) in segs.iter().enumerate() {
            if s.op == Op::InputDelete {
                if i > 0 && segs[i - 1].op != Op::InputDelete && !msgs.is_empty() { tx += 1; }
                msgs.push(tx_message(&c2, &seeds[tx]));
            }
        }
        let prev_bf = block::set_trace_base_fee(BASE_FEE_GENESIS);
        let prev_par = block::set_trace_parent_triple(BASE_FEE_GENESIS, 0, 0);
        let (trace, r_old, r_new) = block::build_trace_expiry(&c2, DEPTH, EMISSION_INITIAL, &segs, &msgs, 0, &[], &txfe, h);
        let mut pis = block::public_inputs_fee_msgs(&c2, &r_old, &r_new, EMISSION_INITIAL, BASE_FEE_GENESIS, &segs, &msgs);
        block::set_trace_base_fee(prev_bf);
        block::set_trace_parent_triple(prev_par.0, prev_par.1, prev_par.2);
        pis[PI_HEIGHT] = F::new((h & 0xFFFF) as u32);
        pis[PI_HEIGHT + 1] = F::new(((h >> 16) & 0xFFFF) as u32);
        (trace, pis)
    }, false, false)
}

fn coinbase(c: &Consts24, r: &mut SmallRng, h: u64) -> Seg {
    Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: nd12(r), salt: coinbase_salt_12(c, h, 0) }
}

#[test]
fn two_distinct_inputs_same_amount_prove_control() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xD0F1);
    let (h, a) = (5u64, 2_000_000u64);
    let fee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
    let owner = nd12(&mut r);
    let mut segs = vec![
        coinbase(&c, &mut r, h),
        Seg { op: Op::InputDelete, amount: a, owner, salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: a, owner, salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 2 * a - fee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    assert_proves("control: two distinct coins of equal amount", outcome(&c, &segs, &[(1_000_000, 1_000_000)], h));
}

#[test]
fn same_value_two_leaves_one_tx_are_accepted_by_the_circuit() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xD0F2);
    let (h, a) = (5u64, 2_000_000u64);
    let fee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
    let (owner, salt) = (nd12(&mut r), nd12(&mut r));
    let dup = Seg { op: Op::InputDelete, amount: a, owner, salt };
    let mut segs = vec![
        coinbase(&c, &mut r, h),
        dup.clone(),
        dup,
        Seg { op: Op::OutputInsert, amount: 2 * a - fee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let mut tree = BlockStateTree::new(c.clone(), DEPTH);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let w = block::s_witness_streams(&c, &segs, tree, &[]);
    assert_ne!(w[1].idx, w[2].idx, "the two deletes consume two DISTINCT slots");
    assert_eq!(w[1].rprev_leaf, w[2].rprev_leaf, "…holding the SAME commitment value");
    let got = outcome(&c, &segs, &[(1_000_000, 1_000_000)], h);
    assert!(matches!(got, Outcome::Proves),
        "two equal-valued leaves at distinct slots should be accepted in one tx; got {got:?}");
}

#[test]
fn same_value_two_leaves_two_txs_are_accepted_by_the_circuit() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xD0F3);
    let (h, a) = (5u64, 2_000_000u64);
    let fee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (owner, salt) = (nd12(&mut r), nd12(&mut r));
    let dup = Seg { op: Op::InputDelete, amount: a, owner, salt };
    let mut segs = vec![
        coinbase(&c, &mut r, h),
        dup.clone(),
        Seg { op: Op::OutputInsert, amount: a - fee, owner: nd12(&mut r), salt: nd12(&mut r) },
        dup,
        Seg { op: Op::OutputInsert, amount: a - fee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let got = outcome(&c, &segs, &[(1_000_000, 1_000_000), (1_000_000, 1_000_000)], h);
    assert!(matches!(got, Outcome::Proves),
        "two equal-valued leaves at distinct slots should be accepted across two txs; got {got:?}");
}
