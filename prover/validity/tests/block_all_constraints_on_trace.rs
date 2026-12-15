//! Evaluates every BlockAir constraint at every row of one valid ordinary-spend trace.
//!
//! The test builds a block (coinbase, one input delete, one output insert), extracts the AIR's
//! symbolic constraints, and evaluates each at each row. It records which constraint held where,
//! rather than panicking on the first violation as check_constraints does. It walks the symbolic
//! expression tree directly, so it covers gates the extracted text artifact elides as hashes.
//!
//! The check is made by this Rust evaluator only. Constraints with no Lean counterpart are not
//! kernel-checked by it, so the result is not a formal proof.
//!
//! Run: cargo test --release --test block_all_constraints_on_trace -- --nocapture (the fast gate runs it).
//! BUILDER_DEPTH sets the tree depth (default 30).
#![recursion_limit = "256"]
mod common;

use std::collections::HashMap;

use p3_field::AbstractField as _;
use p3_field::PrimeField32 as _;
use p3_matrix::Matrix as _;
use p3_uni_stark::{get_symbolic_constraints, SymbolicExpression as SE};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, standalone_cb_salt, BlockAir, Op, Seg, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 {
    use p3_field::AbstractField;
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

use common::{ev, Window};

#[test]
fn every_block_constraint_on_an_ordinary_spend() {
    let c = Consts24::frozen();
    let depth: usize = std::env::var("BUILDER_DEPTH")
        .ok()
        .and_then(|x| x.parse().ok())
        .unwrap_or(30);
    let emission = specie_prover::state_machine::emission(0);
    let mut r = SmallRng::seed_from_u64(0x5E9_A71);
    let header_bf: u64 = BASE_FEE_GENESIS;
    let a_in = 500_000u64;
    let (version, _tail) = (1u8, 0u64);
    let rfee = realized_fee(header_bf, vsize(version, 1, 1));
    assert!(
        rfee + 1_000 <= u32::MAX as u64 && rfee < a_in,
        "the fixture's fee must fit the amount and the fee cap"
    );
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out = Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut segs = vec![cb, del, out];
    block::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let (trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: true, height: 0 };
    let pis = block::public_inputs_fee_msgs(&c, &r_old, &r_new, emission, header_bf, &segs, &msgs);

    let prep = <BlockAir as p3_air::BaseAir<F>>::preprocessed_trace(&air);
    let prep_width = prep.as_ref().map(|m| m.width()).unwrap_or(0);
    let cons: Vec<SE<F>> = get_symbolic_constraints::<F, _>(&air, prep_width, pis.len());
    let rows = trace.values.len() / WIDTH;
    eprintln!(
        "BlockAir: {} constraints, trace {rows} rows x {WIDTH} cols, preprocessed width {prep_width}, {} public inputs",
        cons.len(),
        pis.len()
    );
    assert!(
        !cons.is_empty() && rows >= 2,
        "nothing to evaluate: {} constraints over {rows} rows",
        cons.len()
    );

    let zero = vec![F::zero(); prep_width.max(1)];
    let mut held = vec![0usize; cons.len()];
    let mut evaluated = vec![0usize; cons.len()];
    let mut failures: Vec<(usize, usize, F)> = Vec::new();
    for row in 0..rows {
        let nrow = (row + 1) % rows;
        let local = &trace.values[row * WIDTH..(row + 1) * WIDTH];
        let next = &trace.values[nrow * WIDTH..(nrow + 1) * WIDTH];
        let (pl, pn): (&[F], &[F]) = match prep.as_ref() {
            Some(m) => {
                let w = m.width();
                (
                    &m.values[row * w..(row + 1) * w],
                    &m.values[nrow * w..(nrow + 1) * w],
                )
            }
            None => (&zero, &zero),
        };
        let w = Window {
            local,
            next,
            prep_local: pl,
            prep_next: pn,
            pis: &pis,
            is_first: row == 0,
            is_last: row + 1 == rows,
            is_transition: row + 1 != rows,
        };
        let mut memo: HashMap<*const SE<F>, F> = HashMap::new();
        for (i, con) in cons.iter().enumerate() {
            let v = ev(con, &w, &mut memo);
            evaluated[i] += 1;
            if v == F::zero() {
                held[i] += 1;
            } else if failures.len() < 32 {
                failures.push((i, row, v));
            }
        }
    }

    let all: Vec<usize> = (0..cons.len())
        .filter(|&i| held[i] == evaluated[i])
        .collect();
    eprintln!(
        "position-by-position: {} of {} constraints held on all {rows} rows",
        all.len(),
        cons.len()
    );
    for (i, row, v) in &failures {
        eprintln!(
            "  VIOLATED constraint {i} at row {row}: value {} (expected 0)",
            v
        );
    }
    assert!(
        failures.is_empty(),
        "{} constraint/row position(s) violated; first {} listed above",
        (0..cons.len()).map(|i| evaluated[i] - held[i]).sum::<usize>(),
        failures.len().min(32)
    );
    eprintln!("ALL {} constraints held at every one of {rows} rows", cons.len());
}
