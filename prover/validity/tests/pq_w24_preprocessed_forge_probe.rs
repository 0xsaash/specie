//! Probe for which preprocessed cells are inert for an honest block trace.
//! The rogue-table fixture must keep every native constraint satisfied, so that the fold's
//! preprocessed-commitment pin is the only rejector. Constraint-level; no FRI.
//! Prints the inert cells on the padding segments of a depth-30 block;
//! rogue_cell_is_inert pins the cell used by the fold's preprocessed-pin negative test.
mod common;
use common::constraint_rejects;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, PRE_COLS};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

fn block() -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, usize) {
    let c = Consts24::frozen();
    let depth = 30usize;
    let mut r = SmallRng::seed_from_u64(0xA51_B0FE);
    let a_in = 500_000u64;
    let a_out = a_in - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_out, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    for _ in 0..2 {
        segs.push(Seg { op: Op::InputDelete, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
        segs.push(Seg { op: Op::OutputInsert, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
    }
    let active = vec![true, true, true, false, false, false, false];
    let (trace, r_old, r_new) = block::build_trace_msgs_min_active(&c, depth, EMISSION_INITIAL, &segs, &[], 0, &active);
    let pis = block::public_inputs_msgs_active(&c, &r_old, &r_new, EMISSION_INITIAL, &segs, &[], &active);
    let _ = BASE_FEE_GENESIS;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c, depth, segs: segs.len(), ops, economics: true, derive_emission: true, height: 0 };
    let _ = ZERO12;
    (air, trace, pis, depth + 2)
}

#[test]
fn probe_inert_preprocessed_cells_on_padding_segments() {
    let (air, trace, pis, h) = block();
    assert!(!constraint_rejects(&air, &trace, &pis), "honest block satisfies the constraints");
    let mut inert = Vec::new();
    for row in 3 * h..4 * h {
        for col in 0..PRE_COLS {
            let prev = block::set_forge_preprocessed_cell_for_test(Some((row, col)));
            let rejects = constraint_rejects(&air, &trace, &pis);
            block::set_forge_preprocessed_cell_for_test(prev);
            if !rejects { inert.push((row, col)); }
        }
    }
    eprintln!("inert preprocessed cells on padding seg 3 (row, col): {inert:?}");
    assert!(!inert.is_empty(), "at least one inert cell exists for the fixture");
}
