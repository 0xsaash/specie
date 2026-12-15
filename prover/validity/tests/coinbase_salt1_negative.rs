//! Negative test for the salt weld on the second (index-1) coinbase output.
//! The block AIR derives each coinbase coin's salt in-circuit from the block height and the output
//! index. Segment 0 uses SALTPERM; the optional second coinbase uses SALTPERM1 = h2([height, 0^11]
//! || [1, 0^11]) together with the SCB2C1 weld, which ties the input salt to SALTPERM1.
//! The test builds an honest trace for a 2-output coinbase whose second salt is not the derived
//! one, and requires that the constraints reject it, with that weld as the only reason.
//! A control case with the derived salt must be accepted. Constraint level (no FRI), depth 14;
//! run with --release. Classification is strict (`common::constraint_rejects`).
mod common;
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

const DEPTH: usize = 14;
const EMISSION: u64 = 50_000_000;

fn w(seed: u32) -> Word12 { core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1))) }

fn rejects(salt1: Word12) -> bool {
    let c = Consts24::frozen();
    let (a0, a1) = (40_000_000u64, 10_000_000u64);
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: a0, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::CoinbaseInsert, amount: a1, owner: w(0x2), salt: salt1 },
    ];
    let ops: Vec<Op> = segs.iter().enumerate().map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op }).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, DEPTH, EMISSION, &segs);
    let pis = block::public_inputs(&c, &r_old, &r_new, EMISSION, &segs);
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    common::constraint_rejects(&air, &trace, &pis)
}

#[test]
fn control_two_output_coinbase_accepted() {
    let c = Consts24::frozen();
    assert!(!rejects(block::standalone_cb_salt(&c, 1)), "the honest 2-output coinbase must satisfy the constraints (control)");
}

#[test]
fn forged_second_coinbase_salt_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let forged = w(0x5A17);
    assert_ne!(forged.to_vec(), block::standalone_cb_salt(&c, 1).to_vec());
    common::assert_rejects!(rejects(forged), "a second coinbase whose salt is not h2([height],[1]) must be REJECTED (SCB2C1 salt weld)");
}
