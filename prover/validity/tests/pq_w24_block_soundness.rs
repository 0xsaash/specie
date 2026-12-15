//! Value-soundness checks for the width-24 block AIR (block_tx24).
//! Per-transaction exact conservation (surplus equals the realized fee, with corrupted accumulators
//! rejected), a congestion fee that cannot be skipped at the genesis base fee, coinbase emission
//! derived from the height schedule at every era, and fixed-root independence: a chained spend or a
//! spend of a coin matured in the same block is unprovable. Negatives must fail in debug and release
//! builds. Run with `--release`.

use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
mod common;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

#[test]
fn w24_per_tx_exact_conservation() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let run = |a_in: u64, a_out: u64, emission: u64, cb: u64| -> common::Outcome {
        let mut r = SmallRng::seed_from_u64(a_in ^ (a_out << 8) ^ (cb << 16));
        let segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: cb, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: a_out, owner: nd12(&mut r), salt: nd12(&mut r) },
        ];
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
        common::constraint_outcome(&air, &trace, &pis)
    };
    common::assert_proves("surplus == realized must verify", run(100, 99, 50, 50));
    common::assert_constraint_rejected("surplus ≠ realized (over-paying) must be unprovable", run(100, 98, 50, 50));
    common::assert_constraint_rejected("zero surplus must be unprovable", run(100, 100, 50, 50));
    common::assert_constraint_rejected("per-tx inflation must be unprovable", run(100, 101, 50, 50));

    let corrupt_rejects = |col: usize, row: usize| -> bool {
        let emission = 50u64;
        let mut r = SmallRng::seed_from_u64(100u64 ^ (99u64 << 8) ^ (50u64 << 16));
        let segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) },
        ];
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let (mut trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
        trace.values[row * block::WIDTH + col] += F::one();
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
        common::constraint_rejects(&air, &trace, &pis)
    };
    assert!(corrupt_rejects(block::OSUM_COL, 40), "interior OSUM corruption must be UNPROVABLE (output-sum advance)");
    assert!(corrupt_rejects(block::IAMT_COL, 24), "interior IAMT corruption must be UNPROVABLE (input-latch advance)");
    assert!(corrupt_rejects(block::ACB_COL, 8), "interior ACB corruption must be UNPROVABLE (coinbase-sum/emission advance)");
}

#[test]
fn zero_fee_at_genesis_unprovable() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xA2011);
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let mut pis = block::public_inputs_fee(&c, &r_old, &r_new, emission, BASE_FEE_GENESIS, &segs);
    let pis0 = block::public_inputs_fee(&c, &r_old, &r_new, emission, 0, &segs);
    for i in 0..12 { pis[block::PI_FEE + 4 + i] = pis0[block::PI_FEE + 4 + i]; }
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    assert!(rejected, "a Σin=Σout tx at baseFee=GENESIS (fee skipped, fee_digest forged fold(0)) MUST be rejected (the base-fee rule derives FEE=realized>0)");
}

#[test]
fn over_emission_rejected_and_every_era_provable() {
    use specie_prover::state_machine::{emission, EMISSION_INITIAL, HALVING_INTERVAL};
    let c = Consts24::frozen();
    let depth = 14usize;
    let constraints_hold = |em: u64, height: u64| -> common::Outcome {
        let mut r = SmallRng::seed_from_u64(0xA16 ^ em ^ (height << 1));
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
        let (del_amt, del_owner, del_salt) = (100u64, nd12(&mut r), nd12(&mut r));
        let mut tree = BlockStateTree::new(c.clone(), depth);
        tree.insert(commitment_of_12(&c, del_amt, &del_owner, &del_salt));
        let segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: em, owner: nd12(&mut r), salt: specie_prover::hash::coinbase_salt_12(&c, height, 0) },
            Seg { op: Op::InputDelete, amount: del_amt, owner: del_owner, salt: del_salt },
            Seg { op: Op::OutputInsert, amount: del_amt - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
        ];
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, em, &segs, &tree, height);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: true, height };
        let mut pis = block::public_inputs_fee(&c, &r_old, &r_new, em, BASE_FEE_GENESIS, &segs);
        pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
        pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
        common::constraint_outcome(&air, &trace, &pis)
    };
    common::assert_proves("an honest emission(0)==EMISSION_INITIAL block MUST satisfy the constraints (green control)", constraints_hold(emission(0), 0));
    common::assert_constraint_rejected("a 2×schedule over-emission coinbase MUST be rejected", constraints_hold(2 * EMISSION_INITIAL, 0));
    common::assert_constraint_rejected("emission(era 1) at an era-0 height MUST be rejected", constraints_hold(EMISSION_INITIAL >> 1, 0));
    common::assert_proves("a block at era 6 MUST now be PROVABLE — the launch guard is retired",
            constraints_hold(emission(6 * HALVING_INTERVAL), 6 * HALVING_INTERVAL));
    common::assert_constraint_rejected("emission(era 5) at an era-6 height MUST be rejected",
            constraints_hold(emission(5 * HALVING_INTERVAL), 6 * HALVING_INTERVAL));
    common::assert_constraint_rejected("emission(era 7) at an era-6 height MUST be rejected",
            constraints_hold(emission(7 * HALVING_INTERVAL), 6 * HALVING_INTERVAL));
    assert_eq!(emission(27 * HALVING_INTERVAL), 0, "the schedule must be exhausted by era 27");
    common::assert_proves("a block in the TERMINAL era with zero emission MUST be provable",
            constraints_hold(0, 27 * HALVING_INTERVAL));
    common::assert_constraint_rejected("claiming ANY emission in the terminal era MUST be rejected",
            constraints_hold(1, 27 * HALVING_INTERVAL));
    println!("emission OK: over-emission and wrong-era rejected at era 0 AND era 6; era 6 and the terminal \
              era are provable; terminal over-claim rejected");
}

#[test]
fn w24_fixed_r_independence() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;

    let prove_ok = |segs: &[Seg], start: &BlockStateTree| -> common::Outcome {
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let (trace, r_old, r_new) = block::build_trace_on(&c, depth, emission, segs, start);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        let pis = block::public_inputs(&c, &r_old, &r_new, emission, segs);
        common::constraint_outcome(&air, &trace, &pis)
    };

    let mut r = SmallRng::seed_from_u64(0xC8A1);
    let in_a = Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out_a = Seg { op: Op::OutputInsert, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out_a_del = Seg { op: Op::InputDelete, amount: 99, owner: out_a.owner, salt: out_a.salt };
    let out_b = Seg { op: Op::OutputInsert, amount: 98, owner: nd12(&mut r), salt: nd12(&mut r) };
    let chained = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        in_a, out_a, out_a_del, out_b,
    ];
    let mut start = BlockStateTree::new(c.clone(), depth);
    start.insert(commitment_of_12(&c, 100, &in_a.owner, &in_a.salt));
    common::assert_constraint_rejected("CHAINED spend must be UNPROVABLE", prove_ok(&chained, &start));

    let in_b = Seg { op: Op::InputDelete, amount: 99, owner: nd12(&mut r), salt: nd12(&mut r) };
    let honest = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        in_a, out_a, in_b, out_b,
    ];
    let mut start2 = BlockStateTree::new(c.clone(), depth);
    start2.insert(commitment_of_12(&c, 100, &in_a.owner, &in_a.salt));
    start2.insert(commitment_of_12(&c, 99, &in_b.owner, &in_b.salt));
    common::assert_proves("spending a REAL R_prev coin must verify", prove_ok(&honest, &start2));

    let mut r2 = SmallRng::seed_from_u64(0xC0B5);
    let m_amt = 1_000u64;
    let (m_owner, m_salt) = (nd12(&mut r2), nd12(&mut r2));
    let own_cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r2), salt: block::standalone_cb_salt(&c, 0) };
    let matured = Seg { op: Op::MaturedCoinbaseInsert, amount: m_amt, owner: m_owner, salt: m_salt };
    let matured_del = Seg { op: Op::InputDelete, amount: m_amt, owner: m_owner, salt: m_salt };
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let matured_out = Seg { op: Op::OutputInsert, amount: m_amt - rfee, owner: nd12(&mut r2), salt: nd12(&mut r2) };
    let coinbase_spend = vec![own_cb, matured, matured_del, matured_out];
    let start3 = BlockStateTree::new(c.clone(), depth);
    common::assert_constraint_rejected("same-block spend of a just-matured coinbase must be UNPROVABLE", prove_ok(&coinbase_spend, &start3));
}
