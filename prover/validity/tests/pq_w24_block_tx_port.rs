//! Tests the width-24 block AIR with explicit transaction boundaries (block_tx24).
//!   * honest blocks (one and two transactions) prove, as a completeness anchor that must stay green
//!     through every constraint change;
//!   * a transaction with zero outputs, by split or at the end of the block, is unprovable;
//!   * a fee above the signed ceiling, a misplaced transaction-start flag and a merge of two signed
//!     transactions are unprovable.
//! Run in release mode; the soundness negatives panic under debug constraint checking.

mod common;
use p3_matrix::Matrix as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

#[test]
fn honest_block_proves() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let mut r = SmallRng::seed_from_u64(0xB1_7011);
    let emission = 50u64;

    let (x_amt, y_amt) = (100_000u64, 100_000u64);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
    let z_amt = x_amt + y_amt - rfee;

    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: x_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: y_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: z_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msg = tx_message(&c, &seeds[0]);
    let msgs = vec![msg, msg];

    let (trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    assert_eq!(trace.width(), WIDTH);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);

    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "block_tx24 completeness anchor: an honest 2-in/1-out block proves"
    );
}

#[test]
fn over_ceiling_fee_unprovable() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let mut r = SmallRng::seed_from_u64(0xB1_C011);
    let emission = 50u64;
    let (x_amt, y_amt) = (100_000u64, 100_000u64);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
    let z_amt = x_amt + y_amt - rfee;
    let fee_max = rfee - 1;
    let expiry = 1u64 << 20;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: x_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: y_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: z_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(fee_max, expiry)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msg = tx_message(&c, &seeds[0]);
    let (trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &[msg, msg], 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let db = ((segs.len() * h).next_power_of_two()).trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &[msg, msg]);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    common::assert_unprovable!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "ceiling regression: realized_fee > signed fee_max is UNPROVABLE (FMAX gate re-enabled by the STXSW pin)"
    );
}

#[test]
fn stxsw_row_misplacement_unprovable() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let mut r = SmallRng::seed_from_u64(0xB1_7011);
    let emission = 50u64;
    let (x_amt, y_amt) = (100_000u64, 100_000u64);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
    let z_amt = x_amt + y_amt - rfee;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: x_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: y_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: z_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msg = tx_message(&c, &seeds[0]);
    let (mut trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &[msg, msg], 0, &[], &txfe, 0);
    trace.values[(1 * h + 1) * WIDTH + block::STXSW_COL] = F::new(0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let db = ((segs.len() * h).next_power_of_two()).trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &[msg, msg]);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    common::assert_unprovable!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "CLOSED: STXSW mis-placed within a segment is UNPROVABLE — the derived pin is per-row"
    );
}

#[test]
fn zero_output_tx_split_is_unprovable() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let mut r = SmallRng::seed_from_u64(0xB1_7011);
    let emission = 50u64;
    let (x_amt, y_amt) = (100_000u64, 100_000u64);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
    let z_amt = x_amt + y_amt - rfee;

    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: x_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: y_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: z_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msg = tx_message(&c, &seeds[0]);
    let msgs = vec![msg, msg];

    let (mut trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    for rr in 0..h {
        trace.values[(2 * h + rr) * WIDTH + block::STXSW_COL] = F::new(1);
    }
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let total = (segs.len() * h).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);

    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    common::assert_unprovable!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "CLOSED: witnessing a 0-output tx (a tx-start right after a delete) is UNPROVABLE in block_tx24"
    );
}

#[test]
fn trailing_zero_output_tx_unprovable() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let mut r = SmallRng::seed_from_u64(0xB1_7033);
    let emission = 50u64;
    let x_amt = 100_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let w_amt = x_amt - rfee;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: x_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: w_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: 90_000, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64), (250_000u64, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0]), tx_message(&c, &seeds[1])];
    let (trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let db = ((segs.len() * h).next_power_of_two()).trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    common::assert_unprovable!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "stays closed: a trailing 0-output tx is unprovable in block_tx24 (inherited FEED/conservation mismatch)"
    );
}

fn two_tx_setup() -> (
    specie_prover::config::V3Config,
    Consts24,
    Vec<Seg>,
    Vec<Op>,
    Vec<Word12>,
    u64,
    usize,
) {
    let cfg = make_config();
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xB1_7022);
    let emission = 50u64;
    let (x_amt, y_amt) = (100_000u64, 90_000u64);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (w_amt, z_amt) = (x_amt - rfee, y_amt - rfee);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: x_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: w_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: y_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: z_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64), (250_000u64, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0]), tx_message(&c, &seeds[1])];
    (cfg, c, segs, ops, msgs, emission, 30)
}

#[test]
fn honest_two_tx_block_proves() {
    let (cfg, c, segs, ops, msgs, emission, depth) = two_tx_setup();
    let h = depth + 2;
    let (trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &[(250_000, 1_000_000), (250_000, 1_000_000)], 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let db = ((segs.len() * h).next_power_of_two()).trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(), "honest two-tx block proves");
}

#[test]
fn merge_attack_unprovable() {
    let (cfg, c, segs, ops, msgs, emission, depth) = two_tx_setup();
    let h = depth + 2;
    let (mut trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &[(250_000, 1_000_000), (250_000, 1_000_000)], 0);
    for rr in 0..h {
        trace.values[(3 * h + rr) * WIDTH + block::STXSW_COL] = F::new(0);
    }
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let db = ((segs.len() * h).next_power_of_two()).trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    common::assert_unprovable!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "freeing STXSW is SOUND: merging two signed txs is unprovable (the tx_message weld pins the grouping)"
    );
}
