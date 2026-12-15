//! Proves and verifies width-24 block traces that carry tx-expiry and fee-ceiling data (HASEXP=1).
//! Covers the DIGACC digest threading, the CPERM commitment tie, the weld between the reconstructed
//! transaction digest and the signed message (MACC == TXMSG), the fee_max ceiling (realized fee plus
//! security fee must not exceed it) and the expiry >= block height rule (def:txexpiry).
//! Negative cases corrupt individual cells or sign the wrong message and must be unprovable.
//! Also covers the BRIDGE_LOCK (v2) and register (v3) digest folds and the structural pins that stop a
//! prover from disabling the message weld through the SLKTX selector. Run with `--release`.

mod common;
use p3_field::AbstractField as _;
use p3_matrix::Matrix as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg, CPERM_COL, WIDTH, SLKTX_COL, SLO_SEG_COL, SLOCKW_COL};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

fn expiry_block(c: &Consts24) -> (Vec<Seg>, Vec<(u64, u64)>, u64) {
    let mut r = SmallRng::seed_from_u64(0xE0_2101);
    let emission = 50u64;
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(c, 0) },
        Seg { op: Op::InputDelete, amount: 100_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 30_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 25_000, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let mut segs = segs;
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    (segs, vec![(250_000u64, 1_000_000u64)], emission)
}

#[test]
fn block24_expiry_onpath_verifies() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let (segs, txfe, emission) = expiry_block(&c);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let seed = block::block_tx_dig_seeds(&c, &segs, &txfe)[0];
    let msgs = vec![specie_prover::air::multi_wots_batch24::tx_message(&c, &seed)];
    let build = || block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let (trace, r_old, r_new) = build();
    assert_eq!(trace.width(), WIDTH, "expiry trace is the full width");

    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);

    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "HASEXP=1 DIGACC threading must verify"
    );

    use p3_matrix::Matrix;
    let h = depth + 2;
    let mut bad = build().0;
    bad.values[(h + 1) * WIDTH + CPERM_COL] += F::one();
    let p = prove_with_preprocessed(&cfg, &air, bad, &pis, Some(&pd));
    common::assert_unprovable!(
        verify_with_preprocessed(&cfg, &air, &p, &pis, Some(&vk)).is_ok(),
        "corrupted CPERM (unbound from the tree leaf) must NOT verify"
    );
}

#[test]
fn block24_digacc_gate_zeroing_rejected() {
    use p3_matrix::Matrix;
    use specie_prover::air::block_tx24::{block_tx_dig_seeds, SDIGFOLD_COL, SDIGRST_COL, SLASTOUT_COL, SLO_SEG_COL};
    use specie_prover::air::multi_wots_batch24::tx_message;
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let (segs, txfe, emission) = expiry_block(&c);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let seed = block::block_tx_dig_seeds(&c, &segs, &txfe)[0];
    let msgs = vec![tx_message(&c, &seed)];
    let build = || block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let (trace, r_old, r_new) = build();
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let ok = prove_with_preprocessed(&cfg, &air, trace.clone(), &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &ok, &pis, Some(&vk)).is_ok(), "honest expiry block verifies");
    let _ = (seed, r_old, r_new);
    let mut bad = build().0;
    for row in 0..total {
        for col in [SDIGFOLD_COL, SDIGRST_COL, SLASTOUT_COL, SLO_SEG_COL] {
            bad.values[row * WIDTH + col] = F::zero();
        }
    }
    let p = prove_with_preprocessed(&cfg, &air, bad, &pis, Some(&pd));
    common::assert_unprovable!(
        verify_with_preprocessed(&cfg, &air, &p, &pis, Some(&vk)).is_ok(),
        "a gate-zeroed trace must be rejected — the gate bits are pinned to the op-structure"
    );
}

#[test]
fn block24_expiry_weld_verifies() {
    use specie_prover::air::block_tx24::block_tx_dig_seeds;
    use specie_prover::air::multi_wots_batch24::tx_message;
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let (segs, txfe, emission) = expiry_block(&c);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let seed = block_tx_dig_seeds(&c, &segs, &txfe)[0];
    let msgs = vec![tx_message(&c, &seed)];

    let build = |m: &[Word12]| block::build_trace_expiry(&c, depth, emission, &segs, m, 0, &[], &txfe, 0);
    let (trace, r_old, r_new) = build(&msgs);
    assert_eq!(trace.width(), WIDTH);

    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);

    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "the tx_message weld (MACC == signed MSG) must verify"
    );

    let wrong = vec![tx_message(&c, &block_tx_dig_seeds(&c, &segs, &[(999u64, 999u64)])[0])];
    let (bad_trace, br_old, br_new) = build(&wrong);
    let bad_pis = block::public_inputs_msgs(&c, &br_old, &br_new, emission, &segs, &wrong);
    let p = prove_with_preprocessed(&cfg, &air, bad_trace, &bad_pis, Some(&pd));
    common::assert_unprovable!(
        verify_with_preprocessed(&cfg, &air, &p, &bad_pis, Some(&vk)).is_ok(),
        "a wrong signed message must NOT verify (W0F is pinned to the signed tx)"
    );

    let lied_txfe = vec![(txfe[0].0 + 1, txfe[0].1)];
    let (lie_trace, lr_old, lr_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &lied_txfe, 0);
    let lie_pis = block::public_inputs_msgs(&c, &lr_old, &lr_new, emission, &segs, &msgs);
    let lp = prove_with_preprocessed(&cfg, &air, lie_trace, &lie_pis, Some(&pd));
    common::assert_unprovable!(
        verify_with_preprocessed(&cfg, &air, &lp, &lie_pis, Some(&vk)).is_ok(),
        "a witnessed wrong fee_max must NOT verify (the extraction is bound to the signed tx)"
    );
}

#[test]
fn block24_expiry_cells_pinned() {
    use specie_prover::air::block_tx24::{block_tx_dig_seeds, public_inputs_msgs, DIGACC_COL, FUZZ_COLS, W0F_COL, CPERM_COL};
    use specie_prover::air::multi_wots_batch24::tx_message;
    let (digin, macc, txmsg, mlanes, slo_seg, cwown) = FUZZ_COLS;
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let (segs, txfe, emission) = expiry_block(&c);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let seed = block_tx_dig_seeds(&c, &segs, &txfe)[0];
    let msgs = vec![tx_message(&c, &seed)];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let total = (segs.len() * h).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let ok = prove_with_preprocessed(&cfg, &air, trace.clone(), &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &ok, &pis, Some(&vk)).is_ok(), "honest weld verifies");

    let cases: &[(usize, usize, &str)] = &[
        (W0F_COL + 0, 33, "W0F n_in"),
        (W0F_COL + 2, 33, "W0F fee_lo"),
        (W0F_COL + 4, 33, "W0F exp_lo"),
        (digin, 33, "DIGIN"),
        (DIGACC_COL, 65, "DIGACC"),
        (CPERM_COL, 65, "CPERM"),
        (cwown, 33, "CWOWN"),
        (mlanes, 100, "MLANES"),
        (macc, 114, "MACC (weld)"),
        (txmsg, 114, "TXMSG (weld)"),
        (slo_seg, 100, "SLO_SEG"),
    ];
    for &(col, row, name) in cases {
        let mut bad = trace.clone();
        bad.values[row * WIDTH + col] += F::one();
        let p = prove_with_preprocessed(&cfg, &air, bad, &pis, Some(&pd));
        common::assert_unprovable!(
            verify_with_preprocessed(&cfg, &air, &p, &pis, Some(&vk)).is_ok(),
            "perturbing {name} at row {row} must break the proof (cell is load-bearing)"
        );
    }
}

#[test]
fn block24_fee_ceiling_enforced() {
    use specie_prover::air::block_tx24::block_tx_dig_seeds;
    use specie_prover::air::multi_wots_batch24::tx_message;
    let c = Consts24::frozen();
    let depth = 30usize;
    let (segs, _txfe, emission) = expiry_block(&c);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };

    use specie_prover::state_machine::sec_fee;
    let run = |fee_max: u64| -> common::Outcome {
        let txfe = vec![(fee_max, 1_000_000u64)];
        let seed = block_tx_dig_seeds(&c, &segs, &txfe)[0];
        let msgs = vec![tx_message(&c, &seed)];
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
        let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
        common::constraint_outcome(&air, &trace, &pis)
    };
    let sum_in: u64 = segs.iter().filter(|s| s.op == Op::InputDelete).map(|s| s.amount).sum();
    let sum_out: u64 = segs.iter().filter(|s| s.op == Op::OutputInsert).map(|s| s.amount).sum();
    let cap = sum_in - sum_out;
    let sec = sec_fee(0, sum_in);
    assert_eq!((sum_in, sec, cap), (100_000, 40, 45_040),
               "the fixture's fee take is realized 45000 + sec 40; fee-carry caps their SUM");
    common::assert_proves("fee_max == realized + sec (45040) verifies — the cap is INCLUSIVE", run(cap));
    common::assert_proves("fee_max above the cap verifies", run(250_000));
    common::assert_constraint_rejected("realized + sec ONE UNIT over fee_max must NOT verify", run(cap - 1));
    assert!(cap - 1 > 45_000, "the one-over witness must still clear the realized fee on its own");
    common::assert_constraint_rejected("a tiny fee_max must NOT verify", run(1));
}

// spec: def:txexpiry
#[test]
fn block24_expiry_height_enforced() {
    use specie_prover::air::block_tx24::block_tx_dig_seeds;
    use specie_prover::air::multi_wots_batch24::tx_message;
    let c = Consts24::frozen();
    let depth = 30usize;
    let (segs, _txfe, emission) = expiry_block(&c);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };

    let expiry_height = 1000u64;
    let txfe = vec![(250_000u64, expiry_height)];
    let seed = block_tx_dig_seeds(&c, &segs, &txfe)[0];
    let msgs = vec![tx_message(&c, &seed)];
    let run = |h: u64| -> common::Outcome {
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, h);
        let pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &msgs, h);
        common::constraint_outcome(&air, &trace, &pis)
    };
    common::assert_proves("height 0 ≤ expiry verifies", run(0));
    common::assert_proves("height == expiry verifies (inclusive: H ≤ expiry)", run(1000));
    common::assert_constraint_rejected("height > expiry must NOT verify (tx expired)", run(1001));
    common::assert_constraint_rejected("a far-future height must NOT verify", run(50_000));
}

#[test]
fn block24_expiry_native_circuit_differential() {
    use specie_prover::air::block_tx24::block_tx_dig_seeds;
    use specie_prover::air::multi_wots_batch24::tx_message;
    use specie_prover::state_machine::expiry_ok;
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let (segs, _txfe, emission) = expiry_block(&c);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();

    let circuit_ok = |expiry: u64, height: u64| -> bool {
        let txfe = vec![(250_000u64, expiry)];
        let seed = block_tx_dig_seeds(&c, &segs, &txfe)[0];
        let msgs = vec![tx_message(&c, &seed)];
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, height);
        let pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &msgs, height);
        let p = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
        verify_with_preprocessed(&cfg, &air, &p, &pis, Some(&vk)).is_ok()
    };
    for &(expiry, height) in &[(1000u64, 1u64), (1000, 999), (1000, 1000), (1000, 1001), (1000, 5000), (2, 3)] {
        let native = expiry_ok(expiry, height).is_ok();
        let circuit = circuit_ok(expiry, height);
        assert_eq!(native, circuit, "native vs circuit disagree at (expiry={expiry}, height={height})");
    }
}

#[test]
fn v2_folded_block_dig_fee_expiry_enforced() {
    use specie_prover::air::block_tx24::{block_tx_dig_seeds, effective_msgs};
    use specie_prover::poseidon2_w24::ZERO12;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xB2_5C10);
    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let rfee2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let a_lock = 25_000u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100_000 - rfee1, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDeleteLock, amount: 100_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100_000 - rfee2 - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64), (250_000u64, 1_000_000u64)];
    let active = vec![true; segs.len()];
    let seeds = block_tx_dig_seeds(&c, &segs, &txfe);
    eprintln!("PROBE seeds.len() = {} (2 ⇒ v2 folded, 1 ⇒ v2 skipped)", seeds.len());
    let msgs = effective_msgs(&c, &segs, &txfe, &[], &active);
    eprintln!("PROBE msgs.len() = {}", msgs.len());

    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 100);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &msgs, 100);
    let p = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &p, &pis, Some(&vk)).is_ok(), "v2-folded block must PROVE");
    eprintln!("PROBE: v2-folded block PROVED (fee-ceiling + expiry always-on for v2)");

    let txfe_bad = vec![(250_000u64, 1_000_000u64), (rfee2 - 1, 1_000_000u64)];
    let msgs_bad = effective_msgs(&c, &segs, &txfe_bad, &[], &active);
    let (trace_b, r_old_b, r_new_b) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs_bad, 0, &[], &txfe_bad, 100);
    let pis_b = block::public_inputs_expiry(&c, &r_old_b, &r_new_b, emission, &segs, &msgs_bad, 100);
    common::assert_constraint_rejected(
        "v2 fee-ceiling MUST reject: realized fee > signed fee_max is unprovable",
        common::constraint_outcome(&air, &trace_b, &pis_b),
    );
    eprintln!("PROBE NEG: v2 over-charge (realized > fee_max) REJECTED — fee-ceiling enforced for v2");

    let txfe_exp = vec![(250_000u64, 1_000_000u64), (250_000u64, 50u64)];
    let msgs_exp = effective_msgs(&c, &segs, &txfe_exp, &[], &active);
    let (trace_e, r_old_e, r_new_e) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs_exp, 0, &[], &txfe_exp, 100);
    let pis_e = block::public_inputs_expiry(&c, &r_old_e, &r_new_e, emission, &segs, &msgs_exp, 100);
    common::assert_constraint_rejected(
        "v2 expiry MUST reject: expiry_height < block height is unprovable",
        common::constraint_outcome(&air, &trace_e, &pis_e),
    );
    eprintln!("PROBE NEG: expired v2 (expiry < H) REJECTED — expiry enforced for v2");
}

#[test]
fn slktx_free_selector_disables_v1_weld() {
    use specie_prover::air::block_tx24::block_tx_dig_seeds;
    use specie_prover::air::multi_wots_batch24::tx_message;
    use specie_prover::digest_w24::{change_word, seed};
    use specie_prover::hash::commitment_of_12;
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x51_A7C0);
    let in_amt = 100_000u64;
    let in_owner = nd12(&mut r);
    let in_salt = nd12(&mut r);
    let out_owner = nd12(&mut r);
    let out_salt = nd12(&mut r);
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: in_amt, owner: in_owner, salt: in_salt },
        Seg { op: Op::OutputInsert, amount: in_amt - 5000, owner: out_owner, salt: out_salt },
    ];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (small_fee, expiry) = (100u64, 1_000_000u64);
    let c_in = vec![commitment_of_12(&c, in_amt, &in_owner, &in_salt)];
    let c_out = vec![change_word(&c, &out_owner, &out_salt)];
    let signed_seed = seed(&c, &c_in, &c_out, small_fee, expiry, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    let msgs = vec![tx_message(&c, &signed_seed)];
    let huge_fee = 250_000u64;
    let txfe = vec![(huge_fee, expiry)];
    let _ = block_tx_dig_seeds(&c, &segs, &txfe);

    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 100);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &msgs, 100);

    common::assert_constraint_rejected(
        "sanity: honest (SLKTX=0) MUST reject a W0F that doesn't match the signed msg",
        common::constraint_outcome(&air, &trace, &pis),
    );
    eprintln!("PROBE: honest weld REJECTS the fee_max/sig mismatch (as it should)");

    let mut vals = trace.values.clone();
    for row in (2 * h)..(3 * h) {
        vals[row * WIDTH + SLKTX_COL] = F::one();
        vals[row * WIDTH + SLO_SEG_COL] = F::zero();
    }
    let patched = p3_matrix::dense::RowMajorMatrix::new(vals, WIDTH);
    let attack = common::constraint_outcome(&air, &patched, &pis);
    eprintln!("PROBE: attack (SLKTX=1 on output seg) outcome = {}", attack.tag());
    common::assert_constraint_rejected(
        "SLKTX HOLE CONFIRMED: a free SLKTX=1 on a v1 tx disables the MACC==TXMSG weld ⇒ an unsigned \
         fee_max/expiry is accepted (fee-ceiling/expiry bypass). SLKTX needs a structural pin to SLOCKW.",
        attack,
    );
}

#[test]
fn slktx_fix_spurious_lock_rejected() {
    use specie_prover::air::multi_wots_batch24::tx_message;
    use specie_prover::digest_w24::{change_word, seed};
    use specie_prover::hash::commitment_of_12;
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x51_A7C1);
    let in_amt = 100_000u64;
    let in_owner = nd12(&mut r);
    let in_salt = nd12(&mut r);
    let out_owner = nd12(&mut r);
    let out_salt = nd12(&mut r);
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: in_amt, owner: in_owner, salt: in_salt },
        Seg { op: Op::OutputInsert, amount: in_amt - 5000, owner: out_owner, salt: out_salt },
    ];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (small_fee, expiry) = (100u64, 1_000_000u64);
    let c_in = vec![commitment_of_12(&c, in_amt, &in_owner, &in_salt)];
    let c_out = vec![change_word(&c, &out_owner, &out_salt)];
    let msgs = vec![tx_message(&c, &seed(&c, &c_in, &c_out, small_fee, expiry, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)))];
    let txfe = vec![(250_000u64, expiry)];

    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 100);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &msgs, 100);

    let mut vals = trace.values.clone();
    for row in (2 * h)..(3 * h) {
        vals[row * WIDTH + SLKTX_COL] = F::one();
        vals[row * WIDTH + SLO_SEG_COL] = F::zero();
    }
    for row in (3 * h)..(4 * h) {
        vals[row * WIDTH + SLOCKW_COL] = F::one();
    }
    let patched = p3_matrix::dense::RowMajorMatrix::new(vals, WIDTH);
    let attack = common::constraint_outcome(&air, &patched, &pis);
    eprintln!("PROBE: spurious-SLOCKW attack outcome = {}", attack.tag());
    common::assert_constraint_rejected(
        "spurious SLOCKW MUST be rejected: SLOCKW=1 on a padding seg (ISACT=0) violates the op-partition \
         sdel+sins+slock+sreg+smat = ISACT — the fix + op-partition together close the free-selector hole",
        attack,
    );
}

#[test]
fn v3_register_seed_matches_native() {
    use specie_prover::air::block_tx24::block_tx_dig_seeds;
    use specie_prover::digest_w24::{change_word, seed_register};
    use specie_prover::hash::commitment_of_12;
    use specie_prover::poseidon2_w24::ZERO12;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xA3_9E51);
    let emission = 50u64;
    let chain_id = nd12(&mut r);
    let in_amt = 100_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let in_owner = nd12(&mut r);
    let in_salt = nd12(&mut r);
    let out_owner = nd12(&mut r);
    let out_salt = nd12(&mut r);
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: in_amt, owner: in_owner, salt: in_salt },
        Seg { op: Op::OutputInsert, amount: in_amt - rfee, owner: out_owner, salt: out_salt },
        Seg { op: Op::BridgeRegister, amount: 0, owner: chain_id, salt: ZERO12 },
    ];
    let (fee_max, expiry) = (250_000u64, 1_000_000u64);
    let txfe = vec![(fee_max, expiry)];

    let seeds = block_tx_dig_seeds(&c, &segs, &txfe);
    assert_eq!(seeds.len(), 1, "one register tx ⇒ one seed");

    let c_in = vec![commitment_of_12(&c, in_amt, &in_owner, &in_salt)];
    let c_out = vec![change_word(&c, &out_owner, &out_salt)];
    let expected = seed_register(&c, &c_in, &c_out, fee_max, expiry, &chain_id, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    assert_eq!(seeds[0], expected, "block_tx_dig_seeds must reconstruct the v3 seed_register dig");
}

#[test]
fn v3_register_block_dig_fee_expiry_enforced() {
    use specie_prover::air::block_tx24::{block_tx_dig_seeds, effective_msgs};
    use specie_prover::poseidon2_w24::ZERO12;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xB3_9E51);
    let chain_id = nd12(&mut r);
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let in_amt = reg_fee + rfee + 100_000;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: in_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: in_amt - reg_fee - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeRegister, amount: 0, owner: chain_id, salt: ZERO12 },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64)];
    let active = vec![true; segs.len()];
    let seeds = block_tx_dig_seeds(&c, &segs, &txfe);
    assert_eq!(seeds.len(), 1, "one register tx ⇒ one seed");
    let msgs = effective_msgs(&c, &segs, &txfe, &[], &active);

    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 100);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: false, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &msgs, 100);
    let p = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &p, &pis, Some(&vk)).is_ok(), "v3 register block must PROVE");
    eprintln!("PROBE: v3 register block PROVED (seed_register folded, fee-ceiling + expiry active)");

    let txfe_bad = vec![(rfee - 1, 1_000_000u64)];
    let msgs_bad = effective_msgs(&c, &segs, &txfe_bad, &[], &active);
    let (tb, rob, rnb) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs_bad, 0, &[], &txfe_bad, 100);
    let pisb = block::public_inputs_expiry(&c, &rob, &rnb, emission, &segs, &msgs_bad, 100);
    common::assert_constraint_rejected(
        "v3 fee-ceiling MUST reject: realized > signed fee_max",
        common::constraint_outcome(&air, &tb, &pisb),
    );
    eprintln!("PROBE NEG: v3 over-charge REJECTED — fee-ceiling enforced for v3");
}

