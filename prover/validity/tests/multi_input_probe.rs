//! Multi-input fee tests for block_tx24: an N-in/M-out tx conserves
//! `sum(in) - sum(out) == realized_fee(vsize(ver, n_in, n_out))`.
//! The input-amount accumulator sums the tx's inputs and resets at the tx-start delete. The surplus
//! check uses a signed q-borrow across un-normalized accumulator limbs. The per-tx realized fee is
//! bound by the fee-digest weld to the verifier's native per-tx fee, so a 2-in tx pays the 2-in fee.
//! Tests: a 2-in/1-out tx verifies at vsize(1,2,1); a non-conserving 2-in tx is rejected; a replayed
//! signature on a continuation input is rejected; large amounts verify (q-borrow).
//! Run with `--release`: debug-mode check_constraints panics on the negative cases.

#![recursion_limit = "256"]
mod common;
use p3_field::AbstractField as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::air::block_wots24::{build_trace_wots, BlockWotsAir};
use specie_prover::air::multi_wots_batch24 as mb;
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::wots_w24::{chain, KpSeed, CHAINS};
use specie_prover::dummy_bridge_chain::{ends_digest, valid_digits};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }
fn mksig(c: &Consts24, r: &mut SmallRng) -> ([Word12; CHAINS], [u32; CHAINS], KpSeed, Word12, [Word12; CHAINS]) {
    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let digits = valid_digits(r);
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(c, &sk[i], &kp, i as u32, 0, digits[i]));
    let ed = ends_digest(c, &sigma, &digits, &kp);
    (sigma, digits, kp, ed, sk)
}
fn resign(c: &Consts24, sk: &[Word12; CHAINS], kp: &KpSeed, digits: &[u32; CHAINS]) -> [Word12; CHAINS] {
    core::array::from_fn(|i| chain(c, &sk[i], kp, i as u32, 0, digits[i]))
}

#[test]
fn multi_input_2in_1out_probe() {
    let outcome = std::panic::catch_unwind(|| {
        let cfg = make_config();
        let c = Consts24::frozen();
        let depth = 14usize;
        let emission = 50u64;
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
        let mut r = SmallRng::seed_from_u64(0x24_2101);

        let (_, _, k1, ed1, sk1) = mksig(&c, &mut r);
        let (_, _, k2, ed2, sk2) = mksig(&c, &mut r);

        let c1 = 100u64; let c2 = 100u64; let out = c1 + c2 - rfee;
        let mut segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDelete, amount: c1, owner: ed1, salt: nd12(&mut r) },
            Seg { op: Op::InputDelete, amount: c2, owner: ed2, salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: out, owner: nd12(&mut r), salt: nd12(&mut r) },
        ];
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let seed = specie_prover::air::block_tx24::block_tx_dig_seeds(&c, &segs, &[])[0];
        let d1 = specie_prover::digest_w24::message_digits(&c, &seed);
        let (s1, s2) = (resign(&c, &sk1, &k1, &d1), resign(&c, &sk2, &k2, &d1));
        let (d2, sigmas, digits_v, kps) = (d1, vec![s1, s2], vec![d1, d1], vec![k1, k2]);

        let (trace, r_old, r_new) = build_trace_wots(&c, depth, emission, &segs, &sigmas, &digits_v, &kps);
        let n_tx = 2usize;
        let air = BlockWotsAir { inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx };
        let rows = core::cmp::max(segs.len() * (depth + 2), n_tx * mb::GROUP).next_power_of_two();
        let db = rows.trailing_zeros() as usize;
        let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
        let msgs = vec![mb::sig_message(&c, &d1), mb::sig_message(&c, &d2)];
        let pis = specie_prover::air::block_tx24::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
        let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok()
    });
    match &outcome {
        Ok(true) => println!("PROBE RESULT: 2-input tx VERIFIED -> multi-input IS supported"),
        Ok(false) => println!("PROBE RESULT: 2-input tx did NOT verify -> multi-input NOT supported (per-tx surplus is 1-input)"),
        Err(_) => println!("PROBE RESULT: 2-input tx PANICKED during trace-build -> multi-input NOT representable (1-input gadget)"),
    }
    assert!(matches!(outcome, Ok(true)), "2-input tx must verify with the n_in-aware fee ");
}

fn try_2in_1out(c1: u64, c2: u64, out: u64, seed: u64) -> common::Outcome {
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let c = Consts24::frozen();
        let depth = 14usize;
        let emission = 50u64;
        let mut r = SmallRng::seed_from_u64(seed);
        let (_, _, k1, ed1, sk1) = mksig(&c, &mut r);
        let (_, _, k2, ed2, sk2) = mksig(&c, &mut r);
        let mut segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDelete, amount: c1, owner: ed1, salt: nd12(&mut r) },
            Seg { op: Op::InputDelete, amount: c2, owner: ed2, salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: out, owner: nd12(&mut r), salt: nd12(&mut r) },
        ];
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let seed = specie_prover::air::block_tx24::block_tx_dig_seeds(&c, &segs, &[])[0];
        let d1 = specie_prover::digest_w24::message_digits(&c, &seed);
        let (s1, s2) = (resign(&c, &sk1, &k1, &d1), resign(&c, &sk2, &k2, &d1));
        let (trace, r_old, r_new) = build_trace_wots(&c, depth, emission, &segs, &[s1, s2], &[d1, d1], &[k1, k2]);
        let air = BlockWotsAir { inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx: 2 };
        let msgs = vec![mb::sig_message(&c, &d1), mb::sig_message(&c, &d1)];
        let pis = specie_prover::air::block_tx24::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
        (air, trace, pis)
    }));
    match built {
        Err(e) => common::classify_construction(e),
        Ok((air, trace, pis)) => common::constraint_outcome(&air, &trace, &pis),
    }
}

#[test]
fn multi_input_bad_conservation_rejected() {
    common::assert_constraint_rejected(
        "a non-conserving 2-input tx must be rejected",
        try_2in_1out(100, 100, 200, 0x24_BAD1),
    );
}

#[test]
fn multi_input_signature_replay_rejected() {
    let built = std::panic::catch_unwind(|| {
        let c = Consts24::frozen();
        let depth = 14usize;
        let emission = 50u64;
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
        let mut r = SmallRng::seed_from_u64(0x24_5EA1);
        let (_, _, k1, ed1, sk1) = mksig(&c, &mut r);
        let (_, _, k2, ed2, sk2) = mksig(&c, &mut r);
        let (c1, c2) = (100u64, 100u64);
        let out = c1 + c2 - rfee;
        let mut segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDelete, amount: c1, owner: ed1, salt: nd12(&mut r) },
            Seg { op: Op::InputDelete, amount: c2, owner: ed2, salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: out, owner: nd12(&mut r), salt: nd12(&mut r) },
        ];
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let seed = specie_prover::air::block_tx24::block_tx_dig_seeds(&c, &segs, &[])[0];
        let d_real = specie_prover::digest_w24::message_digits(&c, &seed);
        let d_replay = valid_digits(&mut r);
        assert_ne!(d_replay, d_real, "the replayed message must differ from this tx's message");
        let s1 = resign(&c, &sk1, &k1, &d_real);
        let s2 = resign(&c, &sk2, &k2, &d_replay);
        let (trace, r_old, r_new) =
            build_trace_wots(&c, depth, emission, &segs, &[s1, s2], &[d_real, d_replay], &[k1, k2]);
        let air = BlockWotsAir { inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx: 2 };
        let msgs = vec![mb::sig_message(&c, &d_real), mb::sig_message(&c, &d_replay)];
        let pis = specie_prover::air::block_tx24::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
        (air, trace, pis)
    });
    let outcome = match built {
        Err(e) => common::classify_construction(e),
        Ok((air, trace, pis)) => common::constraint_outcome(&air, &trace, &pis),
    };
    common::assert_constraint_rejected(
        "a continuation input carrying a replayed (wrong-message) signature must be REJECTED (anti-theft)",
        outcome,
    );
}

#[test]
fn multi_input_large_amounts_verifies() {
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1));
    let (c1, c2) = (50_000_000u64, 50_000_000u64);
    common::assert_proves(
        "large-amount 2-input tx must verify (q-borrow spans un-normalized limbs)",
        try_2in_1out(c1, c2, c1 + c2 - rfee, 0x24_B191),
    );
}
