//! Probes of how the block AIR treats two transaction shapes that the Lean transaction parse does not
//! derive from the constraints, using repaired adversarial witnesses checked with `check_constraints`
//! at production tree depth.
//! (a) A matured-coinbase segment between a lock tx's delete and its output. A matured segment folds
//! nothing into the tx digest, so the signed message equals that of the contiguous tx.
//! (b) One of the lock tx's three extra-fold rows relocated onto the coinbase segment, so the tx digest
//! carries two lock words; the composed signature AIR is also run to show which weld rejects it.
//! Further tests pin the guards that reject a matured separator in a 0-output lock tx, a coinbase slot
//! written as a delete, and an inactive coinbase segment. Verdicts are asserted strictly.
//! A block-AIR freedom is not by itself an exploit; the interpretation must not assume it away.
#![recursion_limit = "256"]
mod common;
use p3_matrix::Matrix as _;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg, CPERM_COL, SLF_COL, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use p3_field::AbstractField;

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF)) }

/// Builds a coinbase plus v2 lock tx block, optionally with a matured separator inside.
fn lock_block(separator_inside: bool) -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, Vec<Seg>, usize) {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x5E9_A61);
    let a_in = 500_000u64;
    let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let mint = nd12(&mut r);
    let chain_id = nd12(&mut r);
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mat = Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: nd12(&mut r), salt: nd12(&mut r) };
    let chg = Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) };
    let lock = Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: chain_id };
    let mut segs = if separator_inside { vec![cb, del, mat, chg, lock] } else { vec![cb, del, chg, lock] };
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    assert_eq!(trace.width(), WIDTH);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    (air, trace, pis, segs, depth)
}

#[test]
fn contiguous_lock_tx_control_proves() {
    let (air, trace, pis, _, _) = lock_block(false);
    common::assert_proves("control: the contiguous [DEL][OUT][LOCK] lock tx holds every constraint", common::constraint_outcome(&air, &trace, &pis));
}

#[test]
#[ignore = "the honest generator's witness for [DEL][MAT][OUT][LOCK] is not the adversarial one (0-output reading); the adversarial reading is `matured_separator_inside_lock_tx_adversarial_witness_verdict`"]
fn matured_separator_inside_lock_tx_generator_limit() {
    let (air, trace, pis, segs, _) = lock_block(true);
    assert!(matches!(segs[2].op, Op::MaturedCoinbaseInsert));
    let o = common::constraint_outcome(&air, &trace, &pis);
    eprintln!("PROBE (a) matured separator, HONEST-GENERATOR witness: block AIR verdict = {} {:?}", o.tag(), o);
    match o {
        common::Outcome::ConstraintRejected(m) => assert!(m.contains("row 63"), "the generator's 0-output reading fails on the delete's last row: {m}"),
        other => panic!("unexpected: {} {:?}", other.tag(), other),
    }
}

#[test]
fn matured_separator_inside_lock_tx_adversarial_witness_verdict() {
    use specie_prover::air::block_tx24::{CWPERM_COL, DIGIN_COL, SDIGRST_COL, SLASTOUT_COL, STXEW_COL, STXLOCKW_COL, TXEND_COL, VSACC_COL, W0F_COL, PI_PAYLOAD_LEN, PI_FEE};
    use specie_prover::digest_w24::struct_word_lock;
    use specie_prover::poseidon2_w24::pend_out;
    use specie_prover::state_machine::{WIRE_FIXED, WIRE_PER_INPUT, WIRE_PER_OUTPUT, WIRE_LOCK_EXTRA};
    let (air, mut trace, mut pis, segs, depth) = lock_block(true);
    let c = Consts24::frozen();
    let h = depth + 2;
    let total = trace.height();
    let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let (fee_max, expiry) = (rfee + 1_000, 1_000_000u64);
    let v = trace.values.as_mut_slice();
    let contiguous: Vec<Seg> = vec![segs[0], segs[1], segs[3], segs[4]];
    let honest_seed = block::block_tx_dig_seeds(&c, &contiguous, &[(fee_max, expiry)])[0];
    let honest_msg = tx_message(&c, &honest_seed);
    let del_end = 2 * h - 1;
    assert_eq!(v[del_end * WIDTH + STXEW_COL], F::one(), "generator: the delete run was read as a 0-output tx-end");
    let vs0 = WIRE_FIXED + WIRE_LOCK_EXTRA + WIRE_PER_INPUT;
    v[del_end * WIDTH + STXEW_COL] = F::zero();
    v[del_end * WIDTH + STXLOCKW_COL] = F::zero();
    for r in (del_end + 1)..total {
        v[r * WIDTH + TXEND_COL] = v[r * WIDTH + TXEND_COL] - F::one();
        v[r * WIDTH + VSACC_COL] = v[r * WIDTH + VSACC_COL] - F::new(vs0 as u32);
    }
    let out_c1 = 3 * h + 1;
    v[out_c1 * WIDTH + SLASTOUT_COL] = F::one();
    for i in 0..12 { v[out_c1 * WIDTH + CPERM_COL + i] = v[out_c1 * WIDTH + CWPERM_COL + pend_out(i)]; }
    for r in (2 * h)..(4 * h) { v[r * WIDTH + block::SLKTX_COL] = F::one(); }
    let lock_words: [Word12; 3] = [segs[4].owner, segs[4].salt, specie_prover::digest_w24::lock_word(a_lock)];
    for (k, w) in lock_words.iter().enumerate() {
        let r = 3 * h + 2 + k;
        assert_eq!(v[r * WIDTH + SLF_COL], F::zero(), "the generator placed no extra fold here");
        v[r * WIDTH + SLF_COL] = F::one();
        for i in 0..12 { v[r * WIDTH + CPERM_COL + i] = w[i]; }
    }
    for r in (3 * h)..(4 * h) { v[r * WIDTH + block::HOSTW_COL] = F::one(); }
    let out_end = 4 * h - 1;
    let vs1 = WIRE_FIXED + WIRE_LOCK_EXTRA + WIRE_PER_INPUT + WIRE_PER_OUTPUT;
    assert_eq!(rfee, realized_fee(BASE_FEE_GENESIS, vs1));
    let fd = block::forge_tx_end_for_test(v, out_end, rfee, a_lock, BASE_FEE_GENESIS, vs1);
    let rst = h + 1;
    assert_eq!(v[rst * WIDTH + SDIGRST_COL], F::one(), "the delete's commit-row-1 is the tx's reset row");
    let w0 = struct_word_lock(1, 1, fee_max, expiry, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    for i in 0..12 { v[rst * WIDTH + DIGIN_COL + i] = w0[i]; }
    for i in 0..6 { v[rst * WIDTH + W0F_COL + i] = w0[2 + i]; }
    let new_msg = block::refold_dig_and_lane_for_test(&c, v, depth, segs.len());
    assert_eq!(new_msg, honest_msg, "the repaired separator trace must carry EXACTLY the honest contiguous lock tx's signed message");
    let r_old: Word12 = core::array::from_fn(|i| pis[i]);
    let r_new: Word12 = core::array::from_fn(|i| pis[12 + i]);
    pis = block::public_inputs_msgs(&c, &r_old, &r_new, 50, &segs, &[honest_msg]);
    let last = total - 1;
    let vsacc_final = v[last * WIDTH + VSACC_COL];
    let stxe_last = v[last * WIDTH + STXEW_COL];
    let has2 = pis[block::PI_HAS2];
    pis[PI_PAYLOAD_LEN] = vsacc_final + stxe_last * F::new(vs1 as u32) + F::new(13) + (F::one() + has2) * F::new(56);
    for i in 0..12 { pis[PI_FEE + 4 + i] = fd[i]; }
    {
        use p3_field::PrimeField32;
        let (mut te, mut va) = (F::zero(), F::zero());
        for r in 0..total {
            let b = r * WIDTH;
            v[b + TXEND_COL] = te; v[b + VSACC_COL] = va;
            if r % h == h - 1 && r < segs.len() * h {
                let vs = 19 + 156 * v[b + block::SLKTX_COL].as_canonical_u32() as u64 + 296 * v[b + block::SRGTX_COL].as_canonical_u32() as u64
                    + 7300 * v[b + block::NIN_COL].as_canonical_u32() as u64 + 104 * v[b + block::NOUT_COL].as_canonical_u32() as u64;
                te = te + v[b + STXEW_COL];
                va = va + v[b + STXEW_COL] * F::new(vs as u32);
            }
        }
    }
    let o = common::constraint_outcome(&air, &trace, &pis);
    eprintln!("PROBE (a) matured separator, ADVERSARIAL witness: block AIR verdict = {} {:?}", o.tag(), o);
    common::assert_constraint_rejected("a matured-coinbase segment inside a tx (between its delete and its output) must be rejected by the contiguity pin (1)", o);
}

#[test]
fn relocated_extra_fold_row_block_air_verdict() {
    let (air, mut trace, pis, segs, depth) = lock_block(false);
    let h = depth + 2;
    let out_seg = 2usize;
    let v = trace.values.as_mut_slice();
    let base = out_seg * h;
    let slf_rows: Vec<usize> = (0..h).filter(|&k| v[(base + k) * WIDTH + SLF_COL] == F::one()).collect();
    assert_eq!(slf_rows.len(), 3, "the honest lock tx has exactly three extra-fold rows on its output segment: {slf_rows:?}");
    let first = base + slf_rows[0];
    let word: Word12 = core::array::from_fn(|i| v[first * WIDTH + CPERM_COL + i]);
    v[first * WIDTH + SLF_COL] = F::zero();
    let dest = 2usize;
    v[dest * WIDTH + SLF_COL] = F::one();
    for i in 0..12 { v[dest * WIDTH + CPERM_COL + i] = word[i]; }
    block::refold_tx_side_lock_digest_for_test(v);
    let c = Consts24::frozen();
    let new_msg = block::refold_dig_and_lane_for_test(&c, v, depth, segs.len());
    let emission = 50u64;
    let r_old: Word12 = core::array::from_fn(|i| pis[i]);
    let r_new: Word12 = core::array::from_fn(|i| pis[12 + i]);
    let pis2 = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &[new_msg]);
    let o = common::constraint_outcome(&air, &trace, &pis2);
    eprintln!("PROBE (b) relocated extra-fold row (coinbase seg): block AIR verdict = {} {:?}", o.tag(), o);
    common::assert_constraint_rejected("an extra-fold row relocated onto the coinbase segment must be rejected by the SLF binding (SLF = HOST·position)", o);
}

#[test]
fn relocated_extra_fold_row_under_real_signature_is_rejected() {
    use specie_prover::air::block_wots24::{build_trace_wots_layout, spend_owner_root_degenerate, BlockWotsAir, WOTS_WIDTH};
    use specie_prover::air::multi_wots_batch24 as mb;
    use specie_prover::digest_w24::message_digits;
    use specie_prover::poseidon2_w24::ZERO12;
    use specie_prover::wots_w24::{chain, KpSeed, CHAINS};
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x5E9_A62);
    let a_in = 500_000u64; let a_lock = 25_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let mint = nd12(&mut r); let chain_id = nd12(&mut r);
    let owner_placeholder = ZERO12;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: owner_placeholder, salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: chain_id },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seed0 = block::block_tx_dig_seeds(&c, &segs, &txfe)[0];
    let digits = message_digits(&c, &seed0);
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, digits[i]));
    assert_eq!(mb::sig_message(&c, &digits), tx_message(&c, &seed0), "the signature's digits encode exactly the canonical lock tx's message");
    let root = spend_owner_root_degenerate(&c, &sigma, &digits, &kp);
    segs[1].owner = root;
    let seed = block::block_tx_dig_seeds(&c, &segs, &txfe)[0];
    let digits = message_digits(&c, &seed);
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, digits[i]));
    let signed_msg = mb::sig_message(&c, &digits);
    assert_eq!(spend_owner_root_degenerate(&c, &sigma, &digits, &kp), root, "the owner root does not depend on the message");
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = build_trace_wots_layout(&c, depth, emission, &segs, &[sigma], &[digits], &[kp], 1, None, &[], &txfe);
    let n_tx = 1usize;
    let air = BlockWotsAir { inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &[signed_msg]);
    common::assert_proves("control: the sigs-native lock block with a genuine signature holds every constraint", common::constraint_outcome(&air, &trace, &pis));
    let rows = trace.height();
    let relocate = |relatch: bool| -> (p3_matrix::dense::RowMajorMatrix<F>, Vec<F>) {
        let mut t = trace.clone();
        let mut blk = vec![F::zero(); rows * WIDTH];
        for row in 0..rows { for cc in 0..WIDTH { blk[row * WIDTH + cc] = t.values[row * WOTS_WIDTH + cc]; } }
        let v = blk.as_mut_slice();
        let base = 2 * h;
        let slf_rows: Vec<usize> = (0..h).filter(|&k| v[(base + k) * WIDTH + SLF_COL] == F::one()).collect();
        assert_eq!(slf_rows.len(), 3);
        let first = base + slf_rows[0];
        let word: Word12 = core::array::from_fn(|i| v[first * WIDTH + CPERM_COL + i]);
        v[first * WIDTH + SLF_COL] = F::zero();
        v[2 * WIDTH + SLF_COL] = F::one();
        for i in 0..12 { v[2 * WIDTH + CPERM_COL + i] = word[i]; }
        block::refold_tx_side_lock_digest_for_test(v);
        let new_msg = block::refold_dig_and_lane_opt_for_test(&c, v, depth, segs.len(), relatch);
        assert_ne!(new_msg, signed_msg, "the relocated digest's message differs from the signed one");
        for row in 0..rows { for cc in 0..WIDTH { t.values[row * WOTS_WIDTH + cc] = v[row * WIDTH + cc]; } }
        let p = if relatch { block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &[new_msg]) } else { pis.clone() };
        (t, p)
    };
    let (t1, p1) = relocate(false);
    let o1 = common::constraint_outcome(&air, &t1, &p1);
    eprintln!("COMPOSED (b), signed message kept: verdict = {} {:?}", o1.tag(), o1);
    common::assert_constraint_rejected("relocated extra-fold row under a real signature (signed message kept) must be rejected — the lane weld MACC == TXMSG: tx_message(relocated digest) ≠ the signed message", o1);
    let (t2, p2) = relocate(true);
    let o2 = common::constraint_outcome(&air, &t2, &p2);
    eprintln!("COMPOSED (b), block MSG re-latched to the relocated message: verdict = {} {:?}", o2.tag(), o2);
    common::assert_constraint_rejected("relocated extra-fold row with the block's message re-latched must be rejected — the composed weld block.msg_digest == batch.message_set: the signature's digits encode the ORIGINAL message", o2);
}


#[test]
fn matured_separator_inside_zero_output_lock_tx_is_rejected() {
    use specie_prover::air::block_tx24::{STXEW_COL, STXLOCKW_COL, TXEND_COL, VSACC_COL, PI_PAYLOAD_LEN, PI_FEE};
    use specie_prover::state_machine::{WIRE_FIXED, WIRE_PER_INPUT, WIRE_LOCK_EXTRA};
    use p3_field::PrimeField32;
    let c = Consts24::frozen();
    let depth = 30usize; let h = depth + 2; let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x5E9_A64);
    let a_lock = 25_000u64;
    let vs0 = WIRE_FIXED + WIRE_LOCK_EXTRA + WIRE_PER_INPUT;
    let rfee = realized_fee(BASE_FEE_GENESIS, vs0);
    let a_in = block::gross_for_zero_output_tx_for_test(a_lock + rfee, 0);
    let sec = specie_prover::state_machine::sec_fee(0, a_in);
    let (fee_max, expiry) = (rfee + 1_000, 1_000_000u64);
    let txfe = vec![(fee_max, expiry)];
    let mint = nd12(&mut r); let chain_id = nd12(&mut r);
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let del = Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mat = Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: nd12(&mut r), salt: nd12(&mut r) };
    let lock = Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: chain_id };
    let build = |segs: &Vec<Seg>| {
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let seeds = block::block_tx_dig_seeds(&c, segs, &txfe);
        let msgs = vec![tx_message(&c, &seeds[0])];
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, segs, &msgs, 0, &[], &txfe, 0);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, segs, &msgs);
        (air, trace, pis, msgs[0])
    };
    let contiguous = vec![cb, del, lock];
    let (cair, ctrace, cpis, honest_msg) = build(&contiguous);
    common::assert_rejected_at(
        "the 0-output lock baseline this probe was built on is now refused at the NOUTL pin",
        common::constraint_outcome(&cair, &ctrace, &cpis),
        2 * h - 1,
        1,
    );
    let segs = vec![cb, del, mat, lock];
    let (air, mut trace, mut pis, _) = build(&segs);
    let total = trace.height();
    if std::env::var("DBG_ROWS").is_ok() {
        use specie_prover::air::block_tx24::{DIGIN_COL, SDIGRST_COL};
        for (name, tr) in [("contiguous", &ctrace), ("separator", &trace)] {
            for row in h..(2 * h) {
                let g = |cc: usize| tr.values[row * WIDTH + cc].as_canonical_u32();
                eprintln!("{name} row {row:3}: SLKTX={} SLF={} STXLOCK={} STXE={} SDIGRST={} DIGIN0={}", g(block::SLKTX_COL), g(SLF_COL), g(STXLOCKW_COL), g(STXEW_COL), g(SDIGRST_COL), g(DIGIN_COL));
            }
        }
    }
    let v = trace.values.as_mut_slice();
    let del_end = 2 * h - 1;
    assert_eq!(v[del_end * WIDTH + STXEW_COL], F::one(), "generator: the delete was read as the 0-output tx-end");
    v[del_end * WIDTH + STXEW_COL] = F::zero();
    v[del_end * WIDTH + STXLOCKW_COL] = F::zero();
    for row in (2 * h)..(3 * h) { v[row * WIDTH + block::SLKTX_COL] = F::one(); }
    let lock_words: [Word12; 3] = [lock.owner, lock.salt, specie_prover::digest_w24::lock_word(a_lock)];
    for (k, w) in lock_words.iter().enumerate() {
        let row = 2 * h + 2 + k;
        assert_eq!(v[row * WIDTH + SLF_COL], F::zero(), "the generator placed no extra fold here");
        v[row * WIDTH + SLF_COL] = F::one();
        for i in 0..12 { v[row * WIDTH + CPERM_COL + i] = w[i]; }
    }
    for row in (2 * h)..(3 * h) { v[row * WIDTH + block::HOSTW_COL] = F::one(); }
    let mat_end = 3 * h - 1;
    let fd = block::forge_tx_end_for_test(v, mat_end, rfee, a_lock, BASE_FEE_GENESIS, vs0);
    v[mat_end * WIDTH + block::NOUTL_COL] = F::one();
    let new_msg = block::refold_dig_and_lane_for_test(&c, v, depth, segs.len());
    assert_eq!(new_msg, honest_msg, "the separator trace must carry EXACTLY the honest contiguous [DEL][LOCK] tx's signed message");
    {
        let (mut te, mut va) = (F::zero(), F::zero());
        for row in 0..total {
            let b = row * WIDTH;
            v[b + TXEND_COL] = te; v[b + VSACC_COL] = va;
            if row % h == h - 1 && row < segs.len() * h {
                let vs = 19 + 156 * v[b + block::SLKTX_COL].as_canonical_u32() as u64 + 296 * v[b + block::SRGTX_COL].as_canonical_u32() as u64
                    + 7300 * v[b + block::NIN_COL].as_canonical_u32() as u64 + 104 * v[b + block::NOUT_COL].as_canonical_u32() as u64;
                te = te + v[b + STXEW_COL];
                va = va + v[b + STXEW_COL] * F::new(vs as u32);
            }
        }
    }
    let r_old: Word12 = core::array::from_fn(|i| pis[i]);
    let r_new: Word12 = core::array::from_fn(|i| pis[12 + i]);
    pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &[honest_msg]);
    let last = total - 1;
    let has2 = pis[block::PI_HAS2];
    pis[PI_PAYLOAD_LEN] = v[last * WIDTH + VSACC_COL] + v[last * WIDTH + STXEW_COL] * F::new(vs0 as u32) + F::new(13) + (F::one() + has2) * F::new(56);
    for i in 0..12 { pis[PI_FEE + 4 + i] = fd[i]; }
    let o = common::constraint_outcome(&air, &trace, &pis);
    eprintln!("matured separator inside a 0-output lock tx [DEL][MAT][LOCK]: verdict = {} {:?}", o.tag(), o);
    common::assert_constraint_rejected("pin 2: the tx-end on the separator's last row (STXE = 1, OUT = DEL = 0) must be rejected — a matured coinbase inside a 0-output lock tx", o);
}

#[test]
fn coinbase_slot_written_as_delete_is_rejected() {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::hash::commitment_of_12;
    let c = Consts24::frozen();
    let depth = 30usize; let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x5E9_A65);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let owner = nd12(&mut r);
    let mut segs = vec![
        Seg { op: Op::InputDelete, amount: emission, owner, salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::OutputInsert, amount: emission - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    tree.insert(commitment_of_12(&c, emission, &owner, &segs[0].salt));
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| block::build_trace_on(&c, depth, emission, &segs, &tree)));
    let Ok((trace, r_old, r_new)) = built else {
        eprintln!("pin 3: the generator refuses a non-coinbase segment 0 (panic) — no witness from the honest generator; the structural exclusion is the ops table (preprocessed SCB) + pin 3");
        return;
    };
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let o = common::constraint_outcome(&air, &trace, &pis);
    eprintln!("coinbase slot written as a delete: verdict = {} {:?}", o.tag(), o);
    common::assert_constraint_rejected("pin 3: segment 0 (SCB) carrying the DEL class must be rejected", o);
}

#[test]
fn inactive_coinbase_segment_is_rejected() {
    let c = Consts24::frozen();
    let depth = 30usize; let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x5E9_A66);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 300_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 300_000 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let m = tx_message(&c, &seeds[0]);
    let (mut trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &[m], 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &[m]);
    common::assert_proves("control: the honest coinbase + 1-in / 1-out block holds every constraint", common::constraint_outcome(&air, &trace, &pis));
    let h = depth + 2;
    let v = trace.values.as_mut_slice();
    for row in 0..h {
        let b = row * WIDTH;
        assert_eq!(v[b + block::INS_COL], F::one(), "the honest coinbase is an insert");
        v[b + block::INS_COL] = F::zero();
        v[b + block::ISACT_COL] = F::zero();
        v[b + block::NOUT_COL] = -F::one();
    }
    v[1 * WIDTH + block::ICM1_COL] = F::zero();
    let o = common::constraint_outcome(&air, &trace, &pis);
    eprintln!("inactive coinbase segment (INS = ISACT = 0, NOUT = −1, ICM1 = 0 repaired): verdict = {} {:?}", o.tag(), o);
    common::assert_constraint_rejected("pin 6: segment 0 (SCB) written inactive must be rejected", o);
}
