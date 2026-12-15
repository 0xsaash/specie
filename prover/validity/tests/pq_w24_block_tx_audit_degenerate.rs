//! Adversarial audit: block_tx24's tx-start flag STXSW needs a lower bound, not only the
//! grammar's upper bound. If a prover could zero every tx-start it would disable the STXSW-gated
//! resets: no W0 struct fold, no expiry >= H check, and a free FMAX that passes the fee ceiling.
//! The dig weld alone cannot catch this, since the attacker signs the degenerate reconstruction.
//! STXSW is therefore derived (STXSW == sdel*(1-prevdel)). The test hand-patches an honest 1-in/1-out
//! trace into the degenerate form for an expired tx (expiry 50, height 100) and asserts it is
//! unprovable. `--release`.

use p3_field::AbstractField as _;
use p3_field::PrimeField32 as _;
use p3_matrix::Matrix as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{BlockAir, Op, Seg, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::config::{make_config, V3Config};
use specie_prover::digest_w24::{change_word, DOM_DIGEST};
use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, pend_out, perm_block, Consts24, Word12, W2, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

const LPERM: usize = 576;
const FPERM: usize = 791;
const DACC: usize = 1006;
const RIGHTB: usize = 1018;
const MSG: usize = 1520;
const MSGD: usize = 1532;
const MSGPERM: usize = 1544;
const FEE_LO: usize = 2658;
const FEE_HI: usize = 2659;
const DIGIN: usize = 2977;
const DIGACC: usize = 2989;
const DIGPERM: usize = 3001;
const CPERM: usize = 3431;
const SDIGFOLD: usize = 3443;
const SDIGRST: usize = 3444;
const MEXP: usize = 3459;
const MLANES: usize = 3674;
const MWLO: usize = 3690;
const MWHI: usize = 3706;
const MACC: usize = 3721;
const MFOLD: usize = 3733;
const TXMSG: usize = 3948;
const FMAX: usize = 3960;
const FMAXB: usize = 3962;
const FEEB: usize = 3994;
const FDB: usize = 4026;
const FCB1: usize = 4058;
const FCB2: usize = 4059;
const TXIDX: usize = 4373;
const STXSW: usize = 2962;
const BDFPERM: usize = 4393;

#[test]
fn block_tx24_zero_stxsw_disables_expiry_and_ceiling() {
    assert_eq!(WIDTH, 6203, "block_tx24 WIDTH snapshot drifted — bump this and the column note above");
    assert_eq!(block::DIGACC_COL, DIGACC);
    assert_eq!(block::STXSW_COL, STXSW);
    assert_eq!(block::SDIGFOLD_COL, SDIGFOLD);
    assert_eq!(block::SDIGRST_COL, SDIGRST);
    assert_eq!(block::FUZZ_COLS.0, DIGIN);
    assert_eq!(block::FUZZ_COLS.1, MACC);
    assert_eq!(block::FUZZ_COLS.2, TXMSG);
    assert_eq!(block::FUZZ_COLS.3, MLANES);

    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let mut r = SmallRng::seed_from_u64(0xDE_AD01);
    let emission = 50u64;
    let block_height = 100u64;
    let expiry = 50u64;

    let x_amt = 100_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let z_amt = x_amt - rfee;
    let (ox, sx) = (nd12(&mut r), nd12(&mut r));
    let (oz, sz) = (nd12(&mut r), nd12(&mut r));

    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, block_height, 0) },
        Seg { op: Op::InputDelete, amount: x_amt, owner: ox, salt: sx },
        Seg { op: Op::OutputInsert, amount: z_amt, owner: oz, salt: sz },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, block_height);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, expiry)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let honest_msgs = vec![tx_message(&c, &seeds[0])];

    let (mut trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &honest_msgs, 0, &[], &txfe, block_height);
    let total = trace.values.len() / WIDTH;
    assert_eq!(total, (segs.len() * h).next_power_of_two());

    let c_in = commitment_of_12(&c, x_amt, &ox, &sx);
    let cw = change_word(&c, &oz, &sz);
    let dacc_final = hash_two_n12(&c, &hash_two_n12(&c, &ZERO12, &c_in), &cw);
    let msg = tx_message(&c, &dacc_final);

    let w12 = |v: &Vec<F>, row: usize, col: usize| -> Word12 {
        core::array::from_fn(|i| v[row * WIDTH + col + i])
    };
    let put12 = |v: &mut Vec<F>, row: usize, col: usize, w: &Word12| {
        for i in 0..12 { v[row * WIDTH + col + i] = w[i]; }
    };
    let perm_out12 = |c: &Consts24, input: &[F; W2]| -> (Vec<F>, Word12) {
        let (blk, out) = perm_block(c, input);
        (blk.to_vec(), out)
    };

    for row in 0..total {
        trace.values[row * WIDTH + STXSW] = F::zero();
        trace.values[row * WIDTH + SDIGRST] = F::zero();
        trace.values[row * WIDTH + TXIDX] = F::zero();
    }

    let mut d = ZERO12;
    for row in 0..total {
        let op_type = if row < segs.len() * h {
            match segs[row / h].op {
                Op::InputDelete | Op::InputDeleteLock => 0u32,
                Op::OutputInsert => 1,
                Op::CoinbaseInsert | Op::MaturedCoinbaseInsert => 2,
                Op::BridgeLock => 3,
                Op::BridgeRelease(..) => 4,
                Op::BridgeRegister => 5,
            }
        } else { 0 };
        let rightb = w12(&trace.values, row, RIGHTB);
        let mut lin = [F::zero(); W2];
        lin[0] = F::new(op_type);
        lin[12..].copy_from_slice(&rightb);
        let (lb, leaf) = perm_out12(&c, &lin);
        for (i, x) in lb.iter().enumerate() { trace.values[row * WIDTH + LPERM + i] = *x; }
        put12(&mut trace.values, row, DACC, &d);
        let mut fin = [F::zero(); W2];
        fin[..12].copy_from_slice(&d);
        fin[12..].copy_from_slice(&leaf);
        let (fb, fout) = perm_out12(&c, &fin);
        for (i, x) in fb.iter().enumerate() { trace.values[row * WIDTH + FPERM + i] = *x; }
        let mut bfin = [F::zero(); W2];
        bfin[..12].copy_from_slice(&ZERO12);
        bfin[12..].copy_from_slice(&leaf);
        let bfb = perm_block(&c, &bfin).0;
        for (i, x) in bfb.iter().enumerate() { trace.values[row * WIDTH + BDFPERM + i] = *x; }
        if row < segs.len() * h && row % h == 1 && segs[row / h].op != Op::CoinbaseInsert { d = fout; }
    }
    let op_digest = d;

    let mut dacc = ZERO12;
    for row in 0..total {
        put12(&mut trace.values, row, DIGACC, &dacc);
        put12(&mut trace.values, row, DIGIN, &dacc);
        let cperm = w12(&trace.values, row, CPERM);
        let mut din = [F::zero(); W2];
        din[..12].copy_from_slice(&dacc);
        din[12..].copy_from_slice(&cperm);
        let (db, dout) = perm_out12(&c, &din);
        for (i, x) in db.iter().enumerate() { trace.values[row * WIDTH + DIGPERM + i] = *x; }
        if trace.values[row * WIDTH + SDIGFOLD] == F::one() { dacc = dout; }
    }
    assert_eq!(dacc, dacc_final, "degenerate reconstruction sanity");

    for row in 0..total {
        let da = w12(&trace.values, row, DIGACC);
        let mut ein = [F::zero(); W2];
        ein[..12].copy_from_slice(&da);
        ein[12] = F::new(DOM_DIGEST);
        let (eb, _) = perm_out12(&c, &ein);
        for (i, x) in eb.iter().enumerate() { trace.values[row * WIDTH + MEXP + i] = *x; }
    }

    {
        let mut lanes = [F::zero(); 16];
        let mut macc = ZERO12;
        for segrow in 0..h {
            let row = 2 * h + segrow;
            if segrow == 2 {
                lanes = core::array::from_fn(|i| trace.values[row * WIDTH + MEXP + pend_out(i)]);
                macc = ZERO12;
            }
            for i in 0..16 { trace.values[row * WIDTH + MLANES + i] = lanes[i]; }
            put12(&mut trace.values, row, MACC, &macc);
            let lane0 = lanes[0].as_canonical_u32();
            let (word, high) = (lane0 & 0xFFFF, lane0 >> 16);
            for kk in 0..16 { trace.values[row * WIDTH + MWLO + kk] = F::from_bool((word >> kk) & 1 == 1); }
            for kk in 0..15 { trace.values[row * WIDTH + MWHI + kk] = F::from_bool((high >> kk) & 1 == 1); }
            let mut fin = [F::zero(); W2];
            fin[..12].copy_from_slice(&macc);
            fin[12] = F::new(word);
            let (fb, fout) = perm_out12(&c, &fin);
            for (i, x) in fb.iter().enumerate() { trace.values[row * WIDTH + MFOLD + i] = *x; }
            if segrow >= 2 && segrow < 2 + 16 {
                macc = fout;
                lanes.copy_within(1.., 0);
                lanes[15] = F::zero();
            }
        }
        assert_eq!(macc, msg, "tx_message(degenerate dig) == attacker-signed message");
    }

    let mut msgd = ZERO12;
    for row in 0..total {
        put12(&mut trace.values, row, TXMSG, &msg);
        let m = if row == h { msg } else { ZERO12 };
        put12(&mut trace.values, row, MSG, &m);
        put12(&mut trace.values, row, MSGD, &msgd);
        let mut min = [F::zero(); W2];
        min[..12].copy_from_slice(&msgd);
        min[12..].copy_from_slice(&m);
        let (mb, mout) = perm_out12(&c, &min);
        for (i, x) in mb.iter().enumerate() { trace.values[row * WIDTH + MSGPERM + i] = *x; }
        if row == h { msgd = mout; }
    }

    for row in 0..total {
        trace.values[row * WIDTH + FMAX] = F::new(0xFFFF);
        trace.values[row * WIDTH + FMAX + 1] = F::new(0xFFFF);
    }
    {
        let row = 3 * h - 1;
        let fee_lo = trace.values[row * WIDTH + FEE_LO].as_canonical_u32();
        let fee_hi = trace.values[row * WIDTH + FEE_HI].as_canonical_u32();
        for kk in 0..16 {
            trace.values[row * WIDTH + FMAXB + kk] = F::one();
            trace.values[row * WIDTH + FMAXB + 16 + kk] = F::one();
            trace.values[row * WIDTH + FEEB + kk] = F::from_bool((fee_lo >> kk) & 1 == 1);
            trace.values[row * WIDTH + FEEB + 16 + kk] = F::from_bool((fee_hi >> kk) & 1 == 1);
        }
        let (dlo, b1) = (0xFFFFi64 - fee_lo as i64, 0i64);
        let (dhi, b2) = (0xFFFFi64 - fee_hi as i64 - b1, 0i64);
        for kk in 0..16 {
            trace.values[row * WIDTH + FDB + kk] = F::from_bool(((dlo as u64) >> kk) & 1 == 1);
            trace.values[row * WIDTH + FDB + 16 + kk] = F::from_bool(((dhi as u64) >> kk) & 1 == 1);
        }
        trace.values[row * WIDTH + FCB1] = F::zero();
        trace.values[row * WIDTH + FCB2] = F::zero();
    }

    let mut pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &[msg], block_height);
    for i in 0..12 {
        pis[3 * 12 + 6 + i] = op_digest[i];
        pis[6 * 12 + 6 + i] = msgd[i];
    }

    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_err(),
        "FIXED: STXSW≡0 (degenerate reset-disable) is UNPROVABLE — the derived pin restores the lower bound"
    );
}
