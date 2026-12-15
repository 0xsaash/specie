//! Tests the no-wrap pin on the message lane of the block AIR (`MWZ`, `MWINV`).
//! A lane value v below 2^24 - 1 over KoalaBear (p = 2^31 - 2^24 + 1) also has a wrapped
//! decomposition of v + p, whose low 16 bits give a second admissible message word for the same
//! digest. The pin `MWZ * low24 = 0` admits only the canonical split.
//! The negative case signs a non-canonical message built from the wrapped word and rethreads the
//! accumulator so that only this pin can reject it. The digest is searched over the tx salt until
//! a lane is small. The mutation script `ci/mutants_block_tx24.py` neutralizes the pin, and this
//! test must then accept. Constraint-level check, no FRI.
mod common;
use common::constraint_rejects;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, MACC_COL, MFOLD_COL, MLANES_COL, MWHI_COL, MWINV_COL, MWLO_COL, MWZ_COL, SLO_SEG_COL, TXMSG_COL, WIDTH};
use specie_prover::digest_w24::{DOM_DIGEST, MSG_WORDS};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, pend_out, perm_block, Consts24, Word12, N2, W2, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use p3_field::{AbstractField, Field, PrimeField32};
use p3_matrix::Matrix;

const P: u64 = 0x7F00_0001;
const LANE0: usize = 2;
const NWORD: usize = MSG_WORDS;

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

fn segs_with_small_lane(c: &Consts24, emission: u64) -> (Vec<Seg>, usize, [u32; NWORD]) {
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_in = 700_000u64;
    for salt_seed in 0u64..4096 {
        let mut r = SmallRng::seed_from_u64(0xD1A6_0000 + salt_seed);
        let mut segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(c, 0) },
            Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
        ];
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        let seed = block::block_tx_dig_seeds(c, &segs, &[])[0];
        let mut input = [F::zero(); W2];
        input[..N2].copy_from_slice(&seed);
        input[N2] = F::new(DOM_DIGEST);
        let (blk, _) = perm_block(c, &input);
        let lanes: [u32; NWORD] = core::array::from_fn(|i| blk[pend_out(i)].as_canonical_u32());
        if let Some(i) = (0..NWORD).find(|&i| (lanes[i] as u64) < (1u64 << 24) - 1) {
            return (segs, i, lanes);
        }
    }
    panic!("no digest with a small lane in 4096 salts (expected ≈ 12% per digest)");
}

fn fold_words(c: &Consts24, words: &[u32; NWORD]) -> Word12 {
    let mut macc = ZERO12;
    for w in words {
        let mut word = [F::zero(); N2];
        word[0] = F::new(*w);
        macc = hash_two_n12(c, &macc, &word);
    }
    macc
}

fn lane_block(wrap: bool) -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>) {
    let c = Consts24::frozen();
    let depth = 30usize;
    let h = depth + 2;
    let emission = 50u64;
    let (mut segs, i, lanes) = segs_with_small_lane(&c, emission);
    let honest: [u32; NWORD] = core::array::from_fn(|k| lanes[k] & 0xFFFF);
    let mut words = honest;
    if wrap { words[i] = ((lanes[i] as u64 + P) & 0xFFFF) as u32; }
    let msg = fold_words(&c, &words);
    let msgs = vec![msg];
    let (mut trace, r_old, r_new) = block::build_trace_msgs(&c, depth, emission, &segs, &msgs);
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    if wrap {
        let v = trace.values.as_mut_slice();
        let base = 2 * h;
        let row = base + LANE0 + i;
        assert_eq!(v[row * WIDTH + SLO_SEG_COL], F::one(), "the output segment runs the lane");
        assert_eq!(v[row * WIDTH + MLANES_COL].as_canonical_u32(), lanes[i], "lane {i} is the front lane on its fold row");
        let w = lanes[i] as u64 + P;
        let (word, high) = ((w & 0xFFFF) as u32, (w >> 16) as u32);
        assert_eq!(high >> 8, 0x7F, "the wrapped high has its top 7 bits set");
        for kk in 0..16 { v[row * WIDTH + MWLO_COL + kk] = F::from_bool((word >> kk) & 1 == 1); }
        for kk in 0..15 { v[row * WIDTH + MWHI_COL + kk] = F::from_bool((high >> kk) & 1 == 1); }
        v[row * WIDTH + MWZ_COL] = F::one();
        v[row * WIDTH + MWINV_COL] = F::zero();
        let mut macc: Word12 = core::array::from_fn(|k| v[row * WIDTH + MACC_COL + k]);
        for j in i..=NWORD {
            let r = base + LANE0 + j;
            let wj = if j == i { word } else if j < NWORD { honest[j] } else { 0 };
            let mut fin = [F::zero(); W2];
            fin[..N2].copy_from_slice(&macc);
            fin[N2] = F::new(wj);
            let (fblock, fout) = perm_block(&c, &fin);
            v[r * WIDTH + MFOLD_COL..r * WIDTH + MFOLD_COL + fblock.len()].copy_from_slice(&fblock);
            if j < NWORD {
                macc = fout;
                v[(r + 1) * WIDTH + MACC_COL..(r + 1) * WIDTH + MACC_COL + N2].copy_from_slice(&macc);
            }
        }
        let lcmp = base + LANE0 + NWORD;
        let txmsg: Word12 = core::array::from_fn(|k| v[lcmp * WIDTH + TXMSG_COL + k]);
        assert_eq!(macc, txmsg, "the re-threaded lane meets the signed (non-canonical) message at LCMP");
    }
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c, depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    (air, trace, pis)
}

#[test]
fn honest_lane_block_with_a_small_lane_satisfies_every_constraint() {
    let (air, trace, pis) = lane_block(false);
    common::assert_unprovable!(constraint_rejects(&air, &trace, &pis), "the honest block (canonical split, MWZ = [top bits all one]) satisfies every constraint");
}

#[test]
fn wrapped_lane_decomposition_signed_as_the_message_is_rejected() {
    let (air, trace, pis) = lane_block(true);
    common::assert_rejects!(constraint_rejects(&air, &trace, &pis), "a lane value v < 2^24 − 1 decomposed as v + p (word = v + 1 mod 2^16) must be rejected: the 16+15-bit split is canonical only with the MWZ·low24 pin");
}

#[test]
fn nowrap_witness_matches_its_definition_on_every_row() {
    let (_, trace, _) = lane_block(false);
    let v = trace.values.as_slice();
    for row in 0..trace.height() {
        let b = row * WIDTH;
        let high: u32 = (0..15).map(|k| (v[b + MWHI_COL + k].as_canonical_u32()) << k).sum();
        let top = (high >> 8).count_ones();
        assert_eq!(v[b + MWZ_COL], F::from_bool(top == 7), "row {row}: MWZ");
        let expect_inv = if top == 7 { F::zero() } else { F::new(7 - top).inverse() };
        assert_eq!(v[b + MWINV_COL], expect_inv, "row {row}: MWINV");
    }
}
