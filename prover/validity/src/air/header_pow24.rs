//! Wrap-lane header proof-of-work AIR (non-production, single-compression variant).
//! It computes Blake3(pow_digest) in one compression, which differs from the consensus hashPow:
//! the consensus rule is the combiner Blake3(DOM_POW_OUTER|len|header prefix|pow_digest) of
//! `def:pow`, recomputed in the fold direct lane. This AIR serves the wrap-versus-direct comparison.
//! One row per header proves `hashPow = Blake3(pow_digest)` and `hashPow <= target` (`def:powdigest`,
//! `def:pow`): an embedded Blake3 compression, a left fold of the `pow_words` down to the 12-limb
//! digest, per-limb canonicity helpers, and a 256-step MSB-first comparison scan.
//! Welds: each Blake3 message word must be the canonical 32-bit encoding of its digest limb (else
//! `limb + p` would allow fake PoW; see `def:word`), and the Blake3 mode inputs are pinned.
//! Public inputs: pow_words limbs (120), target bits MSB-first (256), hashPow 16-bit groups (16).

use core::borrow::Borrow;

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_blake3_air::{generate_trace_rows_with_params, Blake3Air, Blake3Cols, IV, NUM_BLAKE3_COLS};
use p3_field::{AbstractField, Field, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::header::{blake3_256, pow_digest_bytes, Header, POW_DIGEST_LEN, POW_WORDS};
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_block, Consts24, Word12, N2, PB2, W2};

// spec: def:pow
/// Blake3 flags of a single-block root compression: chunk start, chunk end, root.
pub const FLAGS: u32 = 0x0B;
// spec: def:powdigest
/// Number of Poseidon2 permutations in the pow digest fold.
pub const NFOLD: usize = POW_WORDS - 1;
const HIGH_MAX: u32 = 0x7f;

pub const FOLD: usize = NUM_BLAKE3_COLS;
pub const CANON: usize = FOLD + NFOLD * PB2;
pub const CMP_DEC: usize = CANON + 2 * N2;
pub const CMP_LTR: usize = CMP_DEC + 256;
pub const WIDTH: usize = CMP_LTR + 256;

pub const PI_WORDS: usize = 0;
pub const PI_TARGET: usize = POW_WORDS * N2;
pub const PI_HASH: usize = PI_TARGET + 256;
pub const NUM_PIS: usize = PI_HASH + 16;

#[inline]
fn be_bit(bytes: &[u8; 32], s: usize) -> bool {
    (bytes[s / 8] >> (7 - (s % 8))) & 1 == 1
}

#[inline]
fn le_bit(bytes: &[u8; 32], s: usize) -> bool {
    (bytes[31 - s / 8] >> (7 - (s % 8))) & 1 == 1
}

/// Builds the public inputs for a header whose pow digest hashes to `hash` under `target`.
pub fn public_inputs(words: &[Word12; POW_WORDS], target: &[u8; 32], hash: &[u8; 32]) -> Vec<F> {
    let mut v = Vec::with_capacity(NUM_PIS);
    for w in words {
        v.extend_from_slice(w);
    }
    for s in 0..256 {
        v.push(F::from_bool(be_bit(target, s)));
    }
    for g in 0..16 {
        v.push(F::from_canonical_u32(hash[2 * g] as u32 | (hash[2 * g + 1] as u32) << 8));
    }
    v
}

/// Builds the trace from the fold input and explicit Blake3 message words, returning it with the hash.
pub fn build_trace_from_parts(
    c: &Consts24,
    words: &[Word12; POW_WORDS],
    msg12: &[u32; N2],
    target: &[u8; 32],
    rows: usize,
) -> (RowMajorMatrix<F>, [u8; 32]) {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];

    // spec: def:powdigest
    let mut acc: Word12 = words[0];
    for step in 0..NFOLD {
        let mut input = [F::zero(); W2];
        input[..N2].copy_from_slice(&acc);
        input[N2..].copy_from_slice(&words[step + 1]);
        let (blk, out) = perm_block(c, &input);
        row[FOLD + step * PB2..FOLD + (step + 1) * PB2].copy_from_slice(&blk);
        acc = out;
    }

    let mut input24 = [0u32; 24];
    input24[..N2].copy_from_slice(msg12);
    for i in 0..8 {
        input24[16 + i] = (IV[i][0] as u32) | ((IV[i][1] as u32) << 16);
    }
    let bt = generate_trace_rows_with_params::<F>(vec![input24], 0, POW_DIGEST_LEN as u32, FLAGS, 0);
    row[..NUM_BLAKE3_COLS].copy_from_slice(&bt.values[..NUM_BLAKE3_COLS]);

    for i in 0..N2 {
        let high = msg12[i] >> 24;
        if high == HIGH_MAX {
            row[CANON + 2 * i] = F::one();
            row[CANON + 2 * i + 1] = F::zero();
        } else {
            row[CANON + 2 * i] = F::zero();
            row[CANON + 2 * i + 1] =
                (F::from_canonical_u32(high) - F::from_canonical_u32(HIGH_MAX)).inverse();
        }
    }

    let mut msg_bytes = [0u8; POW_DIGEST_LEN];
    for i in 0..N2 {
        msg_bytes[i * 4..i * 4 + 4].copy_from_slice(&msg12[i].to_le_bytes());
    }
    let hash = blake3_256(&msg_bytes);
    let (mut decided, mut lt) = (false, false);
    for s in 0..256 {
        let (hb, tb) = (le_bit(&hash, s), be_bit(target, s));
        if !decided && hb != tb {
            decided = true;
            lt = !hb && tb;
        }
        row[CMP_DEC + s] = F::from_bool(decided);
        row[CMP_LTR + s] = F::from_bool(lt);
    }

    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    (RowMajorMatrix::new(values, WIDTH), hash)
}

// spec: def:powdigest
/// Builds the honest trace for a header, or `None` if its pow digest is invalid.
pub fn build_trace(
    c: &Consts24,
    h: &Header,
    target: &[u8; 32],
    rows: usize,
) -> Option<(RowMajorMatrix<F>, [u8; 32])> {
    let words = h.pow_words()?;
    let digest = h.pow_digest(c).expect("pow_words succeeded");
    let msg12: [u32; N2] = core::array::from_fn(|i| digest[i].as_canonical_u32());
    debug_assert_eq!(
        blake3_256(&pow_digest_bytes(&digest)),
        build_trace_from_parts(c, &words, &msg12, target, 1).1
    );
    Some(build_trace_from_parts(c, &words, &msg12, target, rows))
}

pub struct HeaderPow24Air {
    pub c: Consts24,
}

impl<F2: Field> BaseAir<F2> for HeaderPow24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for HeaderPow24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pis = builder.public_values();
        let word_pi: Vec<AB::Expr> = (0..POW_WORDS * N2).map(|i| pis[PI_WORDS + i].into()).collect();
        let target_pi: Vec<AB::Expr> = (0..256).map(|i| pis[PI_TARGET + i].into()).collect();
        let hash_pi: Vec<AB::Expr> = (0..16).map(|i| pis[PI_HASH + i].into()).collect();
        let one = AB::Expr::one();

        let blake: &Blake3Cols<AB::Var> = local[..NUM_BLAKE3_COLS].borrow();
        Blake3Air {}.eval_cols(builder, blake);

        let l = |i: usize| -> AB::Expr { local[i].into() };

        // spec: def:powdigest
        let mut acc: Vec<AB::Expr> = word_pi[..N2].to_vec();
        for step in 0..NFOLD {
            let state: [AB::Expr; W2] = core::array::from_fn(|i| {
                if i < N2 {
                    acc[i].clone()
                } else {
                    word_pi[(step + 1) * N2 + (i - N2)].clone()
                }
            });
            acc = emit_perm(builder, &self.c, state, FOLD + step * PB2, &l).to_vec();
        }

        for i in 0..N2 {
            let bits = &blake.inputs[i];
            let mut v = AB::Expr::zero();
            let mut low = AB::Expr::zero();
            let mut high = AB::Expr::zero();
            for j in 0..31 {
                let bj: AB::Expr = bits[j].into();
                v += bj.clone() * AB::Expr::from(F::from_canonical_u32(1u32 << j));
                if j < 24 {
                    low += bj;
                } else {
                    high += bj * AB::Expr::from(F::from_canonical_u32(1u32 << (j - 24)));
                }
            }
            builder.assert_zero(bits[31]);
            builder.assert_eq(v, acc[i].clone());
            let is_max = l(CANON + 2 * i);
            let inv = l(CANON + 2 * i + 1);
            builder.assert_bool(is_max.clone());
            let d = high - AB::Expr::from(F::from_canonical_u32(HIGH_MAX));
            builder.assert_zero(is_max.clone() * d.clone());
            builder.assert_eq(d * inv, one.clone() - is_max.clone());
            builder.assert_zero(is_max * low);
        }
        for i in N2..16 {
            for j in 0..32 {
                builder.assert_zero(blake.inputs[i][j]);
            }
        }

        for x in 0..2 {
            for y in 0..4 {
                let word = (IV[4 * x + y][0] as u32) | ((IV[4 * x + y][1] as u32) << 16);
                for j in 0..32 {
                    builder.assert_eq(
                        blake.chaining_values[x][y][j],
                        AB::Expr::from(F::from_bool((word >> j) & 1 == 1)),
                    );
                }
            }
        }
        for j in 0..32 {
            builder.assert_zero(blake.counter_low[j]);
            builder.assert_zero(blake.counter_hi[j]);
            builder.assert_eq(
                blake.block_len[j],
                AB::Expr::from(F::from_bool((POW_DIGEST_LEN as u32 >> j) & 1 == 1)),
            );
            builder.assert_eq(
                blake.flags[j],
                AB::Expr::from(F::from_bool((FLAGS >> j) & 1 == 1)),
            );
        }

        for g in 0..16 {
            let (w, h) = (g / 2, g % 2);
            let bits = &blake.outputs[w / 4][w % 4];
            let mut v = AB::Expr::zero();
            for j in 0..16 {
                let bj: AB::Expr = bits[16 * h + j].into();
                v += bj * AB::Expr::from(F::from_canonical_u32(1u32 << j));
            }
            builder.assert_eq(v, hash_pi[g].clone());
        }

        // spec: def:pow
        let mut prev_dec = AB::Expr::zero();
        let mut prev_ltr = AB::Expr::zero();
        for s in 0..256 {
            let byte = 31 - s / 8;
            let (w, k) = (byte / 4, byte % 4);
            let hb: AB::Expr = blake.outputs[w / 4][w % 4][8 * k + 7 - (s % 8)].into();
            let tb = target_pi[s].clone();
            builder.assert_bool(tb.clone());
            let dec = l(CMP_DEC + s);
            let ltr = l(CMP_LTR + s);
            builder.assert_bool(dec.clone());
            builder.assert_bool(ltr.clone());
            let diff = (hb.clone() - tb.clone()) * (hb.clone() - tb.clone());
            let undecided = one.clone() - prev_dec.clone();
            builder.assert_eq(dec.clone(), prev_dec.clone() + undecided.clone() * diff);
            let lt_here = (one.clone() - hb) * tb;
            builder.assert_eq(ltr.clone(), prev_ltr.clone() + undecided * lt_here);
            prev_dec = dec;
            prev_ltr = ltr;
        }
        builder.assert_zero(prev_dec * (one - prev_ltr));
    }
}
