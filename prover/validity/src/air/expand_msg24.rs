//! In-circuit seed to message expansion, the weld between a reconstructed digest seed and the
//! message the signatures sign.
//! Reproduces `digest_w24::expand_seed_to_message`: one width-24 permutation of
//! `[seed(12) ‖ DOM_DIGEST ‖ 0^11]`, where the 16 message words are the low 16 bits of the first 16
//! output lanes. Without it, the extracted fee and expiry are not bound to the signed transaction.
//! Soundness: each lane is split as `msg(16 bits) + high(15 bits)·2^16`, both range-checked. The split
//! is unique only with a no-wrap pin, because over KoalaBear (`p = 2^31 − 2^24 + 1`) the sum can wrap
//! and give a second decomposition. Per-lane witnesses `z` (top 7 bits all one, forced by an inverse
//! witness) and the constraint `z · low24 = 0` admit only the canonical split.
//! Public inputs: seed(12) ‖ message(16).

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::{AbstractField, Field};
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::digest_w24::{expand_seed_to_message, DOM_DIGEST, MSG_WORDS};
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, pend_out, perm_block, Consts24, Word12, N2, PB2, W2, ZERO12};

const SEED: usize = 0;
const PERM: usize = SEED + N2;
const LANES: usize = PERM + PB2;
const PER_LANE: usize = 16 + 15 + 2;
pub const WIDTH: usize = LANES + MSG_WORDS * PER_LANE;
pub const PI_LEN: usize = N2 + MSG_WORDS;

#[inline]
fn msg_bits(i: usize) -> usize {
    LANES + i * PER_LANE
}
#[inline]
fn high_bits(i: usize) -> usize {
    LANES + i * PER_LANE + 16
}
#[inline]
fn nowrap_z(i: usize) -> usize {
    LANES + i * PER_LANE + 31
}
#[inline]
fn nowrap_inv(i: usize) -> usize {
    LANES + i * PER_LANE + 32
}

/// Builds the trace expanding `seed` into its 16 message words; `height` must be a power of two.
pub fn build_trace(c: &Consts24, seed: &Word12, height: usize) -> RowMajorMatrix<F> {
    use p3_field::PrimeField32;
    assert!(height.is_power_of_two());
    let mut input = [F::zero(); W2];
    input[..N2].copy_from_slice(seed);
    input[N2] = F::new(DOM_DIGEST);
    let (block, _) = perm_block(c, &input);
    let mut row = [F::zero(); WIDTH];
    row[SEED..SEED + N2].copy_from_slice(seed);
    row[PERM..PERM + PB2].copy_from_slice(&block);
    for i in 0..MSG_WORDS {
        let lane = block[pend_out(i)].as_canonical_u32();
        let msg = lane & 0xFFFF;
        let high = lane >> 16;
        for k in 0..16 {
            row[msg_bits(i) + k] = F::from_bool((msg >> k) & 1 == 1);
        }
        for k in 0..15 {
            row[high_bits(i) + k] = F::from_bool((high >> k) & 1 == 1);
        }
        let top = (high >> 8).count_ones();
        row[nowrap_z(i)] = F::from_bool(top == 7);
        row[nowrap_inv(i)] = if top == 7 { F::zero() } else { F::new(7 - top).inverse() };
    }
    let native = expand_seed_to_message(c, seed);
    debug_assert!((0..MSG_WORDS).all(|i| {
        let m: u32 = (0..16).map(|k| ((row[msg_bits(i) + k] == F::one()) as u32) << k).sum();
        F::new(m) == native[i]
    }), "in-circuit message == native expand_seed_to_message");
    let _ = ZERO12;
    let mut values = Vec::with_capacity(height * WIDTH);
    for _ in 0..height {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct ExpandMsg24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for ExpandMsg24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for ExpandMsg24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let pis_e: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..PI_LEN).map(|i| pis[i].into()).collect()
        };

        for i in 0..N2 {
            builder.assert_eq(l(SEED + i), pis_e[i].clone());
        }
        let input: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 {
                l(SEED + i)
            } else if i == N2 {
                AB::Expr::from_canonical_u32(DOM_DIGEST)
            } else {
                AB::Expr::zero()
            }
        });
        let _ = emit_perm(builder, &self.c, input, PERM, &l);

        let recon = |b: &mut AB, base: usize, n: usize| -> AB::Expr {
            let mut acc = AB::Expr::zero();
            for k in 0..n {
                let bit = l(base + k);
                b.assert_zero(bit.clone() * (bit.clone() - AB::Expr::one()));
                acc += bit * AB::Expr::from_canonical_u32(1 << k);
            }
            acc
        };
        let two16 = AB::Expr::from_canonical_u32(1 << 16);
        for i in 0..MSG_WORDS {
            let lane = l(PERM + pend_out(i));
            let msg = recon(builder, msg_bits(i), 16);
            let high = recon(builder, high_bits(i), 15);
            builder.assert_eq(lane, msg.clone() + high * two16.clone());
            let mut top = AB::Expr::zero();
            for k in 8..15 { top += l(high_bits(i) + k); }
            let mut low24 = msg.clone();
            for k in 0..8 { low24 += l(high_bits(i) + k) * AB::Expr::from_canonical_u32(1 << (16 + k)); }
            let z = l(nowrap_z(i));
            builder.assert_zero(z.clone() * (z.clone() - AB::Expr::one()));
            builder.assert_zero((AB::Expr::from_canonical_u32(7) - top) * l(nowrap_inv(i)) - (AB::Expr::one() - z.clone()));
            builder.assert_zero(z * low24);
            builder.assert_eq(msg, pis_e[N2 + i].clone());
        }
    }
}

/// Builds the public inputs: the seed followed by its expanded message words.
pub fn public_inputs(c: &Consts24, seed: &Word12) -> Vec<F> {
    let mut v = seed.to_vec();
    v.extend_from_slice(&expand_seed_to_message(c, seed));
    v
}
