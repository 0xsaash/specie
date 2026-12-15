//! Amortized in-circuit `tx_message(seed)`, the core of the transaction-expiry weld.
//! Reproduces `multi_wots_batch24::tx_message`: expand the seed to 16 message words with one
//! permutation, then fold them into a 12-lane accumulator with `macc = h2(macc, [word, 0^11])`.
//! The 16-step fold uses one permutation per row instead of 16 unrolled ones, so using it in
//! `block_tx24` costs about two permutation blocks.
//! Layout: row 0 expands; each of the next 16 transitions folds the front lane's low 16 bits into
//! MACC and shifts the lane list left; from row 16 on MACC holds `tx_message`.
//! Public inputs: seed(12) | tx_message(12).
//! The split lane = word + high*2^16 carries a no-wrap pin (MWZ/MWINV) because 2^31 exceeds the
//! field modulus, so the split alone would not force `word` to be the low 16 bits.

use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir, PairBuilder};
use p3_field::{AbstractField, Field};
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::air::multi_wots_batch24::tx_message;
use crate::digest_w24::{expand_seed_to_message, DOM_DIGEST, MSG_WORDS};
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, pend_out, perm_block, Consts24, Word12, N2, PB2, W2, ZERO12};

const SEED: usize = 0;
const MEXP: usize = SEED + N2;
const MLANES: usize = MEXP + PB2;
const MWLO: usize = MLANES + MSG_WORDS;
const MWHI: usize = MWLO + 16;
const MWZ: usize = MWHI + 15;
const MWINV: usize = MWZ + 1;
const MACC: usize = MWINV + 1;
const MFOLD: usize = MACC + N2;
pub const WIDTH: usize = MFOLD + PB2;
pub const PI_LEN: usize = N2 + N2;

const LFOLD: usize = 0;
const PRE: usize = 1;

pub struct TxMsgFold24Air {
    pub c: Consts24,
    pub height: usize,
}

impl BaseAir<F> for TxMsgFold24Air {
    fn width(&self) -> usize {
        WIDTH
    }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let mut v = vec![F::zero(); self.height * PRE];
        for r in 0..MSG_WORDS {
            v[r * PRE + LFOLD] = F::one();
        }
        Some(RowMajorMatrix::new(v, PRE))
    }
}

pub fn build_trace(c: &Consts24, seed: &Word12, height: usize) -> RowMajorMatrix<F> {
    use p3_field::PrimeField32;
    assert!(height.is_power_of_two() && height > MSG_WORDS);
    let words = expand_seed_to_message(c, seed);

    let mut exp_in = [F::zero(); W2];
    exp_in[..N2].copy_from_slice(seed);
    exp_in[N2] = F::new(DOM_DIGEST);
    let (exp_block, _) = perm_block(c, &exp_in);
    let lanes: [u32; MSG_WORDS] = core::array::from_fn(|i| exp_block[pend_out(i)].as_canonical_u32());

    let mut v = vec![F::zero(); height * WIDTH];
    let mut macc = ZERO12;
    let mut cur_lanes: [u32; MSG_WORDS] = lanes;
    for row in 0..height {
        let b = row * WIDTH;
        v[b + SEED..b + SEED + N2].copy_from_slice(seed);
        v[b + MEXP..b + MEXP + PB2].copy_from_slice(&exp_block);
        for i in 0..MSG_WORDS {
            v[b + MLANES + i] = F::new(cur_lanes[i]);
        }
        v[b + MACC..b + MACC + N2].copy_from_slice(&macc);
        let lane = cur_lanes[0];
        let word = lane & 0xFFFF;
        let high = lane >> 16;
        for k in 0..16 {
            v[b + MWLO + k] = F::from_bool((word >> k) & 1 == 1);
        }
        for k in 0..15 {
            v[b + MWHI + k] = F::from_bool((high >> k) & 1 == 1);
        }
        let top = (high >> 8).count_ones();
        v[b + MWZ] = F::from_bool(top == 7);
        v[b + MWINV] = if top == 7 { F::zero() } else { F::new(7 - top).inverse() };
        let mut fin = [F::zero(); W2];
        fin[..N2].copy_from_slice(&macc);
        fin[N2] = F::new(word);
        let (fblock, fout) = perm_block(c, &fin);
        v[b + MFOLD..b + MFOLD + PB2].copy_from_slice(&fblock);
        if row < MSG_WORDS {
            macc = fout;
            let mut nxt = [0u32; MSG_WORDS];
            nxt[..MSG_WORDS - 1].copy_from_slice(&cur_lanes[1..]);
            cur_lanes = nxt;
        }
    }
    debug_assert_eq!(
        core::array::from_fn::<F, N2, _>(|i| v[(height - 1) * WIDTH + MACC + i]),
        tx_message(c, seed),
        "threaded fold == native tx_message"
    );
    let _ = (words, ZERO12);
    RowMajorMatrix::new(v, WIDTH)
}

pub fn public_inputs(c: &Consts24, seed: &Word12) -> Vec<F> {
    let mut v = seed.to_vec();
    v.extend_from_slice(&tx_message(c, seed));
    v
}

impl<AB: AirBuilderWithPublicValues<F = F> + PairBuilder> Air<AB> for TxMsgFold24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let lfold: AB::Expr = {
            let p = builder.preprocessed();
            let s = p.row_slice(0);
            s[LFOLD].into()
        };
        let pis: Vec<AB::Expr> = (0..PI_LEN).map(|i| builder.public_values()[i].into()).collect();

        for i in 0..N2 {
            builder.assert_eq(l(SEED + i), pis[i].clone());
        }

        let exp_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 {
                l(SEED + i)
            } else if i == N2 {
                AB::Expr::from_canonical_u32(DOM_DIGEST)
            } else {
                AB::Expr::zero()
            }
        });
        let _ = emit_perm(builder, &self.c, exp_in, MEXP, &l);
        for i in 0..MSG_WORDS {
            builder.when_first_row().assert_eq(l(MLANES + i), l(MEXP + pend_out(i)));
        }
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(MACC + i));
        }

        let recon = |b: &mut AB, base: usize, n: usize| -> AB::Expr {
            let mut acc = AB::Expr::zero();
            for k in 0..n {
                let bit = l(base + k);
                b.assert_zero(bit.clone() * (bit.clone() - AB::Expr::one()));
                acc += bit * AB::Expr::from_canonical_u32(1 << k);
            }
            acc
        };
        let word = recon(builder, MWLO, 16);
        let high = recon(builder, MWHI, 15);
        builder.assert_eq(l(MLANES), word.clone() + high * AB::Expr::from_canonical_u32(1 << 16));
        {
            let mut top = AB::Expr::zero();
            for k in 8..15 { top += l(MWHI + k); }
            let mut low24 = word.clone();
            for k in 0..8 { low24 += l(MWHI + k) * AB::Expr::from_canonical_u32(1 << (16 + k)); }
            let z = l(MWZ);
            builder.assert_zero(z.clone() * (z.clone() - AB::Expr::one()));
            builder.assert_zero((AB::Expr::from_canonical_u32(7) - top) * l(MWINV) - (AB::Expr::one() - z.clone()));
            // With S = popcount of high bits 8..14: S = 7 forces MWZ = 1 and then low24 = 0,
            // which is exactly `word + high*2^16 < p`.
            builder.assert_zero(z * low24);
        }

        let fin: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 {
                l(MACC + i)
            } else if i == N2 {
                word.clone()
            } else {
                AB::Expr::zero()
            }
        });
        let fout = emit_perm(builder, &self.c, fin, MFOLD, &l);

        for i in 0..N2 {
            builder
                .when_transition()
                .assert_zero(lfold.clone() * (next[MACC + i].into() - fout[i].clone()));
            builder
                .when_transition()
                .assert_zero((AB::Expr::one() - lfold.clone()) * (next[MACC + i].into() - l(MACC + i)));
        }
        for i in 0..MSG_WORDS {
            let shifted = if i + 1 < MSG_WORDS { l(MLANES + i + 1) } else { AB::Expr::zero() };
            builder
                .when_transition()
                .assert_zero(lfold.clone() * (next[MLANES + i].into() - shifted));
            builder
                .when_transition()
                .assert_zero((AB::Expr::one() - lfold.clone()) * (next[MLANES + i].into() - l(MLANES + i)));
        }

        for i in 0..N2 {
            builder.when_last_row().assert_eq(l(MACC + i), pis[N2 + i].clone());
        }
    }
}

/// Column offsets of the front-lane split and its no-wrap witnesses, exposed so tests can forge them.
pub const MLANES_COL: usize = MLANES;
pub const MWLO_COL: usize = MWLO;
pub const MWHI_COL: usize = MWHI;
pub const MWZ_COL: usize = MWZ;
pub const MWINV_COL: usize = MWINV;

#[cfg(test)]
mod no_wrap_pin_tests {
    #[test]
    fn the_pin_admits_exactly_the_values_below_p() {
        const P: u64 = 2_130_706_433;
        let mut admitted_and_below = 0u64;
        let mut seen_rejected = 0u64;
        for high in 0u64..(1 << 15) {
            for word in [0u64, 1, 0x1234, 0xFFFE, 0xFFFF] {
                let s = (high >> 8).count_ones();
                let low24 = word + (high & 0xFF) * (1 << 16);
                assert!(low24 < (1 << 24), "low24 must fit 24 bits: {low24}");
                let pin_ok = s != 7 || low24 == 0;
                let below_p = word + high * (1 << 16) < P;
                assert_eq!(pin_ok, below_p,
                           "the pin and `< p` must coincide at (word={word}, high={high})");
                if pin_ok { admitted_and_below += 1 } else { seen_rejected += 1 }
            }
        }
        assert!(seen_rejected > 0, "the pin rejected nothing — the control proves nothing");
        assert!(admitted_and_below > 0, "the pin admitted nothing");
        let (w, h) = ((5 + P) & 0xFFFF, (5 + P) >> 16);
        assert!(h < (1 << 15), "the alias pair's high must fit the split");
        assert_eq!(w + h * (1 << 16), 5 + P, "the alias pair is the stated one");
        let s = (h >> 8).count_ones();
        let low24 = w + (h & 0xFF) * (1 << 16);
        assert!(s == 7 && low24 != 0, "the named alias must be exactly what the pin rejects");
    }
}
