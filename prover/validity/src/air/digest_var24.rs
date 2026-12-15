//! Variable-shape in-circuit digest reconstruction, the production fold behind the fixed-shape
//! digest24 proof of concept.
//! A transaction has a variable number of inputs and outputs, so the reconstruction folds a variable
//! number of commitments in one fixed-width AIR using real-flags. This is the length-prefixed
//! Merkle-Damgard fold of `def:digest`: W0 commits the counts, fee, expiry and signing domain, and the
//! fold performs exactly `n_in + n_out` real steps; a padded slot passes the accumulator through.
//! MAX_IN/MAX_OUT are small bounds here; the logic is identical at the consensus caps.
//! Public inputs: fee(2) expiry(2) counts(2) domain(4) ‖ commitments ‖ dig(12). Padded slots are
//! unconstrained and must be the zero Word by convention.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::digest_w24::{fee_hi, fee_lo, seed, DOM_DIGEST};
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, Consts24, Word12, N2, PB2, W2, ZERO12};

pub const MAX_IN: usize = 4;
pub const MAX_OUT: usize = 4;
pub const M: usize = MAX_IN + MAX_OUT;

const FLO: usize = 0;
const FHI: usize = 1;
const ELO: usize = 2;
const EHI: usize = 3;
const NIN: usize = 4;
const NOUT: usize = 5;
const DOMC: usize = 6;
const REAL: usize = DOMC + 4;
const CW: usize = REAL + M;
const PERM: usize = CW + M * N2;
const ACC: usize = PERM + M * PB2;
pub const WIDTH: usize = ACC + M * N2;
/// Offset of the real-flag columns in the main trace.
pub const REAL_COL: usize = REAL;
// Exported so consumers never hardcode the offset: a stale offset compares the wrong slice
// while the proof still verifies.
/// Offset of the `dig` public input within the public-input vector.
pub const PI_DIG: usize = 10 + M * N2;
pub const PI_LEN: usize = 10 + M * N2 + N2;

#[inline]
fn cw_at(k: usize) -> usize {
    CW + k * N2
}
#[inline]
fn perm_at(k: usize) -> usize {
    PERM + k * PB2
}
#[inline]
fn acc_at(k: usize) -> usize {
    ACC + k * N2
}

/// Builds the trace for `n_in` real inputs and `n_out` real outputs, padding unused slots.
pub fn build_trace(
    consts: &Consts24,
    fee: u64,
    expiry: u64,
    n_in: usize,
    n_out: usize,
    c: &[Word12; M],
    height: usize,
) -> RowMajorMatrix<F> {
    assert!(height.is_power_of_two() && n_in <= MAX_IN && n_out <= MAX_OUT);
    let real = |k: usize| -> bool { if k < MAX_IN { k < n_in } else { k - MAX_IN < n_out } };
    let mut row = [F::zero(); WIDTH];
    row[FLO] = F::new(fee_lo(fee));
    row[FHI] = F::new(fee_hi(fee));
    row[ELO] = F::new(fee_lo(expiry));
    row[EHI] = F::new(fee_hi(expiry));
    row[NIN] = F::from_canonical_usize(n_in);
    row[NOUT] = F::from_canonical_usize(n_out);
    for (k, d) in crate::signing_domain::trace_signing_domain().iter().enumerate() { row[DOMC + k] = F::new(*d); }
    for k in 0..M {
        row[REAL + k] = F::from_bool(real(k));
        row[cw_at(k)..cw_at(k) + N2].copy_from_slice(&c[k]);
    }
    let dom = crate::signing_domain::trace_signing_domain();
    let mut w0 = ZERO12;
    w0[0] = F::new(DOM_DIGEST);
    w0[1] = F::new(crate::digest_w24::TX_VERSION_V1);
    w0[2] = F::from_canonical_usize(n_in);
    w0[3] = F::from_canonical_usize(n_out);
    w0[4] = F::new(fee_lo(fee));
    w0[5] = F::new(fee_hi(fee));
    w0[6] = F::new(fee_lo(expiry));
    w0[7] = F::new(fee_hi(expiry));
    for (k, d) in dom.iter().enumerate() { w0[8 + k] = F::new(*d); }
    let mut acc = w0;
    for k in 0..M {
        let mut input = [F::zero(); W2];
        input[..N2].copy_from_slice(&acc);
        input[N2..].copy_from_slice(&c[k]);
        let (block, out) = crate::poseidon2_w24::perm_block(consts, &input);
        row[perm_at(k)..perm_at(k) + PB2].copy_from_slice(&block);
        if real(k) {
            acc = out;
        }
        row[acc_at(k)..acc_at(k) + N2].copy_from_slice(&acc);
    }
    let cin: Vec<Word12> = (0..n_in).map(|k| c[k]).collect();
    let cout: Vec<Word12> = (0..n_out).map(|k| c[MAX_IN + k]).collect();
    debug_assert_eq!(acc, seed(consts, &cin, &cout, fee, expiry, crate::signing_domain::trace_signing_domain()), "var fold == native seed");
    let mut values = Vec::with_capacity(height * WIDTH);
    for _ in 0..height {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct DigestVar24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for DigestVar24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for DigestVar24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let pis_e: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..PI_LEN).map(|i| pis[i].into()).collect()
        };
        let one = AB::Expr::one();
        let dig_base = PI_DIG;

        builder.assert_eq(l(FLO), pis_e[0].clone());
        builder.assert_eq(l(FHI), pis_e[1].clone());
        builder.assert_eq(l(ELO), pis_e[2].clone());
        builder.assert_eq(l(EHI), pis_e[3].clone());
        builder.assert_eq(l(NIN), pis_e[4].clone());
        builder.assert_eq(l(NOUT), pis_e[5].clone());
        for k in 0..4 { builder.assert_eq(l(DOMC + k), pis_e[6 + k].clone()); }
        for k in 0..M * N2 {
            builder.assert_eq(l(CW + k), pis_e[10 + k].clone());
        }

        for k in 0..M {
            let r = l(REAL + k);
            builder.assert_zero(r.clone() * (r - one.clone()));
        }
        for k in 0..MAX_IN - 1 {
            builder.assert_zero(l(REAL + k + 1) * (one.clone() - l(REAL + k)));
        }
        for k in 0..MAX_OUT - 1 {
            builder.assert_zero(l(REAL + MAX_IN + k + 1) * (one.clone() - l(REAL + MAX_IN + k)));
        }
        let mut si = AB::Expr::zero();
        for k in 0..MAX_IN {
            si += l(REAL + k);
        }
        builder.assert_eq(si, pis_e[4].clone());
        let mut so = AB::Expr::zero();
        for k in 0..MAX_OUT {
            so += l(REAL + MAX_IN + k);
        }
        builder.assert_eq(so, pis_e[5].clone());

        let w0: [AB::Expr; N2] = core::array::from_fn(|i| match i {
            0 => AB::Expr::from_canonical_u32(DOM_DIGEST),
            1 => AB::Expr::from_canonical_u32(crate::digest_w24::TX_VERSION_V1),
            2 => l(NIN),
            3 => l(NOUT),
            4 => l(FLO),
            5 => l(FHI),
            6 => l(ELO),
            7 => l(EHI),
            _ => l(DOMC + i - 8),
        });
        for k in 0..M {
            let prev = |i: usize| -> AB::Expr { if k == 0 { w0[i].clone() } else { l(acc_at(k - 1) + i) } };
            let input: [AB::Expr; W2] =
                core::array::from_fn(|i| if i < N2 { prev(i) } else { l(CW + k * N2 + (i - N2)) });
            let out = emit_perm(builder, &self.c, input, perm_at(k), &l);
            let r = l(REAL + k);
            for i in 0..N2 {
                let want = r.clone() * out[i].clone() + (one.clone() - r.clone()) * prev(i);
                builder.assert_eq(l(acc_at(k) + i), want);
            }
        }
        for i in 0..N2 {
            builder.assert_eq(l(acc_at(M - 1) + i), pis_e[dig_base + i].clone());
        }
    }
}

/// Builds the public-input vector for a given shape, including the folded `dig`.
pub fn public_inputs(consts: &Consts24, fee: u64, expiry: u64, n_in: usize, n_out: usize, c: &[Word12; M]) -> Vec<F> {
    let mut v = Vec::with_capacity(PI_LEN);
    v.push(F::new(fee_lo(fee)));
    v.push(F::new(fee_hi(fee)));
    v.push(F::new(fee_lo(expiry)));
    v.push(F::new(fee_hi(expiry)));
    v.push(F::from_canonical_usize(n_in));
    v.push(F::from_canonical_usize(n_out));
    for d in crate::signing_domain::trace_signing_domain() { v.push(F::new(d)); }
    for w in c.iter() {
        v.extend_from_slice(w);
    }
    let cin: Vec<Word12> = (0..n_in).map(|k| c[k]).collect();
    let cout: Vec<Word12> = (0..n_out).map(|k| c[MAX_IN + k]).collect();
    v.extend_from_slice(&seed(consts, &cin, &cout, fee, expiry, crate::signing_domain::trace_signing_domain()));
    v
}
