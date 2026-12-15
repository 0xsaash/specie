//! In-circuit reconstruction of the transaction digest seed.
//! It proves `dig = MD-fold(W0, C_in.., C_out..)` from the raw W0 fields (`fee_max`, `expiry_height`,
//! signing-domain limbs) and the per-tx commitments, so those limbs are bound to the signed digest.
//! block_tx24 binds `dig` through `MSGD` and extracts the W0 head limbs that drive the fee-ceiling
//! weld, the expiry check and the per-tx digest fold; this standalone gadget proves the same
//! reconstruction at a single worked-example shape (N_IN = N_OUT = 2), a `1 + N_IN + N_OUT` fold.
//! It reconstructs the seed Word12, not the expanded message.
//! Public inputs: fee_lo || fee_hi || expiry_lo || expiry_hi || domain(4) || C_in || C_out || dig(12).
//! fee_max and expiry_height are <= A_MAX (2x16-bit limbs), matching `digest_w24::struct_word`.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::digest_w24::{fee_hi, fee_lo, seed, struct_word, DOM_DIGEST};
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, hash_two_n12, Consts24, Word12, N2, PB2, W2};

/// Number of input commitments in the worked-example shape.
pub const N_IN: usize = 2;
/// Number of output commitments in the worked-example shape.
pub const N_OUT: usize = 2;
const N_FOLD: usize = N_IN + N_OUT;

const FLO: usize = 0;
const FHI: usize = 1;
const ELO: usize = 2;
const EHI: usize = 3;
const CIN: usize = 4;
const COUT: usize = CIN + N_IN * N2;
const DOM: usize = COUT + N_OUT * N2;
const PERM: usize = DOM + 4;
/// Trace width in columns.
pub const WIDTH: usize = PERM + N_FOLD * PB2;

/// Public-input offset of the digest Word; consumers must use it, not a literal.
pub const PI_DIG: usize = 8 + N_IN * N2 + N_OUT * N2;
/// Public-input length: fee(2), expiry(2), domain(4), commitments, digest(12).
pub const PI_LEN: usize = 4 + 4 + N_IN * N2 + N_OUT * N2 + N2;

#[inline]
fn perm_at(i: usize) -> usize {
    PERM + i * PB2
}

/// Builds the trace, natively reconstructing the digest seed as witness.
pub fn build_trace(
    c: &Consts24,
    fee: u64,
    expiry: u64,
    c_in: &[Word12; N_IN],
    c_out: &[Word12; N_OUT],
    height: usize,
) -> RowMajorMatrix<F> {
    assert!(height.is_power_of_two());
    let mut row = [F::zero(); WIDTH];
    row[FLO] = F::new(fee_lo(fee));
    row[FHI] = F::new(fee_hi(fee));
    row[ELO] = F::new(fee_lo(expiry));
    row[EHI] = F::new(fee_hi(expiry));
    let dom = crate::signing_domain::trace_signing_domain();
    for (k, d) in dom.iter().enumerate() { row[DOM + k] = F::new(*d); }
    for (k, w) in c_in.iter().enumerate() {
        row[CIN + k * N2..CIN + (k + 1) * N2].copy_from_slice(w);
    }
    for (k, w) in c_out.iter().enumerate() {
        row[COUT + k * N2..COUT + (k + 1) * N2].copy_from_slice(w);
    }
    let mut acc = struct_word(N_IN, N_OUT, fee, expiry, crate::signing_domain::trace_signing_domain());
    let mut fi = 0;
    for w in c_in.iter().chain(c_out.iter()) {
        let mut input = [F::zero(); W2];
        input[..N2].copy_from_slice(&acc);
        input[N2..].copy_from_slice(w);
        let (block, out) = crate::poseidon2_w24::perm_block(c, &input);
        row[perm_at(fi)..perm_at(fi) + PB2].copy_from_slice(&block);
        acc = out;
        fi += 1;
    }
    debug_assert_eq!(acc, seed(c, c_in, c_out, fee, expiry, crate::signing_domain::trace_signing_domain()), "trace dig == native seed");
    let mut values = Vec::with_capacity(height * WIDTH);
    for _ in 0..height {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

/// AIR proving the digest seed fold from W0 fields and commitments.
pub struct Digest24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for Digest24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for Digest24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let pis_e: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..PI_LEN).map(|i| pis[i].into()).collect()
        };
        let dig_base = PI_DIG;

        builder.assert_eq(l(FLO), pis_e[0].clone());
        builder.assert_eq(l(FHI), pis_e[1].clone());
        builder.assert_eq(l(ELO), pis_e[2].clone());
        builder.assert_eq(l(EHI), pis_e[3].clone());
        for k in 0..4 { builder.assert_eq(l(DOM + k), pis_e[4 + k].clone()); }
        for k in 0..N_IN * N2 {
            builder.assert_eq(l(CIN + k), pis_e[8 + k].clone());
        }
        for k in 0..N_OUT * N2 {
            builder.assert_eq(l(COUT + k), pis_e[8 + N_IN * N2 + k].clone());
        }

        let mut acc: [AB::Expr; N2] = core::array::from_fn(|i| match i {
            0 => AB::Expr::from_canonical_u32(DOM_DIGEST),
            1 => AB::Expr::from_canonical_u32(crate::digest_w24::TX_VERSION_V1),
            2 => AB::Expr::from_canonical_usize(N_IN),
            3 => AB::Expr::from_canonical_usize(N_OUT),
            4 => l(FLO),
            5 => l(FHI),
            6 => l(ELO),
            7 => l(EHI),
            _ => l(DOM + i - 8),
        });

        // spec: def:digest
        for fi in 0..N_FOLD {
            let coff = if fi < N_IN { CIN + fi * N2 } else { COUT + (fi - N_IN) * N2 };
            let input: [AB::Expr; W2] =
                core::array::from_fn(|i| if i < N2 { acc[i].clone() } else { l(coff + (i - N2)) });
            let out = emit_perm(builder, &self.c, input, perm_at(fi), &l);
            acc = out;
        }
        for i in 0..N2 {
            builder.assert_eq(acc[i].clone(), pis_e[dig_base + i].clone());
        }
    }
}

/// Assembles the public-input vector in the order build_trace's consumer must supply.
pub fn public_inputs(
    c: &Consts24,
    fee: u64,
    expiry: u64,
    c_in: &[Word12; N_IN],
    c_out: &[Word12; N_OUT],
) -> Vec<F> {
    let mut v = Vec::with_capacity(PI_LEN);
    v.push(F::new(fee_lo(fee)));
    v.push(F::new(fee_hi(fee)));
    v.push(F::new(fee_lo(expiry)));
    v.push(F::new(fee_hi(expiry)));
    for d in crate::signing_domain::trace_signing_domain() { v.push(F::new(d)); }
    for w in c_in.iter().chain(c_out.iter()) {
        v.extend_from_slice(w);
    }
    v.extend_from_slice(&seed(c, c_in, c_out, fee, expiry, crate::signing_domain::trace_signing_domain()));
    let _ = hash_two_n12;
    v
}
