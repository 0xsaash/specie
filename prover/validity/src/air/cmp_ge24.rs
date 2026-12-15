//! In-circuit `a >= b` for two values made of 2x16-bit limbs (each value <= A_MAX).
//! Used for `expiry >= height` and `realized <= fee_max`. It is the 2-limb borrow comparison of
//! block_tx24's fee floor compare, factored out: `d = a - b`, and the final borrow is 0 iff a >= b.
//! Soundness rests on range-checking every limb to 16 bits, which stops a non-canonical limb from
//! faking the order, and on boolean borrows.
//! The component verifies iff `a >= b`; an `a < b` trace is unprovable.
//! Public inputs: a_lo || a_hi || b_lo || b_hi.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;

const ABL: usize = 0;
const ABH: usize = ABL + 16;
const BBL: usize = ABH + 16;
const BBH: usize = BBL + 16;
const DBL: usize = BBH + 16;
const DBH: usize = DBL + 16;
const CB1: usize = DBH + 16;
const CB2: usize = CB1 + 1;
/// Trace width in columns.
pub const WIDTH: usize = CB2 + 1;
/// Number of public inputs: the four 16-bit limbs of a and b.
pub const PI_LEN: usize = 4;

fn put16(v: &mut [F], base: usize, val: u32) {
    for k in 0..16 {
        v[base + k] = F::from_bool((val >> k) & 1 == 1);
    }
}

/// Builds a trace proving (a_lo,a_hi) >= (b_lo,b_hi); a < b leaves it unprovable.
pub fn build_trace(a_lo: u32, a_hi: u32, b_lo: u32, b_hi: u32, height: usize) -> RowMajorMatrix<F> {
    assert!(height.is_power_of_two());
    let mut row = [F::zero(); WIDTH];
    put16(&mut row, ABL, a_lo);
    put16(&mut row, ABH, a_hi);
    put16(&mut row, BBL, b_lo);
    put16(&mut row, BBH, b_hi);
    let t = a_lo as i64 - b_lo as i64;
    let (dlo, b1) = if t >= 0 { (t, 0i64) } else { (t + 65536, 1) };
    let t2 = a_hi as i64 - b_hi as i64 - b1;
    let (dhi, b2) = if t2 >= 0 { (t2, 0i64) } else { (t2 + 65536, 1) };
    put16(&mut row, DBL, dlo as u32);
    put16(&mut row, DBH, dhi as u32);
    row[CB1] = F::from_bool(b1 == 1);
    row[CB2] = F::from_bool(b2 == 1);
    let mut values = Vec::with_capacity(height * WIDTH);
    for _ in 0..height {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

/// AIR proving a >= b over 2x16-bit limbs.
pub struct CmpGe24Air;

impl<F2: p3_field::Field> BaseAir<F2> for CmpGe24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for CmpGe24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let pis_e: [AB::Expr; PI_LEN] = {
            let pis = builder.public_values();
            core::array::from_fn(|i| pis[i].into())
        };
        let two16 = AB::Expr::from_canonical_u32(1 << 16);

        let recon = |b: &mut AB, base: usize| -> AB::Expr {
            let mut acc = AB::Expr::zero();
            for k in 0..16 {
                let bit = l(base + k);
                b.assert_zero(bit.clone() * (bit.clone() - AB::Expr::one()));
                acc += bit * AB::Expr::from_canonical_u32(1 << k);
            }
            acc
        };
        let a_lo = recon(builder, ABL);
        builder.assert_eq(a_lo.clone(), pis_e[0].clone());
        let a_hi = recon(builder, ABH);
        builder.assert_eq(a_hi.clone(), pis_e[1].clone());
        let b_lo = recon(builder, BBL);
        builder.assert_eq(b_lo.clone(), pis_e[2].clone());
        let b_hi = recon(builder, BBH);
        builder.assert_eq(b_hi.clone(), pis_e[3].clone());
        let d_lo = recon(builder, DBL);
        let d_hi = recon(builder, DBH);

        let cb1 = l(CB1);
        let cb2 = l(CB2);
        builder.assert_zero(cb1.clone() * (cb1.clone() - AB::Expr::one()));
        builder.assert_zero(cb2.clone() * (cb2.clone() - AB::Expr::one()));

        builder.assert_eq(a_lo - b_lo, d_lo - cb1.clone() * two16.clone());
        builder.assert_eq(a_hi - b_hi - cb1, d_hi - cb2.clone() * two16);
        builder.assert_zero(cb2);
    }
}

/// Public-input vector for the claim a >= b.
pub fn public_inputs(a_lo: u32, a_hi: u32, b_lo: u32, b_hi: u32) -> Vec<F> {
    vec![F::new(a_lo), F::new(a_hi), F::new(b_lo), F::new(b_hi)]
}
