//! In-circuit lexicographic comparison of two 12-limb width-24 words, the arithmetized form of
//! `crate::nullifier_w24::word_lt_12`, the order used by the sorted indexed trees (registry,
//! nullifier).
//! A `b - a` range check is unsound here: p is just under 2^31, so both a < b and a > b land in [1, p).
//! Each limb is instead split into canonical bits (sum equals the limb and the value is < p), and one
//! flattened scan runs MSB-first over all 12*31 bit pairs, matching `word_lt_12` exactly.
//! Canonical check: with high = bits 24..30, a value is < p iff high < 127, or high == 127 and the low
//! 24 bits are zero; is_max = (high == 127) comes from an is-equal gadget and is_max * low must be 0.
//! `emit_word_lt` is reused by composing AIRs; the standalone AIR has PIs a(12) || b(12) || lt(1).

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::{AbstractField, Field, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::N2;

/// Bits per limb; canonical KoalaBear values are below p < 2^31.
pub const LB: usize = 31;
/// Top 7 bits of p = 0x7f000001; high equal to this marks the boundary band.
const HIGH_MAX: u32 = 0x7f;

const ABIT: usize = 0;
const BBIT: usize = ABIT + N2 * LB;
pub const DEC: usize = BBIT + N2 * LB;
pub const LTR: usize = DEC + N2 * LB;
pub const CANON: usize = LTR + N2 * LB;
pub const WIDTH: usize = CANON + N2 * 4;

#[inline]
fn c_maxa(i: usize) -> usize {
    CANON + i * 4
}
#[inline]
fn c_inva(i: usize) -> usize {
    CANON + i * 4 + 1
}
#[inline]
fn c_maxb(i: usize) -> usize {
    CANON + i * 4 + 2
}
#[inline]
fn c_invb(i: usize) -> usize {
    CANON + i * 4 + 3
}


/// Every named main-trace column, as (name, start index), partitioning 0..WIDTH.
pub const COLUMNS: &[(&str, usize)] = &[
    ("ABIT", ABIT),
    ("BBIT", BBIT),
    ("DEC", DEC),
    ("LTR", LTR),
    ("CANON", CANON),
    ("WIDTH", WIDTH),
];

/// Public input count: a(12) || b(12) || lt(1).
pub const NUM_PIS: usize = 2 * N2 + 1;

/// Maps (limb from MSB, bit from MSB) to the flattened scan index.
#[inline]
fn scan_pos(limb_from_msb: usize, bit_from_msb: usize) -> usize {
    limb_from_msb * LB + bit_from_msb
}

pub fn public_inputs(a: &[F; N2], b: &[F; N2], lt: bool) -> Vec<F> {
    let mut v = Vec::with_capacity(NUM_PIS);
    v.extend_from_slice(a);
    v.extend_from_slice(b);
    v.push(F::from_bool(lt));
    v
}

fn lt_native(a: &[F; N2], b: &[F; N2]) -> bool {
    for i in (0..N2).rev() {
        let (x, y) = (a[i].as_canonical_u32(), b[i].as_canonical_u32());
        if x != y {
            return x < y;
        }
    }
    false
}

/// Fills one comparison's columns at offset co and returns the native lt result.
pub fn fill_row(row: &mut [F], co: usize, a: &[F; N2], b: &[F; N2]) -> bool {
    for i in 0..N2 {
        let (av, bv) = (a[i].as_canonical_u32(), b[i].as_canonical_u32());
        for j in 0..LB {
            row[co + ABIT + i * LB + j] = F::from_bool((av >> j) & 1 == 1);
            row[co + BBIT + i * LB + j] = F::from_bool((bv >> j) & 1 == 1);
        }
        let fill = |val: u32, maxc: usize, invc: usize, row: &mut [F]| {
            let high = val >> 24;
            if high == HIGH_MAX {
                row[maxc] = F::one();
                row[invc] = F::zero();
            } else {
                row[maxc] = F::zero();
                row[invc] = (F::from_canonical_u32(high) - F::from_canonical_u32(HIGH_MAX)).inverse();
            }
        };
        fill(av, co + c_maxa(i), co + c_inva(i), row);
        fill(bv, co + c_maxb(i), co + c_invb(i), row);
    }
    let mut decided = false;
    let mut lt = false;
    for lf in 0..N2 {
        let limb = N2 - 1 - lf;
        for bf in 0..LB {
            let bit = LB - 1 - bf;
            let k = scan_pos(lf, bf);
            let ab = (a[limb].as_canonical_u32() >> bit) & 1 == 1;
            let bb = (b[limb].as_canonical_u32() >> bit) & 1 == 1;
            if !decided && ab != bb {
                decided = true;
                lt = !ab && bb;
            }
            row[co + DEC + k] = F::from_bool(decided);
            row[co + LTR + k] = F::from_bool(lt);
        }
    }
    lt
}

pub fn build_trace(a: &[F; N2], b: &[F; N2], rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];
    let _ = fill_row(&mut row, 0, a, b);
    debug_assert_eq!(row[LTR + scan_pos(N2 - 1, LB - 1)], F::from_bool(lt_native(a, b)));
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

/// Emits the comparison constraints for limbs a and b and returns the lt expression.
pub fn emit_word_lt<AB: p3_air::AirBuilder<F = F>>(
    builder: &mut AB,
    a: &[AB::Expr; N2],
    b: &[AB::Expr; N2],
    co: usize,
    l: &dyn Fn(usize) -> AB::Expr,
) -> AB::Expr {
    let one = AB::Expr::one();
    let high_max = AB::Expr::from(F::from_canonical_u32(HIGH_MAX));

    for i in 0..N2 {
        let mut a_acc = AB::Expr::zero();
        let mut b_acc = AB::Expr::zero();
        let mut a_low = AB::Expr::zero();
        let mut b_low = AB::Expr::zero();
        let mut a_high = AB::Expr::zero();
        let mut b_high = AB::Expr::zero();
        for j in 0..LB {
            let aj = l(co + ABIT + i * LB + j);
            let bj = l(co + BBIT + i * LB + j);
            builder.assert_zero(aj.clone() * (aj.clone() - one.clone()));
            builder.assert_zero(bj.clone() * (bj.clone() - one.clone()));
            let w = AB::Expr::from(F::from_canonical_u32(1u32 << j));
            a_acc += aj.clone() * w.clone();
            b_acc += bj.clone() * w;
            if j < 24 {
                a_low += aj.clone();
                b_low += bj.clone();
            } else {
                let hw = AB::Expr::from(F::from_canonical_u32(1u32 << (j - 24)));
                a_high += aj.clone() * hw.clone();
                b_high += bj.clone() * hw;
            }
        }
        builder.assert_eq(a_acc, a[i].clone());
        builder.assert_eq(b_acc, b[i].clone());
        let ea = |maxc: usize, invc: usize, high: AB::Expr, low: AB::Expr, b: &mut AB| {
            let is_max = l(maxc);
            let inv = l(invc);
            b.assert_zero(is_max.clone() * (is_max.clone() - one.clone()));
            let d = high - high_max.clone();
            b.assert_zero(is_max.clone() * d.clone());
            b.assert_eq(d * inv, one.clone() - is_max.clone());
            b.assert_zero(is_max * low);
        };
        ea(co + c_maxa(i), co + c_inva(i), a_high, a_low, builder);
        ea(co + c_maxb(i), co + c_invb(i), b_high, b_low, builder);
    }

    let mut prev_dec = AB::Expr::zero();
    let mut prev_ltr = AB::Expr::zero();
    for lf in 0..N2 {
        let limb = N2 - 1 - lf;
        for bf in 0..LB {
            let bit = LB - 1 - bf;
            let k = scan_pos(lf, bf);
            let ak = l(co + ABIT + limb * LB + bit);
            let bk = l(co + BBIT + limb * LB + bit);
            let dec = l(co + DEC + k);
            let ltr = l(co + LTR + k);
            builder.assert_zero(dec.clone() * (dec.clone() - one.clone()));
            builder.assert_zero(ltr.clone() * (ltr.clone() - one.clone()));
            let diff = (ak.clone() - bk.clone()) * (ak.clone() - bk.clone());
            let undecided = one.clone() - prev_dec.clone();
            builder.assert_eq(dec.clone(), prev_dec.clone() + undecided.clone() * diff);
            let lt_here = (one.clone() - ak.clone()) * bk.clone();
            builder.assert_eq(ltr.clone(), prev_ltr.clone() + undecided * lt_here);
            prev_dec = dec;
            prev_ltr = ltr;
        }
    }
    prev_ltr
}

pub struct WordCmp24Air;

impl<F2: p3_field::Field> BaseAir<F2> for WordCmp24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for WordCmp24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pis = builder.public_values();
        let a: [AB::Expr; N2] = core::array::from_fn(|i| pis[i].into());
        let b: [AB::Expr; N2] = core::array::from_fn(|i| pis[N2 + i].into());
        let lt_pi: AB::Expr = pis[2 * N2].into();
        let local2 = local;
        let l = move |i: usize| -> AB::Expr { local2[i].into() };
        let lt = emit_word_lt(builder, &a, &b, 0, &l);
        builder.assert_eq(lt, lt_pi);
    }
}
