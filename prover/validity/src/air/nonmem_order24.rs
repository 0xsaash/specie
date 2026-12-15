//! Non-membership ordering AIR for the sorted indexed trees (registry and nullifier).
//! For a low leaf (low_v, low_next, low_next_index) and an inserted key it proves:
//!   1. leaf binding: leaf_old == h2(low_v, h2(low_next, [low_next_index, 0^11])), so the compared
//!      values are exactly the fields inside the spliced leaf;
//!   2. gap: low_v < key < low_next, with low_next == 0 read as +infinity.
//! It uses the word_cmp24 comparison twice. Composed with the low leaf's Merkle membership
//! (registry_transition24, whose leaf_old public input is the same), a wrong low leaf is unprovable.
//! Public inputs: leaf_old(12) | low_v(12) | key(12) | low_next(12) | low_next_index(1).
//! The composing verifier welds leaf_old to the splice's leaf_old and key to the inserted key.
//! Not yet composed into the production block proof: that path checks only path ordering.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::{AbstractField, Field, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::air::word_cmp24 as wc;
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_into, Consts24, Word12, N2, PB2, W2};

pub const C1: usize = 0;
pub const C2: usize = wc::WIDTH;
pub const IZ: usize = 2 * wc::WIDTH;
const INV: usize = IZ + N2;
pub const RP: usize = INV + N2;
const PTRP: usize = RP + N2;
const LEAFP: usize = PTRP + PB2;
pub const WIDTH: usize = LEAFP + PB2;

/// Every named column of the main trace in declaration order; partitions 0..WIDTH.
pub const COLUMNS: &[(&str, usize)] = &[
    ("C1", C1),
    ("C2", C2),
    ("IZ", IZ),
    ("INV", INV),
    ("RP", RP),
    ("PTRP", PTRP),
    ("LEAFP", LEAFP),
    ("WIDTH", WIDTH),
];


pub const NUM_PIS: usize = 4 * N2 + 1;

const P_LEAF: usize = 0;
const P_LOWV: usize = N2;
const P_KEY: usize = 2 * N2;
const P_LOWNEXT: usize = 3 * N2;
const P_LOWNEXTIDX: usize = 4 * N2;

pub fn public_inputs(leaf_old: &Word12, low_v: &Word12, key: &Word12, low_next: &Word12, low_next_index: u32) -> Vec<F> {
    let mut v = Vec::with_capacity(NUM_PIS);
    v.extend_from_slice(leaf_old);
    v.extend_from_slice(low_v);
    v.extend_from_slice(key);
    v.extend_from_slice(low_next);
    v.push(F::from_canonical_u32(low_next_index));
    v
}

pub fn build_trace(c: &Consts24, low_v: &Word12, key: &Word12, low_next: &Word12, low_next_index: u32, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];
    wc::fill_row(&mut row, C1, low_v, key);
    wc::fill_row(&mut row, C2, key, low_next);
    let mut rp = F::one();
    for i in 0..N2 {
        let z = low_next[i].as_canonical_u32() == 0;
        row[IZ + i] = F::from_bool(z);
        row[INV + i] = if z { F::zero() } else { low_next[i].inverse() };
        rp *= F::from_bool(z);
        row[RP + i] = rp;
    }
    let mut ptr_r = [F::zero(); N2];
    ptr_r[0] = F::from_canonical_u32(low_next_index);
    let ptr = perm_into(c, &mut row, PTRP, low_next, &ptr_r);
    let _leaf = perm_into(c, &mut row, LEAFP, low_v, &ptr);
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct NonmemOrder24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for NonmemOrder24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for NonmemOrder24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pis = builder.public_values();
        let leaf_old: [AB::Expr; N2] = core::array::from_fn(|i| pis[P_LEAF + i].into());
        let low_v: [AB::Expr; N2] = core::array::from_fn(|i| pis[P_LOWV + i].into());
        let key: [AB::Expr; N2] = core::array::from_fn(|i| pis[P_KEY + i].into());
        let low_next: [AB::Expr; N2] = core::array::from_fn(|i| pis[P_LOWNEXT + i].into());
        let low_next_index: AB::Expr = pis[P_LOWNEXTIDX].into();
        let local2 = local;
        let l = move |i: usize| -> AB::Expr { local2[i].into() };
        let one = AB::Expr::one();

        let ptr_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 {
                low_next[i].clone()
            } else if i == N2 {
                low_next_index.clone()
            } else {
                AB::Expr::zero()
            }
        });
        let ptr = emit_perm(builder, &self.c, ptr_in, PTRP, &l);
        let leaf_in: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { low_v[i].clone() } else { ptr[i - N2].clone() });
        let leaf = emit_perm(builder, &self.c, leaf_in, LEAFP, &l);
        for i in 0..N2 {
            builder.assert_eq(leaf[i].clone(), leaf_old[i].clone());
        }

        let lt1 = wc::emit_word_lt(builder, &low_v, &key, C1, &l);
        builder.assert_eq(lt1, one.clone());

        let lt2 = wc::emit_word_lt(builder, &key, &low_next, C2, &l);
        let mut rp_prev = one.clone();
        for i in 0..N2 {
            let z = l(IZ + i);
            let inv = l(INV + i);
            let rp = l(RP + i);
            builder.assert_zero(z.clone() * (z.clone() - one.clone()));
            builder.assert_zero(z.clone() * low_next[i].clone());
            builder.assert_eq(low_next[i].clone() * inv, one.clone() - z.clone());
            builder.assert_eq(rp.clone(), rp_prev.clone() * z);
            rp_prev = rp;
        }
        let is_inf = rp_prev;
        builder.assert_zero((one.clone() - is_inf) * (one - lt2));
    }
}
