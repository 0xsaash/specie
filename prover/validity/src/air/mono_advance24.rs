//! Registry monotonic-counter weld: an anchor update must be strictly newer, mono_new > mono_old.
//! The counter is 32 bits held as two 16-bit limbs. The AIR proves mono_old + 1 + d = mono_new for a
//! witnessed d >= 0 (two 16-bit limbs) as a two-limb add whose final carry is 0, which forces a
//! strict advance and rules out 32-bit wrap. All limbs are range-checked as 16 bits.
//!
//! Public inputs: mono_old(2) || mono_new(2). The composing verifier welds them to the old and new
//! registry leaf's decoded mono limbs, which registry_leaf24 exposes.
//! This component is a standalone weld; the registry transition folded into the block proof does not
//! enforce the anchor advance by itself.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;

const NL: usize = 2;
const LIMB: usize = 16;

const OBIT: usize = 0;
const NBIT: usize = OBIT + NL * LIMB;
const DBIT: usize = NBIT + NL * LIMB;
pub const CARRY: usize = DBIT + NL * LIMB;
pub const WIDTH: usize = CARRY + NL;


/// Every named trace column in declaration order as (name, offset); partitions 0..WIDTH.
pub const COLUMNS: &[(&str, usize)] = &[
    ("OBIT", OBIT),
    ("NBIT", NBIT),
    ("DBIT", DBIT),
    ("CARRY", CARRY),
    ("WIDTH", WIDTH),
];

/// Number of public inputs: two limbs each for mono_old and mono_new.
pub const NUM_PIS: usize = 2 * NL;

fn limbs(v: u32) -> [u32; NL] {
    [v & 0xffff, (v >> 16) & 0xffff]
}

/// Public inputs mono_old(2) || mono_new(2) as 16-bit limbs.
pub fn public_inputs(mono_old: u32, mono_new: u32) -> Vec<F> {
    let mut v = Vec::with_capacity(NUM_PIS);
    for l in limbs(mono_old) {
        v.push(F::from_canonical_u32(l));
    }
    for l in limbs(mono_new) {
        v.push(F::from_canonical_u32(l));
    }
    v
}

/// Builds the constant-row trace proving mono_new strictly exceeds mono_old.
pub fn build_trace(mono_old: u32, mono_new: u32, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    assert!(mono_new > mono_old, "mono must strictly advance");
    let mut row = vec![F::zero(); WIDTH];
    let ol = limbs(mono_old);
    let nl = limbs(mono_new);
    let dl = limbs(mono_new - mono_old - 1);
    let bits = |val: u32, base: usize, row: &mut [F]| {
        for j in 0..LIMB {
            row[base + j] = F::from_bool((val >> j) & 1 == 1);
        }
    };
    for i in 0..NL {
        bits(ol[i], OBIT + i * LIMB, &mut row);
        bits(nl[i], NBIT + i * LIMB, &mut row);
        bits(dl[i], DBIT + i * LIMB, &mut row);
    }
    let mut carry = 0u32;
    for i in 0..NL {
        let plus = if i == 0 { 1 } else { 0 };
        let s = ol[i] + dl[i] + plus + carry;
        row[CARRY + i] = F::from_canonical_u32(s >> 16);
        carry = s >> 16;
    }
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct MonoAdvance24Air;

impl<F2: p3_field::Field> BaseAir<F2> for MonoAdvance24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for MonoAdvance24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pis = builder.public_values();
        let mono_old: [AB::Expr; NL] = core::array::from_fn(|i| pis[i].into());
        let mono_new: [AB::Expr; NL] = core::array::from_fn(|i| pis[NL + i].into());
        let local2 = local;
        let l = move |i: usize| -> AB::Expr { local2[i].into() };
        let one = AB::Expr::one();

        let recon = |base: usize, b: &mut AB| -> AB::Expr {
            let mut acc = AB::Expr::zero();
            for j in 0..LIMB {
                let bit = l(base + j);
                b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
                acc += bit * AB::Expr::from(F::from_canonical_u32(1u32 << j));
            }
            acc
        };
        let ol: [AB::Expr; NL] = core::array::from_fn(|i| recon(OBIT + i * LIMB, builder));
        let nl: [AB::Expr; NL] = core::array::from_fn(|i| recon(NBIT + i * LIMB, builder));
        let dl: [AB::Expr; NL] = core::array::from_fn(|i| recon(DBIT + i * LIMB, builder));
        for i in 0..NL {
            builder.assert_eq(ol[i].clone(), mono_old[i].clone());
            builder.assert_eq(nl[i].clone(), mono_new[i].clone());
        }

        let p16 = AB::Expr::from(F::from_canonical_u32(1 << 16));
        let mut prev_c = AB::Expr::zero();
        for i in 0..NL {
            let plus = if i == 0 { one.clone() } else { AB::Expr::zero() };
            let c = l(CARRY + i);
            builder.assert_zero(c.clone() * (c.clone() - one.clone()));
            builder.assert_eq(mono_old[i].clone() + dl[i].clone() + plus + prev_c.clone(), mono_new[i].clone() + c.clone() * p16.clone());
            prev_c = c;
        }
        builder.assert_zero(prev_c);
    }
}
