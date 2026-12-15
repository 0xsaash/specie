//! In-circuit balance arithmetic and underflow weld for the bridge reserve registry leaf.
//! The registry transition fold proves the leaf hash changes but not the decoded reserve balance, so a
//! prover could over-credit or over-release. This AIR pins the transition over 4x16-bit balance limbs
//! and a 2x16-bit amount. Credit is bal_old + amount = bal_new; debit is bal_new + amount = bal_old;
//! both are X + amount = Y with a final carry of 0, which forbids credit overflow and debit underflow.
//! A second limbed addition, amount + slack = MAX_RELEASE_AMOUNT, caps a debit's gross release amount.
//! PIs: bal_old(4) || bal_new(4) || amount(2) || is_debit(1). The bridge op wraps (lock credit, release
//! debit) compose it, welding the limbs to the decoded leaves and is_debit to the fixed direction.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;

const NBAL: usize = 4;
const NAMT: usize = 2;
const LIMB: usize = 16;

const OBIT: usize = 0;
const NBIT: usize = OBIT + NBAL * LIMB;
const MBIT: usize = NBIT + NBAL * LIMB;
/// Four carry bits of the balance addition.
pub const CARRY: usize = MBIT + NAMT * LIMB;
/// Cap slack MAX_RELEASE_AMOUNT - amount as 2x16 bits, appended after CARRY.
const CAPB: usize = CARRY + NBAL;
/// The two carries of the cap addition.
const CAPC: usize = CAPB + NAMT * LIMB;
pub const WIDTH: usize = CAPC + NAMT;


/// Every named main-trace column, as (name, start index), partitioning 0..WIDTH.
pub const COLUMNS: &[(&str, usize)] = &[
    ("OBIT", OBIT),
    ("NBIT", NBIT),
    ("MBIT", MBIT),
    ("CARRY", CARRY),
    ("CAPB", CAPB),
    ("CAPC", CAPC),
    ("WIDTH", WIDTH),
];

/// Public input count: bal_old(4) || bal_new(4) || amount(2) || is_debit(1).
pub const NUM_PIS: usize = 2 * NBAL + NAMT + 1;

fn limbs_u16(v: u64, n: usize) -> Vec<u32> {
    (0..n).map(|i| ((v >> (16 * i)) & 0xffff) as u32).collect()
}

pub fn public_inputs(bal_old: u64, bal_new: u64, amount: u64, is_debit: bool) -> Vec<F> {
    let mut v = Vec::with_capacity(NUM_PIS);
    for l in limbs_u16(bal_old, NBAL) {
        v.push(F::from_canonical_u32(l));
    }
    for l in limbs_u16(bal_new, NBAL) {
        v.push(F::from_canonical_u32(l));
    }
    for l in limbs_u16(amount, NAMT) {
        v.push(F::from_canonical_u32(l));
    }
    v.push(F::from_bool(is_debit));
    v
}

pub fn build_trace(bal_old: u64, bal_new: u64, amount: u64, is_debit: bool, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];
    let ol = limbs_u16(bal_old, NBAL);
    let nl = limbs_u16(bal_new, NBAL);
    let ml = limbs_u16(amount, NAMT);
    let bits = |val: u32, base: usize, row: &mut [F]| {
        for j in 0..LIMB {
            row[base + j] = F::from_bool((val >> j) & 1 == 1);
        }
    };
    for i in 0..NBAL {
        bits(ol[i], OBIT + i * LIMB, &mut row);
        bits(nl[i], NBIT + i * LIMB, &mut row);
    }
    for i in 0..NAMT {
        bits(ml[i], MBIT + i * LIMB, &mut row);
    }
    let (x, y) = if is_debit { (&nl, &ol) } else { (&ol, &nl) };
    let mut carry = 0u32;
    for i in 0..NBAL {
        let m = if i < NAMT { ml[i] } else { 0 };
        let s = x[i] + m + carry;
        let c = s >> 16;
        row[CARRY + i] = F::from_canonical_u32(c);
        debug_assert_eq!(s & 0xffff, y[i], "limb {i} add mismatch");
        carry = c;
    }
    debug_assert_eq!(carry, 0, "final carry must be 0 (no overflow / underflow)");
    let cap = if is_debit { crate::state_machine::MAX_RELEASE_AMOUNT } else { 0 };
    let amt = if is_debit { amount } else { 0 };
    let sl = limbs_u16(cap.wrapping_sub(amt) & 0xffff_ffff, NAMT);
    for i in 0..NAMT {
        bits(sl[i], CAPB + i * LIMB, &mut row);
    }
    let capl = limbs_u16(cap, NAMT);
    let amtl = limbs_u16(amt, NAMT);
    let mut ccarry = 0u32;
    for i in 0..NAMT {
        let sum = amtl[i] + sl[i] + ccarry;
        ccarry = sum.wrapping_sub(capl[i]) >> 16;
        row[CAPC + i] = F::from_canonical_u32(ccarry);
    }
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub struct BalanceWeld24Air;

impl<F2: p3_field::Field> BaseAir<F2> for BalanceWeld24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for BalanceWeld24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pis = builder.public_values();
        let bal_old: [AB::Expr; NBAL] = core::array::from_fn(|i| pis[i].into());
        let bal_new: [AB::Expr; NBAL] = core::array::from_fn(|i| pis[NBAL + i].into());
        let amount: [AB::Expr; NAMT] = core::array::from_fn(|i| pis[2 * NBAL + i].into());
        let is_debit: AB::Expr = pis[2 * NBAL + NAMT].into();
        let local2 = local;
        let l = move |i: usize| -> AB::Expr { local2[i].into() };
        let one = AB::Expr::one();

        builder.assert_zero(is_debit.clone() * (is_debit.clone() - one.clone()));

        let recon = |base: usize, b: &mut AB| -> AB::Expr {
            let mut acc = AB::Expr::zero();
            for j in 0..LIMB {
                let bit = l(base + j);
                b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
                acc += bit * AB::Expr::from(F::from_canonical_u32(1u32 << j));
            }
            acc
        };
        let ol: [AB::Expr; NBAL] = core::array::from_fn(|i| recon(OBIT + i * LIMB, builder));
        let nl: [AB::Expr; NBAL] = core::array::from_fn(|i| recon(NBIT + i * LIMB, builder));
        let ml: [AB::Expr; NAMT] = core::array::from_fn(|i| recon(MBIT + i * LIMB, builder));
        for i in 0..NBAL {
            builder.assert_eq(ol[i].clone(), bal_old[i].clone());
            builder.assert_eq(nl[i].clone(), bal_new[i].clone());
        }
        for i in 0..NAMT {
            builder.assert_eq(ml[i].clone(), amount[i].clone());
        }

        let p16 = AB::Expr::from(F::from_canonical_u32(1 << 16));
        let mut prev_c = AB::Expr::zero();
        for i in 0..NBAL {
            let x = is_debit.clone() * bal_new[i].clone() + (one.clone() - is_debit.clone()) * bal_old[i].clone();
            let y = is_debit.clone() * bal_old[i].clone() + (one.clone() - is_debit.clone()) * bal_new[i].clone();
            let m = if i < NAMT { amount[i].clone() } else { AB::Expr::zero() };
            let c = l(CARRY + i);
            builder.assert_zero(c.clone() * (c.clone() - one.clone()));
            builder.assert_eq(x + m + prev_c.clone(), y + c.clone() * p16.clone());
            prev_c = c;
        }
        builder.assert_zero(prev_c);

        let cap_l: [AB::Expr; NAMT] = core::array::from_fn(|i| {
            AB::Expr::from(F::from_canonical_u32(
                ((crate::state_machine::MAX_RELEASE_AMOUNT >> (16 * i)) & 0xffff) as u32,
            ))
        });
        let sl: [AB::Expr; NAMT] = core::array::from_fn(|i| recon(CAPB + i * LIMB, builder));
        let mut prev_cc = AB::Expr::zero();
        for i in 0..NAMT {
            let c = l(CAPC + i);
            builder.assert_zero(c.clone() * (c.clone() - one.clone()));
            builder.assert_eq(
                is_debit.clone() * amount[i].clone() + sl[i].clone() + prev_cc.clone(),
                is_debit.clone() * cap_l[i].clone() + c.clone() * p16.clone(),
            );
            prev_cc = c;
        }
        // The cap is a limbed addition with zero final carry, not one field equation, which could wrap.
        builder.assert_zero(prev_cc);
    }
}
