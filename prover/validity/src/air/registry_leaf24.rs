//! Width-24 registry leaf-hashing AIR (spec def:registry).
//! Proves the consolidated-registry leaf commitment in-circuit over the 372-bit digest and exposes
//! its fields as public inputs: the weld surface for an in-place update or an insert.
//!   aux     = [DOM_REGISTRY, mono_lo, mono_hi, bal0, bal1, bal2, bal3, 0^5]
//!   mutable = h2_12(anchor_state, aux);  vslot = h2_12(chain_id, mutable)
//!   ptr     = h2_12(next_value, [next_index, 0^11]);  leaf = h2_12(vslot, ptr)
//! Four Poseidon2 blocks on one row, mirroring registry_w24::leaf_hash. An update keeps
//! (chain_id, next_value, next_index) fixed, so it is two instances of this AIR feeding the
//! registry_transition24 fold. Scope: leaf hashing only; limb range and balance arithmetic are
//! checked where those values are consumed.

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_into, Consts24, Word12, N2, PB2, W2};
use crate::registry_w24::DOM_REGISTRY;

const PMUT: usize = 0;
const PVSLOT: usize = PMUT + PB2;
const PPTR: usize = PVSLOT + PB2;
const PLEAF: usize = PPTR + PB2;
pub const WIDTH: usize = PLEAF + PB2;

const CHAIN_ID: usize = 0;
const ANCHOR: usize = CHAIN_ID + N2;
const AUX6: usize = ANCHOR + N2;
const NEXT_VALUE: usize = AUX6 + 6;
const NEXT_INDEX: usize = NEXT_VALUE + N2;
const LEAF: usize = NEXT_INDEX + 1;
pub const NUM_PIS: usize = LEAF + N2;

/// Builds the aux word from the mono and balance limbs, led by the registry domain tag.
fn aux_of(mono_lo: F, mono_hi: F, bal: [F; 4]) -> Word12 {
    let mut w = [F::zero(); N2];
    w[0] = F::from_canonical_u32(DOM_REGISTRY);
    w[1] = mono_lo;
    w[2] = mono_hi;
    w[3..7].copy_from_slice(&bal);
    w
}

/// Builds the single-row-repeated trace for one registry leaf; rows is a power of two.
#[allow(clippy::too_many_arguments)]
pub fn build_trace(
    c: &Consts24,
    chain_id: &Word12,
    anchor_state: &Word12,
    mono: u32,
    balance: u64,
    next_value: &Word12,
    next_index: u32,
    rows: usize,
) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];

    let mono_lo = F::from_canonical_u32(mono & 0xFFFF);
    let mono_hi = F::from_canonical_u32((mono >> 16) & 0xFFFF);
    let bal: [F; 4] = core::array::from_fn(|i| F::from_canonical_u32(((balance >> (16 * i)) & 0xFFFF) as u32));
    let aux = aux_of(mono_lo, mono_hi, bal);

    let mutable = perm_into(c, &mut row, PMUT, anchor_state, &aux);
    let vslot = perm_into(c, &mut row, PVSLOT, chain_id, &mutable);
    let mut ptr_r = [F::zero(); N2];
    ptr_r[0] = F::from_canonical_u32(next_index);
    let ptr = perm_into(c, &mut row, PPTR, next_value, &ptr_r);
    let _leaf = perm_into(c, &mut row, PLEAF, &vslot, &ptr);

    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

/// Returns the public inputs: chain_id, anchor_state, aux limbs, next_value, next_index, leaf.
#[allow(clippy::too_many_arguments)]
pub fn public_inputs(
    c: &Consts24,
    chain_id: &Word12,
    anchor_state: &Word12,
    mono: u32,
    balance: u64,
    next_value: &Word12,
    next_index: u32,
) -> Vec<F> {
    use crate::registry_w24::Entry;
    let mut v = Vec::with_capacity(NUM_PIS);
    v.extend_from_slice(chain_id);
    v.extend_from_slice(anchor_state);
    v.push(F::from_canonical_u32(mono & 0xFFFF));
    v.push(F::from_canonical_u32((mono >> 16) & 0xFFFF));
    for i in 0..4 {
        v.push(F::from_canonical_u32(((balance >> (16 * i)) & 0xFFFF) as u32));
    }
    v.extend_from_slice(next_value);
    v.push(F::from_canonical_u32(next_index));
    let e = Entry {
        chain_id: *chain_id,
        anchor_state: *anchor_state,
        mono,
        balance,
        next_value: *next_value,
        next_index: next_index as u64,
    };
    v.extend_from_slice(&crate::registry_w24::leaf_hash(c, &e));
    v
}

pub struct RegistryLeaf24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for RegistryLeaf24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for RegistryLeaf24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pi: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..NUM_PIS).map(|i| pis[i].into()).collect()
        };
        let l = |i: usize| -> AB::Expr { local[i].into() };

        let aux: [AB::Expr; N2] = core::array::from_fn(|k| match k {
            0 => AB::Expr::from(F::from_canonical_u32(DOM_REGISTRY)),
            1..=6 => pi[AUX6 + (k - 1)].clone(),
            _ => AB::Expr::zero(),
        });
        let mut_in: [AB::Expr; W2] =
            core::array::from_fn(|i| if i < N2 { pi[ANCHOR + i].clone() } else { aux[i - N2].clone() });
        let mutable = emit_perm(builder, &self.c, mut_in, PMUT, &l);
        let vslot_in: [AB::Expr; W2] =
            core::array::from_fn(|i| if i < N2 { pi[CHAIN_ID + i].clone() } else { mutable[i - N2].clone() });
        let vslot = emit_perm(builder, &self.c, vslot_in, PVSLOT, &l);
        let ptr_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 {
                pi[NEXT_VALUE + i].clone()
            } else if i == N2 {
                pi[NEXT_INDEX].clone()
            } else {
                AB::Expr::zero()
            }
        });
        let ptr = emit_perm(builder, &self.c, ptr_in, PPTR, &l);
        let leaf_in: [AB::Expr; W2] =
            core::array::from_fn(|i| if i < N2 { vslot[i].clone() } else { ptr[i - N2].clone() });
        let leaf = emit_perm(builder, &self.c, leaf_in, PLEAF, &l);
        for i in 0..N2 {
            builder.assert_eq(leaf[i].clone(), pi[LEAF + i].clone());
        }
    }
}
