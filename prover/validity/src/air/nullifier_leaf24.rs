//! Width-24 nullifier leaf-hashing AIR (spec def:nullifierset).
//! Proves, with four width-24 Poseidon2 blocks on one row:
//!   inner = h2_12(nf, [DOM_NULLIFIER, 0^11]),  v = h2_12(chain_id, inner)  (chain-separated key),
//!   ptr = h2_12(next_value, [next_index, 0^11]),  leaf = h2_12(v, ptr).
//! This is the binding surface for spend uniqueness on the chain-separated nullifier hash.
//! Public inputs: chain_id(12) | nf(12) | next_value(12) | next_index(1) | v(12) | leaf(12).

use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::nullifier_w24::DOM_NULLIFIER;
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, perm_into, Consts24, Word12, N2, PB2, W2};

const PV: usize = 0;
const PVCS: usize = PV + PB2;
const PPTR: usize = PVCS + PB2;
const PLEAF: usize = PPTR + PB2;
pub const WIDTH: usize = PLEAF + PB2;

const CHAIN_ID: usize = 0;
const NF: usize = CHAIN_ID + N2;
const NEXT_VALUE: usize = NF + N2;
const NEXT_INDEX: usize = NEXT_VALUE + N2;
const VKEY: usize = NEXT_INDEX + 1;
const LEAF: usize = VKEY + N2;
pub const LEAF_OFF: usize = LEAF;
pub const NUM_PIS: usize = LEAF + N2;

pub fn build_trace(c: &Consts24, chain_id: &Word12, nf: &Word12, next_value: &Word12, next_index: u32, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];
    let mut dom = [F::zero(); N2];
    dom[0] = F::from_canonical_u32(DOM_NULLIFIER);
    let inner = perm_into(c, &mut row, PV, nf, &dom);
    let v = perm_into(c, &mut row, PVCS, chain_id, &inner);
    let mut ptr_r = [F::zero(); N2];
    ptr_r[0] = F::from_canonical_u32(next_index);
    let ptr = perm_into(c, &mut row, PPTR, next_value, &ptr_r);
    let _leaf = perm_into(c, &mut row, PLEAF, &v, &ptr);
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub fn public_inputs(c: &Consts24, chain_id: &Word12, nf: &Word12, next_value: &Word12, next_index: u32) -> Vec<F> {
    use crate::nullifier_w24::{leaf_hash_12, nf_key_12};
    let v = nf_key_12(c, chain_id, nf);
    let mut out = Vec::with_capacity(NUM_PIS);
    out.extend_from_slice(chain_id);
    out.extend_from_slice(nf);
    out.extend_from_slice(next_value);
    out.push(F::from_canonical_u32(next_index));
    out.extend_from_slice(&v);
    out.extend_from_slice(&leaf_hash_12(c, &v, next_value, next_index));
    out
}

pub struct NullifierLeaf24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for NullifierLeaf24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for NullifierLeaf24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pi: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..NUM_PIS).map(|i| pis[i].into()).collect()
        };
        let l = |i: usize| -> AB::Expr { local[i].into() };

        let inner_in: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 {
                pi[NF + i].clone()
            } else if i == N2 {
                AB::Expr::from(F::from_canonical_u32(DOM_NULLIFIER))
            } else {
                AB::Expr::zero()
            }
        });
        let inner = emit_perm(builder, &self.c, inner_in, PV, &l);
        let v_in: [AB::Expr; W2] =
            core::array::from_fn(|i| if i < N2 { pi[CHAIN_ID + i].clone() } else { inner[i - N2].clone() });
        let v = emit_perm(builder, &self.c, v_in, PVCS, &l);
        for i in 0..N2 {
            builder.assert_eq(v[i].clone(), pi[VKEY + i].clone());
        }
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
            core::array::from_fn(|i| if i < N2 { v[i].clone() } else { ptr[i - N2].clone() });
        let leaf = emit_perm(builder, &self.c, leaf_in, PLEAF, &l);
        for i in 0..N2 {
            builder.assert_eq(leaf[i].clone(), pi[LEAF + i].clone());
        }
    }
}
