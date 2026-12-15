//! Bare width-24 nullifier leaf-hash AIR: leaf = h2_12(v, h2_12(next_value, [next_index, 0^11])).
//! The key v is taken as given (matches nullifier_w24::leaf_hash_12). Unlike nullifier_leaf24, which
//! derives v from (chain_id, nf), this can decode a low leaf whose stored key is arbitrary.
//! It binds the spliced low leaf on a release nullifier insert: v is unchanged and next_value
//! points to the inserted key. Two width-24 Poseidon2 blocks (ptr, leaf).
//! Public inputs: v(12) | next_value(12) | next_index(1) | leaf(12).

use p3_air::{Air, AirBuilderWithPublicValues, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, pack_w2, perm_block, Consts24, Word12, N2, PB2, W2};

const PPTR: usize = 0;
const PLEAF: usize = PPTR + PB2;
pub const WIDTH: usize = PLEAF + PB2;

const V: usize = 0;
const NEXT_VALUE: usize = V + N2;
const NEXT_INDEX: usize = NEXT_VALUE + N2;
const LEAF: usize = NEXT_INDEX + 1;
pub const LEAF_OFF: usize = LEAF;
pub const NUM_PIS: usize = LEAF + N2;

pub fn build_trace(c: &Consts24, v: &Word12, next_value: &Word12, next_index: u32, rows: usize) -> RowMajorMatrix<F> {
    assert!(rows.is_power_of_two());
    let mut row = vec![F::zero(); WIDTH];
    let mut ptr_r = [F::zero(); N2];
    ptr_r[0] = F::from_canonical_u32(next_index);
    let (p_ptr, ptr) = perm_block(c, &pack_w2(next_value, &ptr_r));
    let (p_leaf, _leaf) = perm_block(c, &pack_w2(v, &ptr));
    row[PPTR..PPTR + PB2].copy_from_slice(&p_ptr);
    row[PLEAF..PLEAF + PB2].copy_from_slice(&p_leaf);
    let mut values = Vec::with_capacity(rows * WIDTH);
    for _ in 0..rows {
        values.extend_from_slice(&row);
    }
    RowMajorMatrix::new(values, WIDTH)
}

pub fn public_inputs(c: &Consts24, v: &Word12, next_value: &Word12, next_index: u32) -> Vec<F> {
    use crate::nullifier_w24::leaf_hash_12;
    let mut out = Vec::with_capacity(NUM_PIS);
    out.extend_from_slice(v);
    out.extend_from_slice(next_value);
    out.push(F::from_canonical_u32(next_index));
    out.extend_from_slice(&leaf_hash_12(c, v, next_value, next_index));
    out
}

pub struct NullifierLeafHash24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for NullifierLeafHash24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for NullifierLeafHash24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let pi: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..NUM_PIS).map(|i| pis[i].into()).collect()
        };
        let l = |i: usize| -> AB::Expr { local[i].into() };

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
        let leaf_in: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { pi[V + i].clone() } else { ptr[i - N2].clone() });
        let leaf = emit_perm(builder, &self.c, leaf_in, PLEAF, &l);
        for i in 0..N2 {
            builder.assert_eq(leaf[i].clone(), pi[LEAF + i].clone());
        }
    }
}
