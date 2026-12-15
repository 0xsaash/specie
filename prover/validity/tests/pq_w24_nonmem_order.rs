//! Gate for the in-circuit non-membership ordering weld (`air::nonmem_order24`).
//! It proves the leaf binding `leaf_old == h2(low_v, h2(low_next, [idx, 0]))` and the gap
//! `low_v < key < low_next`, where `low_next == 0` stands for +infinity.
//! Forging the proof with a wrong low leaf, a key not below `low_next`, or `low_v == key` is
//! unprovable, and a leaf hash that does not match its fields is rejected. Run with `--release`.

mod common;
use p3_field::AbstractField;
use specie_prover::air::nonmem_order24 as no;
use specie_prover::nullifier_w24::leaf_hash_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2, ZERO12};

fn key_msb(top: u32) -> Word12 {
    core::array::from_fn(|i| if i == N2 - 1 { F::from_canonical_u32(top) } else { F::from_canonical_u32(7) })
}

fn verifies(low_v: &Word12, key: &Word12, low_next: &Word12, idx: u32) -> common::Outcome {
    let c = Consts24::frozen();
    let air = no::NonmemOrder24Air { c: c.clone() };
    let leaf_old = leaf_hash_12(&c, low_v, low_next, idx);
    let pis = no::public_inputs(&leaf_old, low_v, key, low_next, idx);
    let trace = no::build_trace(&c, low_v, key, low_next, idx, 2);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn nonmem_order_gates_the_gap() {
    let lo = key_msb(1);
    let key = key_msb(2);
    let hi = key_msb(3);

    common::assert_proves("honest low_v < key < low_next must verify", verifies(&lo, &key, &hi, 0));
    common::assert_proves("honest low_v < key, low_next=+inf must verify", verifies(&lo, &key, &ZERO12, 0));

    common::assert_constraint_rejected("wrong low leaf (low_v > key) must be UNPROVABLE", verifies(&hi, &key, &ZERO12, 0));
    common::assert_constraint_rejected("key !< low_next (finite) must be UNPROVABLE", verifies(&lo, &key, &key, 0));
    common::assert_constraint_rejected("low_v == key must be UNPROVABLE", verifies(&key, &key, &hi, 0));
}

#[test]
fn nonmem_order_leaf_binding_is_enforced() {
    let c = Consts24::frozen();
    let air = no::NonmemOrder24Air { c: c.clone() };
    let (lo, key, hi) = (key_msb(1), key_msb(2), key_msb(3));
    let wrong_leaf = leaf_hash_12(&c, &key_msb(9), &hi, 0);
    let pis = no::public_inputs(&wrong_leaf, &lo, &key, &hi, 0);
    let trace = no::build_trace(&c, &lo, &key, &hi, 0, 2);
    common::assert_constraint_rejected(
        "leaf_old not hashing from (low_v,low_next,idx) must be rejected",
        common::constraint_outcome(&air, &trace, &pis),
    );
}
