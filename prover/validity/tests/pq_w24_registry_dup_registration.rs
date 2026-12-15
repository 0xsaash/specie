//! Width-24 registry duplicate-registration test (bridge register operation).
//! The indexed-tree non-membership proof that prevents registering a chain twice needs an ordering
//! check between neighbouring keys, as the nullifier tree does. This test shows the gap without the
//! ordering weld and that the weld closes it. Registry keys use the same 12-limb total order
//! (word_lt_12) on chain_id.
//! Run with --release.

mod common;
use p3_field::AbstractField;
use p3_uni_stark::{prove, verify};
use rand::rngs::SmallRng;
use rand::SeedableRng;
use specie_prover::air::{nonmem_order24 as no, registry_transition24 as rt};
use specie_prover::config::make_config;
use specie_prover::nullifier_w24::leaf_hash_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};
use specie_prover::nullifier_w24::word_lt_12;
use specie_prover::registry_w24::{leaf_hash, Registry, DEPTH};

fn cw(b: u32) -> Word12 {
    core::array::from_fn(|i| F::from_canonical_u32(b + i as u32))
}
fn bits_of(index: u64) -> Vec<bool> {
    (0..DEPTH).map(|l| (index >> l) & 1 == 1).collect()
}

#[test]
fn registry_duplicate_registration_gap_and_fix() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let _r = SmallRng::seed_from_u64(0xD09);

    let mut reg = Registry::seeded();
    let (a, b) = (cw(10), cw(20));
    assert!(word_lt_12(&a, &b), "chain_id(A) < chain_id(B)");
    reg.register(&a, &cw(1)).unwrap();
    let ib = reg.register(&b, &cw(2)).unwrap();
    assert!(reg.register(&a, &cw(9)).is_err(), "native rejects a DUPLICATE registration of A");

    let e_b = reg.leaves[&ib].clone();
    let leaf_old = leaf_hash(&c, &e_b);
    let path = reg.path(&c, ib);
    let bits = bits_of(ib);
    let mut spliced = e_b.clone();
    spliced.next_index = reg.h;
    spliced.next_value = a;
    let leaf_new = leaf_hash(&c, &spliced);
    let (o, n) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
    assert_eq!(o, reg.root(&c), "leaf_old folds to the registry root (B is a member)");
    let rt_air = rt::RegistryTransition24Air { c: c.clone() };
    let rt_pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &n, &bits);
    let rt_p = prove(&cfg, &rt_air, rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits), &rt_pis);
    assert!(verify(&cfg, &rt_air, &rt_p, &rt_pis).is_ok(),
        "GAP: registry_transition24 accepts the forged wrong-low-leaf splice (duplicate registration)");

    let idx = e_b.next_index as u32;
    let stand_in_leaf = leaf_hash_12(&c, &e_b.chain_id, &e_b.next_value, idx);
    let no_air = no::NonmemOrder24Air { c: c.clone() };
    let no_pis = no::public_inputs(&stand_in_leaf, &e_b.chain_id, &a, &e_b.next_value, idx);
    let no_trace = no::build_trace(&c, &e_b.chain_id, &a, &e_b.next_value, idx, 2);
    common::assert_constraint_rejected(
        "FIX: the ordering weld REJECTS the duplicate registration (chain_id(B) !< chain_id(A))",
        common::constraint_outcome(&no_air, &no_trace, &no_pis),
    );

    let cc = cw(15);
    assert!(word_lt_12(&a, &cc) && word_lt_12(&cc, &b), "A < C < B");
    let _ = N2;
}
