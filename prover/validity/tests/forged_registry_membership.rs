//! Constraint-level negative: a forged registry-membership witness for a bridge lock is rejected.
//! The honest producer refuses to build a lock into an unregistered chain, but that does not show
//! an adversary supplying their own membership witness is caught. Here the registry-transition AIR
//! is driven with a fabricated leaf for an unregistered chain, placed at a registered chain's index
//! with that chain's real sibling path, while the `old_root` public input is the real registry root.
//! The AIR's last-row weld `ONODE_exit == old_root` rejects it. Neutralising that weld makes the
//! forgery accepted, so the test depends on the weld. An unregistered-chain lock therefore reduces
//! to Poseidon2 collision resistance on the registry path. Run with `--release`.
mod common;
use specie_prover::air::registry_transition24 as rt;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::registry_w24::{leaf_hash, word_of, Entry, Registry, DEPTH};

fn bits_of(idx: u64) -> Vec<bool> { (0..DEPTH).map(|r| (idx >> r) & 1 == 1).collect() }

fn holds(c: &Consts24, leaf_old: &Word12, leaf_new: &Word12, sibs: &[Word12], idx: u64, claimed_old_root: &Word12) -> common::Outcome {
    let bits = bits_of(idx);
    let (_o, new_root) = rt::roots(c, leaf_old, leaf_new, sibs, &bits);
    let trace = rt::build_trace(c, leaf_old, leaf_new, sibs, &bits);
    let pis = rt::public_inputs(leaf_old, leaf_new, claimed_old_root, &new_root, &bits);
    let air = rt::RegistryTransition24Air { c: c.clone() };
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn bridge_lock_unregistered_chain_forged_membership_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    let idx = reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 210_000).unwrap();
    let real_root = reg.root(&c);
    let sibs = reg.path(&c, idx);
    let entry: Entry = reg.leaves[&idx].clone();
    let leaf_old = leaf_hash(&c, &entry);
    let credited = Entry { balance: entry.balance + 25_000, ..entry.clone() };
    let leaf_new = leaf_hash(&c, &credited);

    common::assert_proves("control: the registered chain's leaf at its index verifies against the real registry root", holds(&c, &leaf_old, &leaf_new, &sibs, idx, &real_root));

    let bad_cid = word_of(0x0BAD_C0DE);
    assert!(reg.index_of(&bad_cid).is_none(), "the forgery targets an unregistered chain");
    let bad_entry = Entry { chain_id: bad_cid, ..entry.clone() };
    let bad_leaf_old = leaf_hash(&c, &bad_entry);
    let bad_leaf_new = leaf_hash(&c, &Entry { balance: bad_entry.balance + 25_000, ..bad_entry.clone() });
    common::assert_constraint_rejected(
        "a forged registry-membership witness for an UNREGISTERED chain MUST be rejected (ONODE_exit == old_root weld)",
        holds(&c, &bad_leaf_old, &bad_leaf_new, &sibs, idx, &real_root),
    );
    let (forged_root, _) = rt::roots(&c, &bad_leaf_old, &bad_leaf_new, &sibs, &bits_of(idx));
    assert_ne!(forged_root, real_root);
    common::assert_proves("the forged path folds consistently to a DIFFERENT root — only the weld to the real root rejects it", holds(&c, &bad_leaf_old, &bad_leaf_new, &sibs, idx, &forged_root));
}
