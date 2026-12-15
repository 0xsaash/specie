//! Probes the in-circuit nullifier non-membership splice for the low-leaf ordering check
//! low.v < nf < low.next_value. The splice fold (registry_transition24) proves only Merkle
//! mechanics, while the native path picks the low leaf with word_lt_12. A forged splice built from a
//! wrong low leaf therefore verifies in the fold alone, which would allow a double release of a
//! consumed nullifier on the proof-trusting path. The tests characterize that gap, show the same
//! gap for registry balance arithmetic, and show that the nonmem_order24 ordering weld rejects the
//! wrong low leaf while accepting the honest one. Run with --release.

mod common;
use p3_field::AbstractField as _;
use p3_uni_stark::{prove, verify};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::registry_transition24 as rt;
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::nullifier_w24::{leaf_hash, nf_key, word_lt_12, Leaf, Nullifier};
use specie_prover::registry_w24::{self, Registry};
use specie_prover::air::nonmem_order24 as no;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}
fn bits_of(index: u64) -> Vec<bool> {
    (0..specie_prover::nullifier_w24::DEPTH).map(|l| (index >> l) & 1 == 1).collect()
}

/// Proves the low-leaf splice fold with a chosen low index and returns whether it verifies.
fn splice_verifies(c: &Consts24, q: &Nullifier, chain_id: &Word12, low_index: u64, nf: &Word12) -> bool {
    let cfg = make_config();
    let air = rt::RegistryTransition24Air { c: c.clone() };
    let v = nf_key(c, chain_id, nf);
    let low_leaf_struct = q.leaves[&low_index].clone();
    let leaf_old = leaf_hash(c, &low_leaf_struct);
    let path = q.path(c, low_index);
    let bits = bits_of(low_index);
    let spliced = Leaf { v: low_leaf_struct.v, next_index: q.h, next_value: v };
    let leaf_new = leaf_hash(c, &spliced);
    let (o, n) = rt::roots(c, &leaf_old, &leaf_new, &path, &bits);
    assert_eq!(o, q.root(c), "leaf_old folds to Q root (it is a member)");
    let pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &n, &bits);
    let trace = rt::build_trace(c, &leaf_old, &leaf_new, &path, &bits);
    let p = prove(&cfg, &air, trace, &pis);
    verify(&cfg, &air, &p, &pis).is_ok()
}

#[test]
fn nullifier_nonmem_ordering_is_or_isnt_enforced_in_circuit() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xF0_11_ED_11);
    let cid = [F::new(0xC0DE); 12];

    let mut q = Nullifier::seeded();
    let (mut a, mut b) = (nd12(&mut r), nd12(&mut r));
    if word_lt_12(&nf_key(&c, &cid, &b), &nf_key(&c, &cid, &a)) {
        core::mem::swap(&mut a, &mut b);
    }
    let idx_a = q.insert(&c, &cid, &a).expect("insert a");
    let idx_b = q.insert(&c, &cid, &b).expect("insert b");
    assert!(q.contains_key(&nf_key(&c, &cid, &a)) && q.contains_key(&nf_key(&c, &cid, &b)), "both present");

    assert!(q.insert(&c, &cid, &a).is_err(), "native rejects the replay of a");

    let forged = splice_verifies(&c, &q, &cid, idx_b, &a);
    let _ = (idx_a, idx_b);

    assert!(
        forged,
        "EXPECTED the known ordering gap (forged splice verifies). If this fails, the in-circuit \
         nullifier-NonMem ordering weld has been ADDED — invert this test to assert soundness and \
         close ."
    );
}

#[test]
fn registry_balance_arithmetic_is_not_enforced_in_circuit() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let air = rt::RegistryTransition24Air { c: c.clone() };
    let cw = |b: u32| -> Word12 { core::array::from_fn(|i| F::new(b + i as u32)) };

    let mut reg = Registry::seeded();
    let chain = cw(10);
    let ia = reg.register(&chain, &cw(1)).unwrap();
    reg.credit(&chain, 100_000).unwrap();
    let old_root = reg.root(&c);
    let leaf_old = registry_w24::leaf_hash(&c, &reg.leaves[&ia]);
    let path = reg.path(&c, ia);
    let bits = bits_of(ia);

    let mut forged_entry = reg.leaves[&ia].clone();
    forged_entry.balance = 100_000 + 1_000_000_000_000;
    let leaf_new = registry_w24::leaf_hash(&c, &forged_entry);
    assert_ne!(leaf_old, leaf_new, "the over-credit changes the leaf");

    let (o, n) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
    assert_eq!(o, old_root, "leaf_old folds to the registry root (it is a member)");
    let pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &n, &bits);
    let trace = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
    let p = prove(&cfg, &air, trace, &pis);
    let forged = verify(&cfg, &air, &p, &pis).is_ok();
    let _ = registry_w24::DEPTH;

    assert!(
        forged,
        "EXPECTED the balance-arithmetic deferral (over-credit transition verifies in-circuit). If this \
         fails, the balance-increment / underflow weld has been ADDED to registry_transition24 — invert \
         to assert soundness and close the balance obligation in SOUNDNESS-NODE-OBLIGATIONS.md."
    );
}

#[test]
fn nonmem_ordering_weld_closes_the_gap() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xF0_11_ED_11);
    let cid = [F::new(0xC0DE); 12];
    let mut q = Nullifier::seeded();
    let (mut a, mut b) = (nd12(&mut r), nd12(&mut r));
    if word_lt_12(&nf_key(&c, &cid, &b), &nf_key(&c, &cid, &a)) {
        core::mem::swap(&mut a, &mut b);
    }
    q.insert(&c, &cid, &a).unwrap();
    let idx_b = q.insert(&c, &cid, &b).unwrap();

    let ord_verifies = |low: &specie_prover::nullifier_w24::Leaf, key: &Word12| -> common::Outcome {
        let air = no::NonmemOrder24Air { c: c.clone() };
        let idx = low.next_index as u32;
        let leaf_old = specie_prover::nullifier_w24::leaf_hash_12(&c, &low.v, &low.next_value, idx);
        let pis = no::public_inputs(&leaf_old, &low.v, key, &low.next_value, idx);
        let trace = no::build_trace(&c, &low.v, key, &low.next_value, idx, 2);
        common::constraint_outcome(&air, &trace, &pis)
    };

    let b_leaf = q.leaves[&idx_b].clone();
    let ka = nf_key(&c, &cid, &a);
    common::assert_constraint_rejected(
        "CLOSED: the ordering weld rejects the wrong low leaf b for the consumed a",
        ord_verifies(&b_leaf, &ka),
    );

    let fresh = nd12(&mut r);
    let vf = nf_key(&c, &cid, &fresh);
    let low = q.low_leaf(&vf);
    let low_leaf = q.leaves[&low].clone();
    common::assert_proves(
        "honest NonMem: the true low leaf brackets a fresh nf and the weld verifies",
        ord_verifies(&low_leaf, &vf),
    );
}
