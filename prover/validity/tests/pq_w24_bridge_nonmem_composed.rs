//! Composed non-membership verifier for BRIDGE_RELEASE (op-4), the anti-double-release weld.
//! The recursion fold requires both the low-leaf Merkle splice (registry_transition24) and the
//! ordering weld (nonmem_order24), with the ordering weld's leaf_old bound to the splice's leaf_old
//! and its key bound to the released nullifier's key.
//! With both required, the proof-trusting path rejects a forged non-membership (wrong low leaf)
//! in-circuit, so anti-replay does not depend on the native Nullifier::insert failing.
//! Run with --release.

use p3_uni_stark::{prove, verify};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::{nonmem_order24 as no, registry_transition24 as rt};
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::nullifier_w24::{leaf_hash, leaf_hash_12, nf_key, word_lt_12, Leaf, Nullifier};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}
fn bits_of(index: u64) -> Vec<bool> {
    (0..specie_prover::nullifier_w24::DEPTH).map(|l| (index >> l) & 1 == 1).collect()
}

/// Verifies splice and ordering weld plus their bindings; true only if all hold.
fn nonmem_composed_verify(c: &Consts24, q: &Nullifier, chain_id: &Word12, nf: &Word12, low_index: u64) -> bool {
    let cfg = make_config();
    let v = nf_key(c, chain_id, nf);
    let low = q.leaves[&low_index].clone();
    let leaf_old = leaf_hash(c, &low);
    let path = q.path(c, low_index);
    let bits = bits_of(low_index);

    let rt_air = rt::RegistryTransition24Air { c: c.clone() };
    let spliced = Leaf { v: low.v, next_index: q.h, next_value: v };
    let leaf_new = leaf_hash(c, &spliced);
    let (o, n) = rt::roots(c, &leaf_old, &leaf_new, &path, &bits);
    if o != q.root(c) {
        return false;
    }
    let rt_pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &n, &bits);
    let rt_p = prove(&cfg, &rt_air, rt::build_trace(c, &leaf_old, &leaf_new, &path, &bits), &rt_pis);
    let splice_ok = verify(&cfg, &rt_air, &rt_p, &rt_pis).is_ok();

    let idx = low.next_index as u32;
    let ord_leaf = leaf_hash_12(c, &low.v, &low.next_value, idx);
    let no_air = no::NonmemOrder24Air { c: c.clone() };
    let no_pis = no::public_inputs(&ord_leaf, &low.v, &v, &low.next_value, idx);
    let no_p = prove(&cfg, &no_air, no::build_trace(c, &low.v, &v, &low.next_value, idx, 2), &no_pis);
    let ordering_ok = verify(&cfg, &no_air, &no_p, &no_pis).is_ok();

    let bind_leaf = ord_leaf == leaf_old;

    splice_ok && ordering_ok && bind_leaf
}

#[test]
fn composed_nonmem_rejects_double_release() {
    let c = Consts24::frozen();
    let cid = [F::new(0xC0DE); 12];
    let mut r = SmallRng::seed_from_u64(0xB1_DEAD_BEEF);

    let mut q = Nullifier::seeded();
    let (mut a, mut b) = (nd12(&mut r), nd12(&mut r));
    if word_lt_12(&nf_key(&c, &cid, &b), &nf_key(&c, &cid, &a)) {
        core::mem::swap(&mut a, &mut b);
    }
    q.insert(&c, &cid, &a).unwrap();
    let idx_b = q.insert(&c, &cid, &b).unwrap();

    let fresh = nd12(&mut r);
    let low = q.low_leaf(&nf_key(&c, &cid, &fresh));
    assert!(nonmem_composed_verify(&c, &q, &cid, &fresh, low), "honest fresh nf: composed NonMem verifies");

    assert!(!nonmem_composed_verify(&c, &q, &cid, &a, idx_b),
        "CLOSED in composition: forged NonMem (wrong low leaf) for a consumed nf is REJECTED");

    {
        let cfg = make_config();
        let rt_air = rt::RegistryTransition24Air { c: c.clone() };
        let low = q.leaves[&idx_b].clone();
        let leaf_old = leaf_hash(&c, &low);
        let path = q.path(&c, idx_b);
        let bits = bits_of(idx_b);
        let spliced = Leaf { v: low.v, next_index: q.h, next_value: nf_key(&c, &cid, &a) };
        let leaf_new = leaf_hash(&c, &spliced);
        let (o, n) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
        let pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &n, &bits);
        let p = prove(&cfg, &rt_air, rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits), &pis);
        assert!(verify(&cfg, &rt_air, &p, &pis).is_ok(), "splice-alone still verifies (the gap the ordering weld closes)");
    }
}
