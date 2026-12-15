//! Width-24 coinbase-ring slot update tests (the maturity-ring binding surface).
//! Checks the native two-leaf fold roots against the in-circuit Ring24Air, which uses preprocessed
//! FOLD, LAST and POW columns. A valid update verifies, a wrong new root is unprovable, and a wrong
//! slot public input is unprovable (the height seam).
//! Also pins ring leaf vectors, refuses arity substitution, and checks the empty ring root.
//! Run with --release.

use p3_field::AbstractField;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use specie_prover::air::ring24 as ring;
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, N2, ZERO12};
use specie_prover::ring_w24::{CoinbaseRing, RING_DEPTH, RING_SLOTS};

fn word12(base: u32) -> Word12 {
    core::array::from_fn(|i| F::new(base + i as u32))
}

fn ring_root(c: &Consts24, slot: usize, leaf: &Word12) -> (Word12, Vec<Word12>, Vec<bool>) {
    let mut level: Vec<Word12> = (0..RING_SLOTS).map(|i| if i == slot { *leaf } else { ZERO12 }).collect();
    let mut sibs = Vec::with_capacity(RING_DEPTH);
    let mut idx = slot;
    for _ in 0..RING_DEPTH {
        sibs.push(level[idx ^ 1]);
        let mut nxt = Vec::with_capacity(level.len() / 2);
        for p in level.chunks(2) {
            nxt.push(hash_two_n12(c, &p[0], &p[1]));
        }
        level = nxt;
        idx /= 2;
    }
    let bits: Vec<bool> = (0..RING_DEPTH).map(|l| (slot >> l) & 1 == 1).collect();
    (level[0], sibs, bits)
}

#[test]
fn w24_ring_slot_update() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = ring::Ring24Air::new(c.clone());
    let slot = 5usize;
    let l_old = word12(1);
    let l_new = word12(100);

    let (q, sibs, bits) = ring_root(&c, slot, &l_old);
    let (q2, _, _) = ring_root(&c, slot, &l_new);
    let (q_chk, q_new) = ring::roots(&c, &l_old, &l_new, &sibs, &bits);
    assert_eq!(q_chk, q, "native width-24 ring fold reproduces Q");
    assert_eq!(q_new, q2, "Q' equals the ring root after the slot update");

    let db = 3;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = ring::public_inputs(&l_old, &l_new, &q, &q_new, slot as u64);
    let proof = prove_with_preprocessed(&cfg, &air, ring::build_trace(&c, &l_old, &l_new, &sibs, &bits), &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(), "valid width-24 ring update must verify");

    let mut bad = pis.clone();
    bad[3 * N2] += F::one();
    let p2 = prove_with_preprocessed(&cfg, &air, ring::build_trace(&c, &l_old, &l_new, &sibs, &bits), &bad, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &p2, &bad, Some(&vk)).is_err(), "wrong width-24 Q' must be unprovable");

    let mut bad_slot = pis.clone();
    bad_slot[4 * N2] = F::new(6);
    let p3 = prove_with_preprocessed(&cfg, &air, ring::build_trace(&c, &l_old, &l_new, &sibs, &bits), &bad_slot, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &p3, &bad_slot, Some(&vk)).is_err(), "wrong width-24 slot must be unprovable");

    let mut t = ring::build_trace(&c, &l_old, &l_new, &sibs, &bits);
    let row = 3usize;
    t.values[row * ring::WIDTH + ring::SLOT_COL] += F::one();
    let pc = prove_with_preprocessed(&cfg, &air, t, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &pc, &pis, Some(&vk)).is_err(),
        "interior slot-accumulator corruption must be UNPROVABLE (SLOT-advance constraint)"
    );
}


#[test]
fn l2_ring_leaf_vectors_empty_one_two() {
    let c = Consts24::frozen();
    let (c0, c1) = (word12(10), word12(20));

    let empty = CoinbaseRing::leaf_of(&c, &[]);
    let one = CoinbaseRing::leaf_of(&c, &[c0]);
    let two = CoinbaseRing::leaf_of(&c, &[c0, c1]);

    assert_eq!(empty, hash_two_n12(&c, &ZERO12, &ZERO12), "leaf([]) = h2(ZERO, ZERO)");
    assert_eq!(one, hash_two_n12(&c, &c0, &ZERO12), "leaf([c0]) = h2(c0, ZERO)");
    assert_eq!(two, hash_two_n12(&c, &c0, &c1), "leaf([c0,c1]) = h2(c0, c1)");

    assert_ne!(empty, ZERO12, "an empty slot's leaf is no longer ZERO");
    assert_ne!(one, c0, "a one-coin slot's leaf is no longer the bare commitment");
}

#[test]
fn l2_arity_substitution_is_refused() {
    let c = Consts24::frozen();
    let (c0, c1) = (word12(10), word12(20));

    let empty = CoinbaseRing::leaf_of(&c, &[]);
    let one = CoinbaseRing::leaf_of(&c, &[c0]);
    let two = CoinbaseRing::leaf_of(&c, &[c0, c1]);

    assert_ne!(empty, one, "empty vs one-coin must differ");
    assert_ne!(one, two, "one-coin vs two-coin must differ");
    assert_ne!(empty, two, "empty vs two-coin must differ");

    assert_ne!(two, CoinbaseRing::leaf_of(&c, &[c1, c0]), "lane order is bound");

    assert_eq!(CoinbaseRing::leaf_of(&c, &[c0, ZERO12]), one,
               "a ZERO second commitment aliases the one-coin leaf — excluded by the nonzero rule, not by this encoding");
}

#[test]
fn l2_ring_root_is_arity_bound_and_empty_root_is_z_depth_plus_one() {
    let c = Consts24::frozen();
    let depth = RING_DEPTH;

    let mut z = ZERO12;
    for _ in 0..(depth + 1) {
        z = hash_two_n12(&c, &z, &z);
    }
    assert_eq!(specie_prover::ring_w24::q_genesis(&c), z, "q_genesis = z_(RING_DEPTH+1)");

    let mut z_d = ZERO12;
    for _ in 0..depth {
        z_d = hash_two_n12(&c, &z_d, &z_d);
    }
    assert_ne!(specie_prover::ring_w24::q_genesis(&c), z_d, "q_genesis is NOT z_RING_DEPTH any more");

    let (c0, c1) = (word12(10), word12(20));
    let mut r1 = CoinbaseRing::new(c.clone());
    r1.push(5, &[c0]);
    let mut r2 = CoinbaseRing::new(c.clone());
    r2.push(5, &[c0, c1]);
    assert_ne!(r1.root(), r2.root(), "the ring root distinguishes slot arity");
    assert_ne!(r1.root(), specie_prover::ring_w24::q_genesis(&c),
               "a populated ring differs from the empty one");
}
