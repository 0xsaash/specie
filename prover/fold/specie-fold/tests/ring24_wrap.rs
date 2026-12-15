//! Checks that the Ring24Air slot-transition wrap proves and verifies standalone,
//! and that its native two-leaf fold matches the ring_w24 engine.
//! This is the component the fold welds the new ring root to.

use specie_fold::pipeline::{make_ring24_bundle, wrap_real_ring24};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::ring_w24::{CoinbaseRing, RING_DEPTH};

fn w(seed: u32) -> Word12 {
    core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1)))
}

#[test]
fn ring24_wrap_slot_transition() {
    let c = Consts24::frozen();
    let height = 5u64;
    let coinbase_commitment = w(0xC0FFEE);
    let leaf_new = CoinbaseRing::leaf_of(&c, core::slice::from_ref(&coinbase_commitment));
    assert_ne!(leaf_new.to_vec(), coinbase_commitment.to_vec(), "a one-output slot leaf is not the bare commitment");

    let mut ring = CoinbaseRing::new(c.clone());
    let slot = ring.slot_of(height);
    let leaf_old = ring.leaf(slot);
    let q = ring.root();
    let sibs = ring.path(slot);
    let bits = ring.key_bits(slot);
    ring.push(slot, core::slice::from_ref(&coinbase_commitment));
    let q_new = ring.root();
    assert_eq!(sibs.len(), RING_DEPTH);

    let (o, n) = specie_prover::air::ring24::roots(&c, &leaf_old, &leaf_new, &sibs, &bits);
    assert_eq!(o.to_vec(), q.to_vec(), "ring24 native fold reproduces Q");
    assert_eq!(n.to_vec(), q_new.to_vec(), "ring24 native fold reproduces Q′");

    let bundle = make_ring24_bundle(&c, &leaf_old, &leaf_new, &sibs, &bits, &q, &q_new, slot as u64);
    let (_data, _proof) = wrap_real_ring24(&bundle);
    println!("ring24 wrap OK: slot {slot}, Q→Q′ proven + wrapped");
}
