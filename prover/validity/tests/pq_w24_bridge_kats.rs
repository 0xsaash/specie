//! Prints and pins the width-24 genesis known-answer values for the nullifier and bridge trees.
//! Computes n_15 (the sentinel leaf folded up 15 levels with empty-subtree hashes), the genesis
//! nullifier root, the registry root, the bridge state root and the header bridge root, then asserts
//! each against the hex values recorded in the spec's KAT appendix (a drift check).
//! Run with `cargo test --release --test pq_w24_bridge_kats -- --nocapture` to see the values.

use p3_field::{AbstractField, PrimeField32};
use specie_prover::hash::DOM_BRIDGE_ROOT;
use specie_prover::nullifier_w24::{leaf_hash, zero_ladder, Nullifier};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};
use specie_prover::registry_w24::Registry;

fn hexw(w: &Word12) -> String {
    w.iter().map(|l| format!("{:08x}", l.as_canonical_u32())).collect()
}

#[test]
fn dump_bridge_kats() {
    let c = Consts24::frozen();

    let nf = Nullifier::seeded();
    let n30 = nf.root(&c);
    let z = zero_ladder(&c);
    let sentinel_leaf = leaf_hash(&c, &nf.leaves[&0]);
    let mut acc = sentinel_leaf;
    for k in 0..15 {
        acc = hash_two_n12(&c, &acc, &z[k]);
    }
    let n15 = acc;

    let reg_root = Registry::seeded().root(&c);
    let mut dom = ZERO12;
    dom[0] = F::new(DOM_BRIDGE_ROOT);
    let bridge_state = hash_two_n12(&c, &hash_two_n12(&c, &reg_root, &n30), &dom);
    let bridge_root = hash_two_n12(&c, &bridge_state, &ZERO12);

    println!("\n==== width-24 nullifier/bridge genesis KATs ====");
    println!("n_15                    = {}", hexw(&n15));
    println!("nullifierRoot_genesis n_30 = {}", hexw(&n30));
    println!("registryRoot_genesis    = {}", hexw(&reg_root));
    println!("bridgeStateRoot_genesis = {}", hexw(&bridge_state));
    println!("bridgeRoot_genesis       = {}\n", hexw(&bridge_root));
    assert_eq!(hexw(&reg_root), "7a975ed46dcd43d43676e0f57791b95a5801d12976e10b3a11398bfb35236c2d46e083be1fac7c610a7ffe583a7ba0ef", "registryRoot drift");
    assert_eq!(hexw(&n30), "606ef4ca1578f7112398c67e41da155963485e3e54da4d4051c7194c266f0262674692135298f3d73d7252870931ef1d", "nullifierRoot_genesis drift");
    assert_eq!(hexw(&n15), "750a724200f9c73a620018b1518e7c426baae77f3b6dae52720683431cf4f8a205e243bb5d77270132f93ce6530b3d9a", "n_15 drift");
    assert_eq!(hexw(&bridge_state), "1a0963fb2f95c89a4cd1def373b2018b46f045df388f9edc57b665565a89984b490b670e5f06e7835166281c7c68a7fd", "bridgeStateRoot_genesis drift");
    assert_eq!(hexw(&bridge_root), "57a581620dea46ef77b57718447c51bb6e0b1772377842b60ec3ef292cb66ef008ff5c7f574a11a86b2d04e076b51f0b", "bridgeRoot_genesis drift");
}
