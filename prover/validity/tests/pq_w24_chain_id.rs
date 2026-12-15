//! Width-24 chain_id derivation: the 372-bit self-certifying registry key
//! `chain_id := fold_{DOM_CHAIN_ID}(enc(params))` over 12-limb Words (def:registry).
//! Checks that it is deterministic, binds every param Word, depends on Word order, and yields
//! the seed on an empty fold. Run with `--release`.

use p3_field::{AbstractField, PrimeField32};
use specie_prover::bridge_register::{chain_id_12, DOM_CHAIN_ID};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};

fn w(x: u32) -> Word12 {
    let mut a = ZERO12;
    a[0] = F::new(x);
    a
}
fn hexw(v: &Word12) -> String {
    v.iter().map(|l| format!("{:08x}", l.as_canonical_u32())).collect()
}

#[test]
fn w24_chain_id_deterministic_and_binds_params() {
    let c = Consts24::frozen();
    let params = [w(11), w(12), w(13)];
    let a = chain_id_12(&c, &params);
    assert_eq!(a, chain_id_12(&c, &params), "chain_id_12 is deterministic");

    for i in 0..params.len() {
        let mut p = params;
        p[i] = w(0xDEAD);
        assert_ne!(chain_id_12(&c, &p), a, "param Word {i} must bind into chain_id");
    }
    assert_ne!(chain_id_12(&c, &[w(11), w(12)]), chain_id_12(&c, &[w(12), w(11)]), "fold is order-sensitive");

    assert_eq!(hexw(&chain_id_12(&c, &[])), hexw(&w(DOM_CHAIN_ID)), "empty fold yields the DOM_CHAIN_ID seed");
}
