//! Checks the PoW definition `hashPow = Blake3(DOM_POW_OUTER || len || header[0:324) || pow_digest)`,
//! a robust combiner. The raw header enters the outer Blake3 directly, so hashPow does not factor
//! through the Poseidon2 digest alone: a Poseidon2 collision cannot produce a hashPow collision.

use specie_prover::header::{
    blake3_256, off, pow_digest_bytes, Header, DOM_POW_OUTER, PREFIX_LEN, ROOT_LEN,
};
use specie_prover::poseidon2_w24::Consts24;

fn sample_header() -> Header {
    Header {
        n_version: 1,
        hash_prev: [0u8; 32],
        payload_root: [0u8; 32],
        n_time: 1_700_000_000,
        n_bits: 0x207f_ffff,
        n_nonce: 42,
        state_root: [0u8; ROOT_LEN],

        rules_version: specie_prover::header::RULES_VERSION,
        extra_nonce: 0,
        ring_root: [0u8; ROOT_LEN],
        execution_root: [0u8; ROOT_LEN],
        bridge_root: [0u8; ROOT_LEN],
        base_fee: 21_000,
    }
}

#[test]
fn pow_hash_is_the_robust_combiner() {
    let c = Consts24::frozen();
    let h = sample_header();

    let got = h.pow_hash(&c).expect("canonical header ⇒ pow_hash defined");

    let digest = h.pow_digest(&c).unwrap();
    let ser = h.serialize();
    let mut pre = Vec::new();
    pre.extend_from_slice(&DOM_POW_OUTER.to_be_bytes());
    pre.extend_from_slice(&(PREFIX_LEN as u32).to_le_bytes());
    pre.extend_from_slice(&ser[..PREFIX_LEN]);
    pre.extend_from_slice(&pow_digest_bytes(&digest));
    assert_eq!(got, blake3_256(&pre), "pow_hash must equal the DOM|len|header|digest Blake3");

    let old = blake3_256(&pow_digest_bytes(&digest));
    assert_ne!(got, old, "the raw header must now enter Blake3 (not just via the Poseidon2 digest)");

    let mut h2 = sample_header();
    h2.n_version = 2;
    let got2 = h2.pow_hash(&c).expect("defined");
    assert_ne!(got, got2, "a header-prefix change must change hashPow");
    assert_eq!(off::N_VERSION, 0);
}
