//! Tests the scheme-agnostic wallet C ABI helpers.
//!
//! The byte-level cores reproduce the consensus hash and commitment functions bit for bit
//! (two-to-one hash, note commitment, mint commitment), and the signature ABI version is reported.
//! This surface has no XMSS signing ABI; that is covered by the xmss_abi tests.

use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::hash::{commitment_of_12, mint_commitment_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12};
use specie_prover::tx_wire::word_to_bytes_12;
use specie_prover::wallet_abi;

fn nd(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() % (1 << 30)))
}

#[test]
fn wallet_abi_cores_match_consensus() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xAB1);
    let (x, y) = (nd(&mut r), nd(&mut r));
    assert_eq!(
        wallet_abi::h2_bytes(&word_to_bytes_12(&x), &word_to_bytes_12(&y)),
        word_to_bytes_12(&hash_two_n12(&c, &x, &y)),
        "h2_bytes == hash_two_n12"
    );

    let (owner, salt) = (nd(&mut r), nd(&mut r));
    assert_eq!(
        wallet_abi::commit_bytes(1_000_000, &word_to_bytes_12(&owner), &word_to_bytes_12(&salt)),
        word_to_bytes_12(&commitment_of_12(&c, 1_000_000, &owner, &salt)),
        "commit_bytes == commitment_of_12"
    );

    let (chain, dest, nonce) = (nd(&mut r), nd(&mut r), nd(&mut r));
    assert_eq!(
        wallet_abi::mint_commitment_bytes(&word_to_bytes_12(&chain), 9, &word_to_bytes_12(&dest), &word_to_bytes_12(&nonce)),
        word_to_bytes_12(&mint_commitment_12(&c, 9, &chain, &dest, &nonce)),
        "mint_commitment_bytes == mint_commitment_12"
    );
}

#[test]
fn wallet_abi_sig_scheme_is_wots() {
    assert_eq!(wallet_abi::specie_sig_abi_version(), 1);
}
