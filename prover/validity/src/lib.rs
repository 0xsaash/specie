//! Specie prover validity crate: Plonky3 over KoalaBear with a single shared Poseidon2 hash.
//! It holds the reference models and AIRs the recursive fold proves: header, state and history
//! trees, ring, nullifier and registry trees, bridge register/release/verify, signatures,
//! transaction wire format and wallet ABI. The test-only bridge chain fixture is compiled only
//! under the test-fixtures feature, so it never ships in a production build.
#![recursion_limit = "256"]

pub mod poseidon2;
pub mod poseidon2_w24;
pub mod hash;
pub mod config;
pub mod indexed_tree_w24;
pub mod ring_w24;
pub mod signing_domain;
pub mod state_machine;
pub mod mmr;
pub mod history_w24;
pub mod header;
pub mod difficulty;
pub mod exec_root;
pub mod tx_root;
pub mod bridge_register;
pub mod nullifier_w24;
pub mod registry_w24;
pub mod bridge_release;
pub mod bridge_verify;
#[cfg(feature = "test-fixtures")]
pub mod dummy_bridge_chain;
pub mod wots_w24;
pub mod xmss_w24;
pub mod digest_w24;
pub mod sig;
pub mod xmss_sig;
pub mod tx_wire;
pub mod air;
pub mod wallet_abi;
pub mod wallet_kdf;
