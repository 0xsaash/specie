//! `specie-fold`: the recursive-IVC fold crate producing the whole-chain constant-size validity proof
//! (rule aggproof).
//!
//! It folds the per-block width-24 STARK proofs (`block_tx24` from `specie-prover`), together with
//! proof-of-work, cumulative work and chain linkage, into one cyclic plonky2 proof whose public inputs
//! bind the chain tip. The fold VK is a consensus constant (`vk.rs`,
//! `conformance/mainnet/fold_vk.json`), and the aggregate is a versioned wire object
//! (`encoding.rs`) verified through the C-ABI (`abi.rs`).
//! The in-circuit width-16 hash must equal the block prover's `permute16` byte for byte, because the
//! fold verifies the block STARK's FRI in-circuit. It is not the consensus digest, which is width-24.


#![allow(unused_imports)]

pub mod config;
pub mod gate_serializer;
pub mod native;
pub mod challenger;
pub mod wrap;
pub mod gadgets;
pub mod canonicity;
pub mod pipeline;
pub mod testkit;
pub mod vk;
pub mod screen;
pub mod encoding;
pub mod bundle;
pub mod fold_rc;
pub mod fold_cache;
mod sample_cache;
pub mod fold_core;
pub mod prove;
pub mod abi;
pub mod network_pins;
pub mod pi_view;
pub mod trace_check;
pub mod server;

pub use config::*;
pub use native::*;
pub use challenger::*;
pub use wrap::*;
pub use gadgets::*;
pub use canonicity::*;
pub use pipeline::*;
pub use testkit::*;
pub use vk::*;
pub use encoding::*;
pub use prove::*;
pub use abi::*;

pub mod work_inline_lab;
