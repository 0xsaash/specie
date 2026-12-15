//! AIR (algebraic intermediate representation) components for the validity prover.
//! Each submodule defines one constraint system over the width-24 Poseidon2 hash and the frozen
//! consensus constants, together with a native witness builder that produces its trace.
//! Components cover block transaction checks, signature and XMSS verification, membership, bridge
//! and registry operations, and small welds that tie public inputs of one component to another.

pub mod block_tx24;
pub mod base_fee_next_model;
pub mod fork_domain_model;
pub mod block_tx_kernel24;
pub mod header_pow24;
pub mod nonmem_order24;
pub mod balance_weld24;
pub mod mono_advance24;
pub mod word_cmp24;
pub mod work24;
pub mod block_wots24;
pub mod commitment24;
pub mod digest24;
pub mod cmp_ge24;
// The in-circuit ASERT difficulty transition is deliberately absent: it costs too much.
pub mod digest_var24;
pub mod expand_msg24;
pub mod txmsg_fold24;
pub mod bridge_release_coin24;
pub mod membership24;
pub mod xmss_authpath24;
pub mod multi_xmss_authpath24;
pub mod multi_spend_owner24;
pub mod mint_commitment24;
pub mod nullifier_leaf24;
pub mod nullifier_leaf_hash24;
pub mod chain_id_fold24;
pub mod bridge_op_fold24;
pub mod bridge_block24;
pub mod bridge_lock_pair24;
pub mod bridge_pair24;
pub mod poseidon24;
pub mod ring24;
pub mod multi_wots_batch24;
pub mod registry_leaf24;
pub mod registry_transition24;
pub mod wots_endpoint24;
pub mod wots_pk24;
