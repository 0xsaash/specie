//! Permissionless level-triggered Bridge-IN relayer library (BRIDGE-IN-RELAYER.md section 8).
//! This crate backs the specie-relayer daemon: ingest burns, prove batches, submit releases.
//! wire encodes unplaced ReleaseBatch bytes, batch_id, and Word12 hex.
//! backend is the ChainProofBackend trait plus the regtest-only MockChainBackend.
//! rpc is NodeRpc and an HTTP/1.1 failover client for specied.
//! journal is a crash-safe two-map JSON store of burns and one cached batch per chain.
//! engine is the reconciliation loop that batches up to 32 burns per proof.

pub mod backend;
pub mod engine;
pub mod journal;
pub mod rpc;
pub mod wire;
