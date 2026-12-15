//! Base-fee calculation for test fixtures, shared by the fixture producer and its probe.
//! The fee rule reads `block_load` (producer-controllable segments in signature-equivalent units),
//! not `block_capacity_load`, which also counts automatic matured inserts and op-4 releases and
//! selects the proving class. It reads the occupancy metric `payload_vbytes`, not the body's byte
//! length, which adds placement overhead the fee schedule excludes.
//! Keeping the calculation in one place lets the probe exercise the very function the producer
//! uses, at balances above the fee floor where a wrong load or payload quantity changes the result.
#![allow(dead_code)]
use specie_prover::state_machine::{base_fee_next, block_load, payload_vbytes};

fn no_txs() -> impl IntoIterator<Item = (u8, usize, usize)> {
    core::iter::empty::<(u8, usize, usize)>()
}

pub fn occupancy(n_coinbase_outputs: u64) -> u64 {
    payload_vbytes(n_coinbase_outputs, no_txs(), 0)
}

pub fn fee_load(n_coinbase_outputs: u64) -> u64 {
    block_load(n_coinbase_outputs, 0, 0, 0, 0, 0)
}

pub fn body_len(n_coinbase_outputs: u64) -> u64 {
    occupancy(n_coinbase_outputs) + 4
}

pub fn base_fee_for_child(parent_base_fee: u64, parent_n_coinbase_outputs: u64) -> u64 {
    base_fee_next(
        parent_base_fee,
        occupancy(parent_n_coinbase_outputs),
        fee_load(parent_n_coinbase_outputs),
    )
}
