//! Checks that the block builder's lock-transaction digest seed matches the native wire digest.
//! `block_tx_dig_seeds` rebuilds the digest of a bridge-lock transaction from block segments; it must
//! equal `tx_wire::dig`, the value the digest-accumulator weld (`MACC == TXMSG`) has to reach.
//! The lock segment carries owner = mint commitment, amount = a_lock, salt = chain id.
//! A changed chain id must change the digest. Pure hashing: no AIR or verifying key is involved.

use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{Op, Seg};
use specie_prover::poseidon2_w24::Consts24;
use specie_prover::tx_wire;

#[test]
fn bridge_lock_dig_seeds_match_wire_dig() {
    let c = Consts24::frozen();
    let wtx = tx_wire::worked_example_bridge_lock();
    let native = tx_wire::dig(&c, &wtx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("native dig");
    let lk = wtx.lock.as_ref().expect("lock fields");

    let segs = vec![
        Seg { op: Op::InputDeleteLock, amount: wtx.inputs[0].amount, owner: wtx.inputs[0].owner, salt: wtx.inputs[0].salt },
        Seg { op: Op::OutputInsert, amount: wtx.outputs[0].amount, owner: wtx.outputs[0].owner, salt: wtx.outputs[0].salt },
        Seg { op: Op::BridgeLock, amount: lk.a_lock, owner: lk.mint_commitment(&c), salt: lk.chain_id },
    ];
    let txfe = vec![(wtx.fee_max, wtx.expiry_height)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    assert_eq!(seeds.len(), 1, "exactly one bridge-lock tx");
    assert_eq!(seeds[0], native, "block_tx_dig_seeds reconstructs seed_lock == tx_wire::dig");

    let mut bad = segs.clone();
    bad[2].salt = wtx.inputs[0].owner;
    assert_ne!(block::block_tx_dig_seeds(&c, &bad, &txfe)[0], native, "chain_id is bound into the lock dig");
}
