//! Checks that the conformance executionRoot digest matches the block circuit's own op-digest.
//! The executionRoot is the boundary-aware op-digest bound by the block circuit: a running fold
//! starting from ZERO12 over per-op leaves that include the transaction index. It is not the Merkle
//! tree over the op table, which is a different structure.
//! The test compares exec_digest_12_txbound with the circuit's native public-input reference
//! (public_inputs_msgs_active). Pinning a known-answer test to a second copy of the same structure
//! would pass vacuously while the circuit disagreed, so this ties it to the circuit itself.

use specie_prover::air::block_tx24::{public_inputs_msgs_active, set_trace_slots, Op, Seg};
use specie_prover::exec_root::exec_root_w24::exec_digest_12_txbound;
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12, N2};
use p3_field::AbstractField;

fn w(t: u32) -> Word12 { core::array::from_fn(|i| F::from_canonical_u32(t.wrapping_mul(2654435761).wrapping_add(i as u32 + 1))) }

#[test]
fn exec_digest_txbound_matches_block_tx24_native_op_digest() {
    let c = Consts24::frozen();

    let segs = vec![
        Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_002, owner: w(1), salt: w(9) },
        Seg { op: Op::InputDelete,           amount: 1000,       owner: w(2), salt: w(10) },
        Seg { op: Op::OutputInsert,          amount: 998,        owner: w(3), salt: w(11) },
    ];
    let active = vec![true, true, true];
    let msgs = vec![ZERO12];

    let r = w(100);
    let r_new = w(101);
    let prev = set_trace_slots(Some(vec![7, 3, 9]));
    let pis = public_inputs_msgs_active(&c, &r, &r_new, 50_000_002, &segs, &msgs, &active);
    set_trace_slots(prev);
    let circuit_op_digest: Word12 = core::array::from_fn(|i| pis[3 * N2 + 6 + i]);

    let ops: Vec<(u32, u32, u32, Word12)> = vec![
        (2, 0, 7, commitment_of_12(&c, 50_000_002, &w(1), &w(9))),
        (0, 1, 3, commitment_of_12(&c, 1000, &w(2), &w(10))),
        (1, 1, 9, commitment_of_12(&c, 998, &w(3), &w(11))),
    ];
    let digest = exec_digest_12_txbound(&c, &ops);

    assert_eq!(
        digest, circuit_op_digest,
        "exec_digest_12_txbound (boundary-aware MD-fold from ZERO12) MUST equal block_tx24's native op-digest \
         PI. If this fails, the executionRoot structure diverges from the circuit — the exact Part-A regression."
    );
    let ops_alt: Vec<(u32, u32, u32, Word12)> = ops.iter().map(|(t, ti, ix, com)| (*t, *ti, *ix + 1, *com)).collect();
    assert_ne!(exec_digest_12_txbound(&c, &ops_alt), digest, "placement must be digest-visible");
    let prev = set_trace_slots(Some(vec![8, 4, 10]));
    let pis_alt = public_inputs_msgs_active(&c, &r, &r_new, 50_000_002, &segs, &msgs, &active);
    set_trace_slots(prev);
    let circuit_alt: Word12 = core::array::from_fn(|i| pis_alt[3 * N2 + 6 + i]);
    assert_eq!(exec_digest_12_txbound(&c, &ops_alt), circuit_alt, "consumer and circuit agree at the alternate placement too");

    assert_eq!(exec_digest_12_txbound(&c, &[]), ZERO12, "empty block op-digest is ZERO12");
}
