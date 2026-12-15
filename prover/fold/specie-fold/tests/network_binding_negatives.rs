//! Negative tests for the network binding of the fold, at the two points reachable without a bake.
//! The binding has three links. The base case and the block weld are circuit constraints: a wrong
//! witness makes the step unprovable, so they are covered in the fold lanes that bake circuits.
//! The other two are checked here: the native precheck that prove_step runs before building a
//! witness, and the verifier-side check on the carried public inputs.
//! Each is tested as a discriminating pair: the same call with the network corrected must fail
//! somewhere else, so a rejection is attributable to the network check and nothing else.

use specie_fold::canonicity::{HIST_OFF_CLASSED, NET_LIMBS};
use specie_fold::network_pins::{fixture_genesis_id, genesis_network_table, network_of_genesis};
use specie_prover::poseidon2::F;
use specie_prover::signing_domain::Network;

use p3_field::AbstractField;

fn pis_with_network(net_id: u32) -> Vec<F> {
    use specie_prover::history_w24::HIST_PEAKS;
    let mut pis = vec![F::zero(); HIST_OFF_CLASSED + 12 + 12 * HIST_PEAKS];
    pis[HIST_OFF_CLASSED - NET_LIMBS] = F::from_canonical_u32(net_id & 0xffff);
    pis[HIST_OFF_CLASSED - NET_LIMBS + 1] = F::from_canonical_u32(net_id >> 16);
    pis
}

#[test]
#[cfg(feature = "history")]
fn a_receipt_read_against_the_wrong_network_is_rejected() {
    let hdr = [0u8; specie_prover::header::HEADER_LEN];
    let pis = pis_with_network(Network::Regtest.network_id());

    let wrong = specie_fold::abi::verify_history_receipt_against_pis(
        &pis, HIST_OFF_CLASSED, Network::Testnet, 0, &hdr, &[],
    );
    assert_eq!(wrong, Err(5), "a regtest aggregate read as testnet MUST be rejected by the network check");

    // Return code 9 means the header is not at the claimed position, reached only after the
    // network check (code 5) passes; an all-zero frontier reconstructs and fails on position.
    let right = specie_fold::abi::verify_history_receipt_against_pis(
        &pis, HIST_OFF_CLASSED, Network::Regtest, 0, &hdr, &[],
    );
    assert_eq!(
        right,
        Err(9),
        "with the network CORRECTED the call must fail somewhere else (the all-zero frontier), or the \
         rejection above was not attributable to the network check"
    );
}

#[test]
fn the_genesis_lookup_is_exact_and_fail_closed() {
    let mut cut = 0usize;
    for (net, hex) in genesis_network_table() {
        let Some(hex) = hex else { continue };
        cut += 1;
        let id: [u8; 32] = specie_fold::network_pins::dehex(hex).try_into().expect("32 bytes");
        assert_eq!(network_of_genesis(&id), Some(net), "{net}'s own genesis must resolve to {net}");
    }
    assert!(cut > 0, "with no cut genesis the fold's base step could not be satisfied by any chain");

    let mut forged = fixture_genesis_id();
    forged[0] ^= 0xff;
    assert_eq!(network_of_genesis(&forged), None, "a fabricated genesis must name NO network");
    assert_eq!(network_of_genesis(&[0u8; 32]), None, "an all-zero genesis must name NO network");
}

#[test]
fn the_fixture_anchor_is_a_pinned_genesis() {
    assert!(
        network_of_genesis(&fixture_genesis_id()).is_some(),
        "fixture_genesis_id() must be a row of the genesis table the base step bakes"
    );
}
