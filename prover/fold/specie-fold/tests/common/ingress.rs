//! Rejection checks for the fold prover's block ingress, using the real inputs of the fold-weld
//! acceptance test. Covers a block declaring a different network, a block with an altered parent
//! triple, and malformed block bodies that must be refused without poisoning the prover handle.
use p3_field::{AbstractField, PrimeField32};
use specie_fold::*;
use specie_prover::air::block_tx24::{PI_NETWORK, PI_PARENT_PL};
use specie_prover::poseidon2::F;
use specie_prover::signing_domain::Network;
use plonky2::plonk::proof::ProofWithPublicInputs;

type Proof = ProofWithPublicInputs<F, C, D, NHO>;

/// Checks a wrong network and a wrong parent triple are each refused with their own error.
pub fn block_network_and_parent(
    prover: &FoldProver,
    block_wrap: &Proof,
    ring_wrap: &Proof,
    pw: &[[F; 12]],
    genesis: (&[F], &[u8; 32]),
) {
    let chain_net = prover.network().network_id();
    let other_net = Network::Mainnet.network_id();
    assert_ne!(chain_net, other_net);
    let declared = block_wrap.public_inputs[PI_NETWORK].as_canonical_u32()
        | (block_wrap.public_inputs[PI_NETWORK + 1].as_canonical_u32() << 16);
    assert_eq!(declared, chain_net);
    let mut wrong_net = block_wrap.clone();
    wrong_net.public_inputs[PI_NETWORK] = F::from_canonical_u32(other_net & 0xffff);
    wrong_net.public_inputs[PI_NETWORK + 1] = F::from_canonical_u32(other_net >> 16);
    let got = prover.prove_step(None, &wrong_net, &ring_wrap, &pw, 0, Some(genesis));
    assert_eq!(
        got.err(),
        Some(ProveError::BlockNetworkMismatch),
        "a block declaring network {other_net} on a chain whose genesis names {chain_net} must be refused natively"
    );

    let mut wrong_parent = block_wrap.clone();
    wrong_parent.public_inputs[PI_PARENT_PL] += F::one();
    let got = prover.prove_step(None, &wrong_parent, &ring_wrap, &pw, 0, Some(genesis));
    assert_eq!(
        got.err(),
        Some(ProveError::ParentTripleMismatch),
        "with the network intact the same inputs must pass the network guard and fail at the parent-triple \
         guard, or the refusal above was not attributable to the network check"
    );
}

/// Checks empty, truncated and garbage bodies yield no block and leave the prover state unchanged.
pub fn malformed_bodies(prover: &mut FoldProver) {
    let tip0 = prover.tree_root();
    let h0 = prover.height();
    let hdr = [0u8; specie_prover::header::HEADER_LEN];

    for (label, body) in [
        ("empty body", vec![]),
        ("truncated body", vec![0u8; 10]),
        ("garbage body", vec![0xABu8; 4096]),
    ] {
        assert!(prover.build_block_from_body(&hdr, &body, 128).is_none(), "outer: {label} ⇒ None");
        assert!(
            prover.build_block_from_body_with_release_witnesses(&hdr, &body, 128, &[]).is_none(),
            "inner: {label} ⇒ None"
        );
        assert!(prover.build_block_from_body_with_batch_witnesses(&hdr, &body, 128, &[]).is_none());
        assert_eq!(prover.tree_root(), tip0, "tip root unchanged after {label}");
        assert_eq!(prover.height(), h0, "height unchanged after {label}");
    }
    assert!(!prover.is_poisoned(), "a rejected body must NOT poison the handle");
}
