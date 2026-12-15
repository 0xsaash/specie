//! Audit control for the payload execution boundary. It exercises the production PoW combiner,
//! not a full aggregate.
//! A payload opening and a valid combiner proof do not establish execution of the payload.
//! The test shows the combiner proof binds the payload root through the header hash, while the
//! execution root stays zero. It claims nothing about mining, work proofs, native block validity
//! or any deployed-wallet exploit.
use plonky2::iop::witness::PartialWitness;
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use p3_field::{AbstractField, PrimeField32};
use p3_koala_bear::KoalaBear;
use specie_fold::{C, D, NHO};
use specie_prover::header::{Header, ROOT_LEN, payload_root};
use specie_prover::poseidon2_w24::Consts24;
use sha2::{Digest, Sha256};

#[test]
fn combiner_accepts_payload_opening_without_execution_binding() {
    let c = Consts24::frozen();
    let vectors: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../conformance/tx_kats.json")).unwrap();
    let hex = vectors["vectors"][0]["serialized_hex"].as_str().unwrap();
    let tx: Vec<u8> = (0..hex.len()).step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i+2], 16).unwrap()).collect();
    let parsed = specie_prover::tx_wire::deserialize(&tx).expect("canonical transaction wire");
    assert_eq!(parsed.serialize(), tx);
    let cb = specie_prover::tx_wire::coinbase_leaf(&[(
        specie_prover::state_machine::EMISSION_INITIAL, [KoalaBear::one(); 12])]);
    let honest_root = payload_root(&[cb.clone()]);
    let opening_root = payload_root(&[cb.clone(), tx.clone()]);
    let tx_leaf = Sha256::digest([&[0u8][..], &tx].concat());
    let opened: [u8; 32] = Sha256::digest(
        [&[1u8][..], &honest_root, tx_leaf.as_slice()].concat()).into();
    assert_eq!(opened, opening_root);
    let mut wrong_tx = tx.clone();
    wrong_tx[0] ^= 1;
    assert_ne!(payload_root(&[cb, wrong_tx]), opening_root);
    let mut header = Header {
        n_version: specie_prover::header::FORMAT_VERSION,
        hash_prev: [0; 32], payload_root: honest_root, n_time: 1_700_000_123,
        n_bits: 0x1e01_0000, n_nonce: 0, state_root: [0; ROOT_LEN],
        rules_version: specie_prover::header::RULES_VERSION, extra_nonce: 0,
        ring_root: [0; ROOT_LEN], execution_root: [0; ROOT_LEN],
        bridge_root: [0; ROOT_LEN], base_fee: 2,
    };
    let mut digests = Vec::new();
    for root in [header.payload_root, opening_root] {
        header.payload_root = root;
        let words = header.pow_words().unwrap();
        let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(
            CircuitConfig::standard_recursion_config_kb());
        let limbs: Vec<_> = words.iter().flatten().map(|&x| b.constant(x)).collect();
        let digest = specie_fold::gadgets::c_pow_hash_combiner(&mut b, &c, &limbs);
        for word in &digest { for bit in word { b.register_public_input(bit.target); } }
        let data = b.build::<C>();
        let proof = data.prove(PartialWitness::new()).unwrap();
        data.verify(proof.clone()).expect("combiner proof verifies");
        let mut got = [0u8; 32];
        for (i, bit) in proof.public_inputs.iter().enumerate() {
            got[i / 8] |= (bit.as_canonical_u32() as u8) << (i % 8);
        }
        assert_eq!(got, header.pow_hash(&c).unwrap());
        assert_eq!(header.execution_root, [0; ROOT_LEN]);
        let mut bad = proof;
        bad.public_inputs[0] = KoalaBear::one() - bad.public_inputs[0];
        assert!(data.verify(bad).is_err(), "wrong digest must fail verification");
        digests.push(got);
    }
    assert_ne!(digests[0], digests[1]);
}
