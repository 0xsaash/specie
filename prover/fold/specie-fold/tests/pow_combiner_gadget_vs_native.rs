//! Checks that the in-circuit PoW combiner c_pow_hash_combiner agrees with the native
//! Header::pow_hash on real headers.
//! The gadget takes the PoW words, reconstructs the committed header prefix, computes the digest and
//! the multi-block Blake3, and the test proves the circuit and compares the 32 output bytes. This is
//! the soundness anchor for the combiner: the fold recomputes exactly the native PoW hash.

use plonky2::iop::witness::PartialWitness;
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use specie_fold::gadgets::c_pow_hash_combiner;
use specie_fold::{C, D, NHO};
use specie_prover::header::{Header, ROOT_LEN};
use specie_prover::poseidon2_w24::Consts24;

fn sample(n_version: u32, nonce: u32) -> Header {
    Header {
        n_version, hash_prev: [3u8; 32], payload_root: [5u8; 32], n_time: 1_700_000_123,
        n_bits: 0x207f_ffff, n_nonce: nonce, state_root: [0u8; ROOT_LEN],
        rules_version: specie_prover::header::RULES_VERSION, extra_nonce: 0xDEAD_BEEF, ring_root: [0u8; ROOT_LEN],
        execution_root: [0u8; ROOT_LEN], bridge_root: [0u8; ROOT_LEN], base_fee: 21_000
    }
}

fn combiner_bytes(c: &Consts24, h: &Header) -> [u8; 32] {
    let pw = h.pow_words().expect("canonical");
    let limbs: Vec<KoalaBear> = pw.iter().flat_map(|w| w.iter().copied()).collect();
    assert_eq!(limbs.len(), specie_prover::header::POW_WORDS * 12);

    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let words: Vec<_> = limbs.iter().map(|&l| b.constant(l)).collect();
    let out = c_pow_hash_combiner(&mut b, c, &words);
    for w in &out { for bit in w { b.register_public_input(bit.target); } }
    let data = b.build::<C>();
    let proof = data.prove(PartialWitness::new()).expect("combiner gadget proves");
    let mut got = [0u8; 32];
    for i in 0..8 {
        for j in 0..32 {
            if proof.public_inputs[i * 32 + j] == KoalaBear::one() {
                got[i * 4 + j / 8] |= 1 << (j % 8);
            }
        }
    }
    got
}

#[test]
fn combiner_gadget_matches_native() {
    let c = Consts24::frozen();
    for h in [sample(1, 42), sample(7, 0xFFFF_0000), sample(0x0102_0304, 1)] {
        let native = h.pow_hash(&c).expect("native pow_hash");
        let got = combiner_bytes(&c, &h);
        assert_eq!(got, native, "in-circuit combiner must equal native pow_hash (n_version={})", h.n_version);
    }

    println!("c_pow_hash_combiner matches native pow_hash for all cases");
}
