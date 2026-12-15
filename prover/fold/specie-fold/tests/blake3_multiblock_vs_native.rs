//! Validates the multi-block c_blake3_hash circuit gadget against native blake3::hash.
//! The gadget implements single-chunk chaining (start, middle and end/root flags with chaining-value
//! feed-forward). Message lengths include 0, 64-byte boundaries, 384 (6 blocks) and 402 (7 blocks).
//! The proof-of-work combiner preimage is 348 bytes (6 blocks).
//! All messages share one circuit and one prove.

use plonky2::iop::witness::PartialWitness;
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use specie_fold::gadgets::{c_blake3_hash, c_u32_const, U32B};
use specie_fold::{C, D, NHO};

type B = CircuitBuilder<KoalaBear, D, NHO>;

/// Splits msg into zero-padded 64-byte blocks of 16 LE words as circuit constants, plus lengths.
fn blocks_from_bytes(b: &mut B, msg: &[u8]) -> (Vec<[U32B; 16]>, Vec<u32>) {
    let (mut blocks, mut lens) = (Vec::new(), Vec::new());
    let mut i = 0;
    while i < msg.len() {
        let end = (i + 64).min(msg.len());
        let mut padded = [0u8; 64];
        padded[..end - i].copy_from_slice(&msg[i..end]);
        let words: [U32B; 16] = core::array::from_fn(|w| {
            c_u32_const(b, u32::from_le_bytes(padded[w * 4..w * 4 + 4].try_into().unwrap()))
        });
        blocks.push(words);
        lens.push((end - i) as u32);
        i = end;
    }
    if blocks.is_empty() {
        blocks.push(core::array::from_fn(|_| c_u32_const(b, 0)));
        lens.push(0);
    }
    (blocks, lens)
}

#[test]
fn c_blake3_hash_matches_native_multiblock() {
    let lens = [0usize, 1, 48, 63, 64, 65, 100, 384, 401, 402, 500];
    let msgs: Vec<Vec<u8>> = lens
        .iter()
        .map(|&n| (0..n).map(|k| (k as u8).wrapping_mul(37).wrapping_add(11)).collect())
        .collect();

    let mut b = B::new(CircuitConfig::standard_recursion_config_kb());
    for m in &msgs {
        let (blocks, blens) = blocks_from_bytes(&mut b, m);
        let out = c_blake3_hash(&mut b, &blocks, &blens);
        for w in &out {
            for bit in w {
                b.register_public_input(bit.target);
            }
        }
    }
    let data = b.build::<C>();
    let proof = data.prove(PartialWitness::new()).expect("multi-block blake3 gadget proves");

    let mut pi = 0usize;
    for (idx, m) in msgs.iter().enumerate() {
        let mut got = [0u8; 32];
        for i in 0..8 {
            for j in 0..32 {
                if proof.public_inputs[pi] == KoalaBear::one() {
                    got[i * 4 + j / 8] |= 1 << (j % 8);
                }
                pi += 1;
            }
        }
        let native = *blake3::hash(m).as_bytes();
        assert_eq!(got, native, "len {} ({} blocks): gadget != native blake3", m.len(), lens[idx].div_ceil(64).max(1));
    }
    println!("c_blake3_hash matches native for lengths {lens:?}");
}
