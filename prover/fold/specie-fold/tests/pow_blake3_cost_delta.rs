//! Measures the in-circuit cost of changing the PoW hash from Blake3 over a Poseidon2 digest of the
//! header (one Blake3 compression) to Blake3 over the full header plus digest (several chained
//! compressions), so the design choice rests on numbers.
//! It builds fold-config circuits, reads gate counts and degree bits for the current PoW lane and for
//! 1 and 7 independent Blake3 compressions, and projects the added gates and whether the production
//! fold (2^17 rows) would cross a degree-bits boundary. A measurement, not a pass/fail check.
//! Run with --release.

use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::iop::witness::PartialWitness;
use p3_koala_bear::KoalaBear;
use specie_fold::gadgets::{c_blake3_pow, c_canonical_msg_word, c_pow_fold, U32B};
use specie_fold::{C, D, NHO};
use specie_prover::poseidon2_w24::Consts24;

fn newb() -> CircuitBuilder<KoalaBear, D, NHO> {
    CircuitBuilder::new(CircuitConfig::standard_recursion_config_kb())
}

/// Builds a 12-word Blake3 message of 32 virtual boolean bits per word.
fn dummy_msg(b: &mut CircuitBuilder<KoalaBear, D, NHO>) -> [U32B; 12] {
    core::array::from_fn(|_| (0..32).map(|_| b.add_virtual_bool_target_safe()).collect())
}

/// Builds n independent Blake3 PoW compressions; returns (num_gates, degree_bits).
fn blake_n(n: usize) -> (usize, usize) {
    let mut b = newb();
    for _ in 0..n {
        let msg = dummy_msg(&mut b);
        let out = c_blake3_pow(&mut b, msg);
        for w in &out { for bit in w { b.register_public_input(bit.target); } }
    }
    let g = b.num_gates();
    let data = b.build::<C>();
    (g, data.common.degree_bits())
}

/// Builds the current PoW lane (Poseidon2 fold plus one Blake3); returns (gates, degree_bits).
fn current_pow_lane() -> (usize, usize) {
    let c = Consts24::frozen();
    let mut b = newb();
    let words: Vec<_> = (0..120).map(|_| b.add_virtual_target()).collect();
    let digest = c_pow_fold(&mut b, &c, &words);
    let msg12: [U32B; 12] = core::array::from_fn(|i| c_canonical_msg_word(&mut b, digest[i]));
    let out = c_blake3_pow(&mut b, msg12);
    for w in &out { for bit in w { b.register_public_input(bit.target); } }
    let g = b.num_gates();
    let data = b.build::<C>();
    (g, data.common.degree_bits())
}

#[test]
fn pow_blake3_cost_delta() {
    let dom_len = 8 + 4;
    let hdr_prefix = 324usize;
    let hdr_full = 356usize;
    let p2out = 48usize;
    let cur_in = dom_len + p2out;
    let new_in_prefix = dom_len + hdr_prefix + p2out;
    let new_in_full = dom_len + hdr_full + p2out;
    let blocks = |n: usize| (n + 63) / 64;
    println!("\n=== Blake3 compression count ===");
    println!("current  Blake3 input = {cur_in} B  -> {} compression(s)", blocks(cur_in).max(1));
    println!("new ({}-prefix hdr)  = {new_in_prefix} B  -> {} compressions",
        specie_prover::header::HEADER_LEN, blocks(new_in_prefix));
    println!("new (full 356 hdr)    = {new_in_full} B  -> {} compressions", blocks(new_in_full));

    let (g1, d1) = blake_n(1);
    let (g7, d7) = blake_n(7);
    let per_comp = (g7 as i64 - g1 as i64) / 6;
    println!("\n=== c_blake3_pow gate cost (fold plonky2 framework) ===");
    println!("1  compression : {g1:>7} gates  (circuit 2^{d1})");
    println!("7  compressions: {g7:>7} gates  (circuit 2^{d7})");
    println!("per-compression marginal: ~{per_comp} gates");

    let (gc, dc) = current_pow_lane();
    println!("\n=== current PoW lane (c_pow_fold + msg + 1 Blake3) ===");
    println!("{gc:>7} gates  (circuit 2^{dc})");

    let new_comps = blocks(new_in_full);
    let added = (new_comps as i64 - 1) * per_comp;
    println!("\n=== projection: outer Blake3 1 -> {new_comps} compressions ===");
    println!("added gates to the fold PoW lane: ~{added}  (+chaining feed-forward, minor)");
    println!("production fold today: 2^17 = {} rows", 1usize << 17);
    println!("NOTE: any circuit change re-bakes BOTH fold VKs + aggregate_kats regardless of size;");
    println!("      the size delta only matters if it crosses a degree-bits boundary (2^17 -> 2^18 ~doubles prove time).\n");
}
