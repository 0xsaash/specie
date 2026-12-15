//! Generates the frozen proof-system (FRI challenger) hash anchor
//! `prover/validity/vendor/koalabear_poseidon2_v3_truth.json`.
//! The file holds the Poseidon2-KoalaBear round constants and golden permutation, hash_two and
//! commitment vectors. C++, Rust-native and in-circuit implementations must all reproduce them
//! byte for byte.
//!
//! Run: cargo run -p specie-prover --bin dump_constants --release  (writes into prover/validity/vendor/)

use std::fs::File;
use std::io::Write;

use p3_field::{AbstractField, PrimeField32};
use specie_prover::hash::commitment_of;
use specie_prover::poseidon2::{hash_two, perm_block, pend, Consts, Word, F, HF, N, PR, W};

fn u(x: F) -> u32 { x.as_canonical_u32() }

fn arr(name: &str, a: &[F], w: &mut impl Write) -> std::io::Result<()> {
    write!(w, "  \"{name}\": [")?;
    for (i, x) in a.iter().enumerate() {
        if i > 0 { write!(w, ",")?; }
        write!(w, "\"{:08X}\"", u(*x))?;
    }
    writeln!(w, "],")
}

fn vec_io(name: &str, input: [F; W], c: &Consts, w: &mut impl Write, last: bool) -> std::io::Result<()> {
    let (blk, _) = perm_block(c, &input);
    let out: [F; W] = core::array::from_fn(|i| blk[pend(HF - 1, i)]);
    write!(w, "    {{\"name\":\"{name}\",\"in\":[")?;
    for (i, x) in input.iter().enumerate() { if i > 0 { write!(w, ",")?; } write!(w, "\"{:08X}\"", u(*x))?; }
    write!(w, "],\"out\":[")?;
    for (i, x) in out.iter().enumerate() { if i > 0 { write!(w, ",")?; } write!(w, "\"{:08X}\"", u(*x))?; }
    write!(w, "]}}")?;
    writeln!(w, "{}", if last { "" } else { "," })
}

fn main() -> std::io::Result<()> {
    let c = Consts::frozen();
    let mut out: Box<dyn Write> = Box::new(File::create("vendor/koalabear_poseidon2_v3_truth.json")?);

    writeln!(out, "{{")?;
    writeln!(out, "  \"_comment\": \"Specie v3 FROZEN proof-system (FRI-challenger) hash: Poseidon2-KoalaBear width=16, x^3, RF=8 RP=20 (NOT the consensus digest — that is the width-24 poseidon2_w24 hash). C++/Rust-native/in-circuit MUST reproduce these golden vectors bit-for-bit. Values are canonical KoalaBear u32 as 8-hex. Constants are the vendored canonical NUMS round constants.\",")?;
    writeln!(out, "  \"field_prime\": \"7F000001\",")?;
    writeln!(out, "  \"width\": 16, \"sbox\": 3, \"rounds_f\": 8, \"half_external_rounds\": 4, \"rounds_p\": 20,")?;

    for k in 0..HF { arr(&format!("rc_beg_{k}"), &c.beg[k], &mut out)?; }
    {
        let p: Vec<F> = c.part.to_vec();
        arr("rc_part", &p, &mut out)?;
    }
    for k in 0..HF { arr(&format!("rc_end_{k}"), &c.end[k], &mut out)?; }
    let _ = PR;

    writeln!(out, "  \"permutation_vectors\": [")?;
    let zero = [F::zero(); W];
    let mut fib = [F::zero(); W]; fib[1] = F::one();
    for i in 2..W { fib[i] = fib[i - 1] + fib[i - 2]; }
    let seq: [F; W] = core::array::from_fn(|i| F::new(i as u32 + 1));
    let hi: [F; W] = core::array::from_fn(|_| F::new(0x7F00_0000));
    vec_io("zero16", zero, &c, &mut out, false)?;
    vec_io("fibonacci16", fib, &c, &mut out, false)?;
    vec_io("seq_1_16", seq, &c, &mut out, false)?;
    vec_io("near_p", hi, &c, &mut out, true)?;
    writeln!(out, "  ],")?;

    let word = |seed: u32| -> Word { core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 * 40503))) };
    let hx = |w: &Word| -> String { let mut s=String::from("["); for (i,x) in w.iter().enumerate(){ if i>0 {s.push(',');} s.push_str(&format!("\"{:08X}\"", u(*x))); } s.push(']'); s };
    writeln!(out, "  \"hash_two\": [")?;
    for j in 0..3u32 {
        let (a, b) = (word(j + 1), word(j + 100));
        let o = hash_two(&c, &a, &b);
        writeln!(out, "    {{\"a\":{},\"b\":{},\"out\":{}}}{}", hx(&a), hx(&b), hx(&o), if j < 2 {","} else {""})?;
    }
    writeln!(out, "  ],")?;

    writeln!(out, "  \"commitments\": [")?;
    let amounts = [0u64, 1, 100, 4294967295];
    for (j, &amt) in amounts.iter().enumerate() {
        let owner = word(j as u32 + 7);
        let salt = word(j as u32 + 70);
        let cc = commitment_of(&c, amt, &owner, &salt);
        writeln!(out, "    {{\"amount\":{},\"owner\":{},\"salt\":{},\"out\":{}}}{}",
                 amt, hx(&owner), hx(&salt), hx(&cc), if j + 1 < amounts.len() {","} else {""})?;
    }
    writeln!(out, "  ]")?;
    writeln!(out, "}}")?;
    let _ = N;
    println!("wrote vendor/koalabear_poseidon2_v3_truth.json");
    Ok(())
}
