//! Golden known-answer vectors for the width-16 KoalaBear Poseidon2 used by the MMCS hash.
//! `permute16` and `hash_two` are the standard KoalaBear-16 Poseidon2 (8 full and 20 partial rounds,
//! cube S-box). This hash only commits STARK traces and is not part of ledger consensus, so a GPU
//! backend that reproduces these vectors byte for byte yields commitments that verify against the
//! existing verifying keys.
//! The test prints the vectors as canonical u32 values for a GPU harness to assert against:
//! `cargo test --release --test poseidon2_gpu_kat -- --nocapture`. It also checks that the
//! permutation is not the identity and is deterministic.

use specie_prover::poseidon2::{hash_two, permute16, Consts, F, N, W};
use p3_field::{AbstractField, PrimeField32};

fn u32s<const K: usize>(x: &[F; K]) -> [u32; K] {
    core::array::from_fn(|i| x[i].as_canonical_u32())
}
fn hex_row(x: &[u32]) -> String {
    x.iter().map(|v| format!("0x{v:08X}")).collect::<Vec<_>>().join(",")
}

#[test]
fn poseidon2_w16_koalabear_golden_kats() {
    let c = Consts::frozen();

    let mut v0: [F; W] = core::array::from_fn(|i| F::from_canonical_u32(i as u32));
    permute16(&mut v0);
    let mut v1: [F; W] = [F::zero(); W];
    permute16(&mut v1);
    let mut v2: [F; W] = core::array::from_fn(|i| F::from_canonical_u32(0x11111111u32.wrapping_mul(i as u32 + 1) & 0x7EFFFFFF));
    permute16(&mut v2);

    let a: [F; N] = core::array::from_fn(|i| F::from_canonical_u32(i as u32));
    let b: [F; N] = core::array::from_fn(|i| F::from_canonical_u32((i as u32) + 8));
    let h_ab = hash_two(&c, &a, &b);
    let zero: [F; N] = [F::zero(); N];
    let h_00 = hash_two(&c, &zero, &zero);

    println!("\n==== POSEIDON2 W16 KOALABEAR — GOLDEN GPU-PORT KATs (canonical u32) ====");
    println!("construction: NUMS KoalaBear-16 (default_koalabear_poseidon2_16); W=16, full=8, part=20, sbox=x^3");
    println!("permute16(0..15)          = [{}]", hex_row(&u32s(&v0)));
    println!("permute16(0^16)           = [{}]", hex_row(&u32s(&v1)));
    println!("permute16(spread)         = [{}]", hex_row(&u32s(&v2)));
    println!("hash_two(0..7, 8..15)[0:8]= [{}]", hex_row(&u32s(&h_ab)));
    println!("hash_two(0^8, 0^8)[0:8]   = [{}]", hex_row(&u32s(&h_00)));
    println!("==== end golden KATs ====\n");

    assert_ne!(u32s(&v0), core::array::from_fn::<u32, W, _>(|i| i as u32), "perm is not identity");
    let mut v0b: [F; W] = core::array::from_fn(|i| F::from_canonical_u32(i as u32));
    permute16(&mut v0b);
    assert_eq!(u32s(&v0), u32s(&v0b), "perm is deterministic");
}
