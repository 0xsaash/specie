//! Checks the in-circuit `c_nbits_to_target` against native `header::target_from_nbits`.
//! Covers the consensus difficulty band, including small exponents, and the out-of-band rejections.
//! This anchors the nBits-to-target weld: the fold forces the work proof's `PI_TARGET` to equal the
//! target the header's declared `nBits` decodes to. A wrong decode would let a producer use an easy
//! target under a hard-difficulty header, so the gadget must match native exactly.

use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use specie_fold::gadgets::c_nbits_to_target;
use specie_fold::{C, D, NHO};
use specie_prover::header::target_from_nbits;

/// Runs the gadget on `n_bits` and returns the 32-byte big-endian target from its public inputs.
fn gadget_target(n_bits: u32) -> [u8; 32] {
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let lo = b.add_virtual_target();
    let hi = b.add_virtual_target();
    let pi = c_nbits_to_target(&mut b, lo, hi);
    assert_eq!(pi.len(), 256);
    for t in &pi {
        b.register_public_input(*t);
    }
    let data = b.build::<C>();
    let mut pw = PartialWitness::new();
    pw.set_target(lo, KoalaBear::from_canonical_u32(n_bits & 0xffff));
    pw.set_target(hi, KoalaBear::from_canonical_u32(n_bits >> 16));
    let proof = data.prove(pw).expect("nbits gadget proves");

    let mut out = [0u8; 32];
    for s in 0..256 {
        if proof.public_inputs[s] == KoalaBear::one() {
            let (j, bit) = (s / 8, 7 - (s % 8));
            out[j] |= 1 << bit;
        }
    }
    out
}

/// Returns true if building or proving the gadget for `n_bits` fails (unsatisfiable).
fn gadget_rejects(n_bits: u32) -> bool {
    std::panic::catch_unwind(|| {
        let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let lo = b.add_virtual_target();
        let hi = b.add_virtual_target();
        let _ = c_nbits_to_target(&mut b, lo, hi);
        let data = b.build::<C>();
        let mut pw = PartialWitness::new();
        pw.set_target(lo, KoalaBear::from_canonical_u32(n_bits & 0xffff));
        pw.set_target(hi, KoalaBear::from_canonical_u32(n_bits >> 16));
        data.prove(pw)
    })
    .map(|r| r.is_err())
    .unwrap_or(true)
}

#[test]
fn nbits_gadget_matches_native() {
    let cases: [u32; 14] = [
        0x207f_ffff,
        0x1d00_ffff,
        0x1b04_04cb,
        0x1a05_db8b,
        0x1900_896c,
        0x1810_1010,
        0x1700_1234,
        0x1e01_0000,
        0x1c7f_ffff,
        0x0101_0000,
        0x0100_7fff,
        0x027f_ffff,
        0x0201_0001,
        0x0300_0001,
    ];
    for nb in cases {
        let native = target_from_nbits(nb).unwrap_or_else(|| panic!("native decodes {nb:#010x}"));
        let got = gadget_target(nb);
        assert_eq!(got, native, "in-circuit target must equal native target_from_nbits for {nb:#010x}");
    }
    println!("c_nbits_to_target matches native target_from_nbits across the difficulty band ({} cases)", cases.len());
}

#[test]
fn nbits_gadget_rejects_out_of_band() {
    assert!(gadget_rejects(0x2080_0000), "sign bit set must be unprovable");
    assert!(gadget_rejects(0x2100_0000), "exp 33 (above EXP_MAX) must be unprovable");
    assert!(gadget_rejects(0x0000_ffff), "exp 0 (target 0) must be unprovable");
    assert!(!gadget_rejects(0x0200_ffff), "exp 2 is admitted by the rules and must now be PROVABLE");
    assert!(!gadget_rejects(0x0101_0000), "exp 1 (target 1) is admitted by the rules and must be PROVABLE");
    println!("c_nbits_to_target rejects sign-set / exp 0 / exp>32, and admits exp 1-2 as the rules do");
}
