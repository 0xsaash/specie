//! Circuit-level negative tests for the history accumulator's height range.
//! The append tests feed 24 boolean bits, so they cannot represent a height of 2^24 or reject it. These
//! tests build the composition the fold lanes use, `gadgets::c_hist_height_bits` (canonical 31-bit
//! split, `< p` band check, bits 24..31 asserted zero) feeding `c_hist_append`, in three forms:
//!   A. a height target (production entry): heights below 2^24 prove; 2^24, larger canonical heights
//!      and p-1 do not, so the high-bit asserts do the rejecting;
//!   B. free 31 bits, which can present non-canonical patterns: aliases `x + p` fail the band check,
//!      the 2^24 pattern fails the high bits;
//!   C. a mutation twin without the high-bit asserts: 2^24 and larger heights become admissible,
//!      showing that constraint is needed, while aliases are still rejected.
//! Small standalone circuits, dev recursion config, no fold proving. Run with `--release`.
use p3_field::{AbstractField, PrimeField64};
use p3_koala_bear::KoalaBear;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData};
use specie_fold::config::{C, D, NHO};
use specie_fold::gadgets::{c_hist_append, c_hist_height_bits, c_hist_height_gate_bits, c_hist_height_gate_bits_high_bits_unchecked_for_test, HIST_PEAKS, W12T};
use specie_prover::history_w24::{leaf, Frontier, HIST_MAX_HEIGHT};
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};

const P: u64 = KoalaBear::ORDER_U64;

fn idn(i: u64) -> [u8; 32] { let mut b = [0u8; 32]; b[..8].copy_from_slice(&i.to_le_bytes()); b[31] = 0x5A; b }
fn synth(c: &Consts24, count: u64) -> Frontier {
    Frontier { peaks: core::array::from_fn(|i| if (count >> i) & 1 == 1 { leaf(c, &idn(i as u64)) } else { ZERO12 }), count: count & ((1 << 24) - 1) }
}
fn w12(b: &mut CircuitBuilder<KoalaBear, D, NHO>) -> W12T { core::array::from_fn(|_| b.add_virtual_target()) }

enum Gate { HeightTarget, FreeBits, FreeBitsHighUnchecked }
struct Harness { data: CircuitData<KoalaBear, C, D, NHO>, height: Option<Target>, bits: Vec<BoolTarget>, peaks_in: [W12T; HIST_PEAKS], leaf: W12T }
fn build(gate: Gate) -> Harness {
    let c24 = Consts24::frozen();
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let peaks_in: [W12T; HIST_PEAKS] = core::array::from_fn(|_| w12(&mut b));
    let leaf = w12(&mut b);
    let (height, bits, hbits) = match gate {
        Gate::HeightTarget => { let h = b.add_virtual_target(); (Some(h), vec![], c_hist_height_bits(&mut b, h)) }
        Gate::FreeBits => { let bits: Vec<_> = (0..31).map(|_| b.add_virtual_bool_target_safe()).collect(); let hb = c_hist_height_gate_bits(&mut b, &bits); (None, bits, hb) }
        Gate::FreeBitsHighUnchecked => { let bits: Vec<_> = (0..31).map(|_| b.add_virtual_bool_target_safe()).collect(); let hb = c_hist_height_gate_bits_high_bits_unchecked_for_test(&mut b, &bits); (None, bits, hb) }
    };
    let out = c_hist_append(&mut b, &c24, &peaks_in, &hbits, &leaf);
    for s in &out { b.register_public_inputs(s); }
    Harness { data: b.build::<C>(), height, bits, peaks_in, leaf }
}
fn run(hz: &Harness, c: &Consts24, h: u64, x: &Word12) -> Option<[Word12; HIST_PEAKS]> {
    let entering = synth(c, h);
    let mut pw = PartialWitness::new();
    for i in 0..HIST_PEAKS { for k in 0..12 { pw.set_target(hz.peaks_in[i][k], entering.peaks[i][k]); } }
    for k in 0..12 { pw.set_target(hz.leaf[k], x[k]); }
    match hz.height {
        Some(t) => { assert!(h < P, "a height TARGET is a field element"); pw.set_target(t, KoalaBear::from_canonical_u64(h)); }
        None => { assert!(h < 1 << 31, "a bit PATTERN is 31 bits"); for (i, bt) in hz.bits.iter().enumerate() { pw.set_bool_target(*bt, (h >> i) & 1 == 1); } }
    }
    let proof = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| hz.data.prove(pw))) { Ok(Ok(p)) => p, _ => return None };
    let pis = proof.public_inputs.clone();
    if hz.data.verify(proof).is_err() { return None; }
    Some(core::array::from_fn(|i| core::array::from_fn(|k| pis[i * 12 + k])))
}

const IN_RANGE: [u64; 6] = [0, 1, 2, 5, 0x00AB_CDEF, (1 << 24) - 2];
const OUT_OF_RANGE: [u64; 6] = [1 << 24, (1 << 24) + 1, (1 << 24) + 5, 1 << 25, 1 << 30, P - 1];

#[test]
fn height_target_gate_rejects_2_pow_24_and_every_larger_canonical_height() {
    let c = Consts24::frozen();
    let hz = build(Gate::HeightTarget);
    let x = leaf(&c, &idn(0xBEEF));
    for h in IN_RANGE {
        let got = run(&hz, &c, h, &x).unwrap_or_else(|| panic!("height {h} (< 2^24) must prove"));
        let mut f = synth(&c, h); f.append(&c, &x).unwrap();
        assert_eq!(got, f.peaks, "exit frontier ≠ native at height {h}");
    }
    assert_eq!(HIST_MAX_HEIGHT, (1 << 24) - 2);
    assert!(run(&hz, &c, (1 << 24) - 1, &x).is_none(), "2^24 − 1: the append carry-out (capacity) rejects");
    for h in OUT_OF_RANGE {
        assert!(run(&hz, &c, h, &x).is_none(), "height {h:#x} (≥ 2^24) MUST be unprovable — the high-bit asserts");
    }
}

#[test]
fn free_bit_gate_rejects_aliases_and_2_pow_24() {
    let c = Consts24::frozen();
    let hz = build(Gate::FreeBits);
    let x = leaf(&c, &idn(0xCAFE));
    for h in IN_RANGE { assert!(run(&hz, &c, h, &x).is_some(), "canonical pattern {h} must prove"); }
    for xv in [0u64, 1, 5, (1 << 24) - 2] {
        let alias = xv + P;
        assert!(alias < 1 << 31);
        assert!(run(&hz, &c, alias, &x).is_none(), "alias pattern {alias:#x} (= {xv} + p) MUST be unprovable — the < p band check");
    }
    for h in OUT_OF_RANGE { assert!(run(&hz, &c, h, &x).is_none(), "pattern {h:#x} MUST be unprovable — the high-bit asserts"); }
}

#[test]
fn removing_the_high_bit_constraint_admits_2_pow_24_mutation_proof() {
    let c = Consts24::frozen();
    let hz = build(Gate::FreeBitsHighUnchecked);
    let x = leaf(&c, &idn(0xD00D));
    for h in IN_RANGE { assert!(run(&hz, &c, h, &x).is_some(), "canonical pattern {h} must still prove"); }
    for h in OUT_OF_RANGE {
        assert!(run(&hz, &c, h, &x).is_some(), "WITHOUT the high-bit asserts, height pattern {h:#x} must be ADMISSIBLE (else something other than the high-bit constraint rejects it and the coverage claim is wrong)");
    }
    for xv in [0u64, 5, (1 << 24) - 2] {
        assert!(run(&hz, &c, xv + P, &x).is_none(), "the band check still rejects the alias of {xv} without the high-bit asserts");
    }
    eprintln!("mutation twin: {} out-of-range heights admissible without the high-bit asserts; aliases still rejected", OUT_OF_RANGE.len());
}
