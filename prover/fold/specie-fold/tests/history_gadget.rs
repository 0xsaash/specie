//! Tests the history-accumulator gadgets against the native reference `specie_prover::history_w24`.
//! The circuit twins `gadgets::c_hist_*` must match it limb for limb on free inputs (synthetic
//! frontiers): every trailing-ones pattern for counts 0..40, the full carry chain at counts 2^k-1 and
//! 2^k for k in {1,5,12,23}, and the capacity boundary. Entering count 2^24-2 proves (every slot
//! occupied afterwards); 2^24-1 is unprovable because of the carry-out assert. The leaf and root
//! gadgets are checked against native values too. Small standalone circuits, dev recursion config,
//! no fold proving. Run with `--release`.
use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData};
use specie_fold::config::{C, D, NHO};
use specie_fold::gadgets::{c_hist_append, c_hist_leaf, c_hist_root, HIST_PEAKS, W12T};
use specie_prover::history_w24::{id_groups, leaf, Frontier, HIST_MAX_COUNT, HIST_MAX_HEIGHT};
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};

fn idn(i: u64) -> [u8; 32] { let mut b = [0u8; 32]; b[..8].copy_from_slice(&i.to_le_bytes()); b[31] = 0xA5; b }
fn synth(c: &Consts24, count: u64) -> Frontier {
    Frontier { peaks: core::array::from_fn(|i| if (count >> i) & 1 == 1 { leaf(c, &idn(i as u64)) } else { ZERO12 }), count }
}
fn w12(b: &mut CircuitBuilder<KoalaBear, D, NHO>) -> W12T { core::array::from_fn(|_| b.add_virtual_target()) }

struct AppendCircuit { data: CircuitData<KoalaBear, C, D, NHO>, peaks_in: [W12T; HIST_PEAKS], hbits: [BoolTarget; HIST_PEAKS], leaf: W12T }
fn build_append() -> AppendCircuit {
    let c24 = Consts24::frozen();
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let peaks_in: [W12T; HIST_PEAKS] = core::array::from_fn(|_| w12(&mut b));
    let hbits: [BoolTarget; HIST_PEAKS] = core::array::from_fn(|_| b.add_virtual_bool_target_safe());
    let leaf = w12(&mut b);
    let out = c_hist_append(&mut b, &c24, &peaks_in, &hbits, &leaf);
    for s in &out { b.register_public_inputs(s); }
    AppendCircuit { data: b.build::<C>(), peaks_in, hbits, leaf }
}
fn run_append(ac: &AppendCircuit, entering: &Frontier, x: &Word12) -> Option<[Word12; HIST_PEAKS]> {
    let mut pw = PartialWitness::new();
    for i in 0..HIST_PEAKS { for k in 0..12 { pw.set_target(ac.peaks_in[i][k], entering.peaks[i][k]); } }
    for i in 0..HIST_PEAKS { pw.set_bool_target(ac.hbits[i], (entering.count >> i) & 1 == 1); }
    for k in 0..12 { pw.set_target(ac.leaf[k], x[k]); }
    let proof = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ac.data.prove(pw))) { Ok(Ok(p)) => p, _ => return None };
    let pis = proof.public_inputs.clone();
    if ac.data.verify(proof).is_err() { return None; }
    Some(core::array::from_fn(|i| core::array::from_fn(|k| pis[i * 12 + k])))
}

#[test]
fn append_gadget_matches_native_for_counts_0_to_40_and_carry_chains() {
    let c = Consts24::frozen();
    let ac = build_append();
    let x = leaf(&c, &idn(0xF00D));
    let mut counts: Vec<u64> = (0..=40).collect();
    for k in [1u32, 5, 12, 23] { counts.push((1u64 << k) - 1); counts.push(1u64 << k); }
    for n in counts {
        let mut f = synth(&c, n);
        let got = run_append(&ac, &f, &x).unwrap_or_else(|| panic!("entering count {n} must prove"));
        f.append(&c, &x).unwrap();
        assert_eq!(got, f.peaks, "gadget exit frontier ≠ native at entering count {n} (slot-by-slot)");
        let land = n.trailing_ones() as usize;
        assert_eq!(f.peaks[land] != ZERO12, true); for i in 0..land { assert_eq!(f.peaks[i], ZERO12); }
    }
}

#[test]
fn append_gadget_capacity_boundary() {
    let c = Consts24::frozen();
    let ac = build_append();
    let x = leaf(&c, &idn(0xCAFE));
    let mut f = synth(&c, HIST_MAX_HEIGHT);
    let got = run_append(&ac, &f, &x).expect("entering count 2^24−2 must prove");
    f.append(&c, &x).unwrap();
    assert_eq!(f.count, HIST_MAX_COUNT); assert_eq!(got, f.peaks);
    assert!(got.iter().all(|p| *p != ZERO12));
    let full = synth(&c, HIST_MAX_COUNT);
    assert!(run_append(&ac, &full, &x).is_none(), "entering count 2^24−1 MUST be unprovable (carry-out)");
    assert_eq!(full.clone().append(&c, &x), Err(specie_prover::history_w24::HistError::OutOfRange));
}

#[test]
fn leaf_and_root_gadgets_match_native() {
    let c = Consts24::frozen();
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let groups: [Target; 16] = core::array::from_fn(|_| b.add_virtual_target());
    let out = c_hist_leaf(&mut b, &c, &groups);
    b.register_public_inputs(&out);
    let data = b.build::<C>();
    for i in [0u64, 1, 77, 0xDEAD_BEEF] {
        let id = idn(i);
        let g = id_groups(&id);
        let mut pw = PartialWitness::new();
        for k in 0..16 { pw.set_target(groups[k], g[k]); }
        let proof = data.prove(pw).unwrap();
        let got: Word12 = core::array::from_fn(|k| proof.public_inputs[k]);
        data.verify(proof).unwrap();
        assert_eq!(got, leaf(&c, &id), "leaf gadget ≠ native for id {i}");
    }
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let peaks: [W12T; HIST_PEAKS] = core::array::from_fn(|_| w12(&mut b));
    let bits: [BoolTarget; HIST_PEAKS] = core::array::from_fn(|_| b.add_virtual_bool_target_safe());
    let count = b.add_virtual_target();
    let root = c_hist_root(&mut b, &c, &peaks, &bits, count);
    b.register_public_inputs(&root);
    let data = b.build::<C>();
    for n in [1u64, 2, 3, 7, 8, 40, 1000, (1 << 12) + 5, HIST_MAX_COUNT] {
        let f = synth(&c, n);
        let mut pw = PartialWitness::new();
        for i in 0..HIST_PEAKS { for k in 0..12 { pw.set_target(peaks[i][k], f.peaks[i][k]); } pw.set_bool_target(bits[i], f.occupied(i)); }
        pw.set_target(count, KoalaBear::from_canonical_u64(n));
        let proof = data.prove(pw).unwrap();
        let got: Word12 = core::array::from_fn(|k| proof.public_inputs[k]);
        data.verify(proof).unwrap();
        assert_eq!(got, f.root(&c), "root gadget ≠ native at count {n}");
    }
}
