//! Tests the depth contract of the path-opening gadget `gadgets::c_slot_opening_root`.
//! The gadget computes `prev = index - 1` in the field and range-proves it with `split_le` over
//! `siblings.len()` bits. Slot 0 (the sentinel) has no predecessor only while that range proof
//! excludes p-1, which depends on the depth. Every accepted path has depth 30 (native trees and the
//! witness bundle), where 30 bits cannot hold p-1; at depth 31 they can.
//! Outcomes are reported separately: CONSTRUCTION (builder refuses the shape), WITNESS (filling
//! fails), PROVING (constraint unsatisfied) and VERIFICATION (verifier rejects). Cases cover the
//! real gadget at depth 30, freely chosen bits, and depth 31 with and without the contract.
//! Dev FRI; run with `--release`.

use p3_field::{AbstractField, PrimeField32};
use p3_koala_bear::KoalaBear as F;
use plonky2::iop::target::Target;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use specie_fold::config::{C, D, NHO};
use specie_fold::gadgets::{c_slot_opening_root, SLOT_OPENING_MAX_DEPTH};
use specie_prover::poseidon2_w24::Consts24;

const P: u64 = 2_130_706_433;

#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    Verified,
    Construction(String),
    Witness(String),
    Proving(String),
    VerificationRejected,
}

fn w12(b: &mut CircuitBuilder<F, D, NHO>, seed: u32) -> [Target; 12] {
    core::array::from_fn(|i| b.constant(F::from_canonical_u32(seed + i as u32)))
}

fn real_gadget(depth: usize, index: u64) -> Outcome {
    let c24 = Consts24::frozen();
    let built = std::panic::catch_unwind(move || {
        let c24 = Consts24::frozen();
        let mut b = CircuitBuilder::<F, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let idx = b.constant(F::from_canonical_u32(index as u32));
        let leaf = w12(&mut b, 1000);
        let sibs: Vec<_> = (0..depth).map(|l| w12(&mut b, 2000 + 100 * l as u32)).collect();
        let root = c_slot_opening_root(&mut b, &c24, idx, &leaf, &sibs);
        for t in root {
            b.register_public_input(t);
        }
        b.build::<C>()
    });
    let data = match built {
        Ok(d) => d,
        Err(e) => return Outcome::Construction(panic_msg(e)),
    };
    let _ = &c24;
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let p = data.prove(PartialWitness::new());
        p.map(|p| data.verify(p).is_ok())
    })) {
        Err(e) => Outcome::Witness(panic_msg(e)),
        Ok(Err(e)) => Outcome::Proving(format!("{e}")),
        Ok(Ok(true)) => Outcome::Verified,
        Ok(Ok(false)) => Outcome::VerificationRejected,
    }
}

fn free_bits_replica(depth: usize, index: u64, bits: &[bool]) -> (Outcome, Option<Vec<u64>>) {
    assert_eq!(bits.len(), depth, "the replica needs one supplied bit per level");
    let bits_v = bits.to_vec();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let c24 = Consts24::frozen();
        let mut b = CircuitBuilder::<F, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let idx = b.constant(F::from_canonical_u32(index as u32));
        let one = b.one();
        let prev = b.sub(idx, one);

        let bt: Vec<_> = (0..depth).map(|_| b.add_virtual_bool_target_safe()).collect();
        let mut acc = b.zero();
        for (l, t) in bt.iter().enumerate() {
            let w = b.constant(F::from_canonical_u32(1u32 << l));
            acc = b.mul_add(t.target, w, acc);
        }
        b.connect(acc, prev);

        let leaf = w12(&mut b, 1000);
        let sibs: Vec<_> = (0..depth).map(|l| w12(&mut b, 2000 + 100 * l as u32)).collect();
        let mut node = leaf;
        for (l, sib) in sibs.iter().enumerate() {
            let left: [_; 12] = core::array::from_fn(|i| b.select(bt[l], sib[i], node[i]));
            let right: [_; 12] = core::array::from_fn(|i| b.select(bt[l], node[i], sib[i]));
            let cat: [_; 24] = core::array::from_fn(|i| if i < 12 { left[i] } else { right[i - 12] });
            node = specie_fold::gadgets::c_perm24(&mut b, &c24, cat);
        }
        for t in node {
            b.register_public_input(t);
        }
        let data = b.build::<C>();
        let mut pw = PartialWitness::new();
        for (t, v) in bt.iter().zip(bits_v.iter()) {
            pw.set_bool_target(*t, *v);
        }
        data.prove(pw).map(|proof| {
            let root: Vec<u64> =
                proof.public_inputs[..12].iter().map(|x| x.as_canonical_u32() as u64).collect();
            (data.verify(proof).is_ok(), root)
        })
    }));
    match r {
        Err(e) => (Outcome::Witness(panic_msg(e)), None),
        Ok(Err(e)) => (Outcome::Proving(format!("{e}")), None),
        Ok(Ok((true, root))) => (Outcome::Verified, Some(root)),
        Ok(Ok((false, _))) => (Outcome::VerificationRejected, None),
    }
}

fn panic_msg(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = e.downcast_ref::<String>() {
        s.clone()
    } else {
        "<non-string panic>".to_string()
    }
}

fn le_bits(v: u64, n: usize) -> Vec<bool> {
    (0..n).map(|i| (v >> i) & 1 == 1).collect()
}

#[test]
fn a_depth30_nonzero_index_verifies() {
    assert_eq!(real_gadget(30, 5), Outcome::Verified, "depth 30, index 5 must build, prove and verify");
    assert_eq!(real_gadget(30, (1u64 << 30) - 1 + 1), Outcome::Verified, "index 2^30 (prev = 2^30 − 1)");
}

#[test]
fn b_depth30_zero_index_is_rejected_and_by_what() {
    let o = real_gadget(30, 0);
    match &o {
        Outcome::Witness(m) => {
            println!("B: depth 30, index 0 — rejected at WITNESS GENERATION: {m}");
        }
        other => panic!("depth 30, index 0 must not produce a verified proof; got {other:?}"),
    }
    assert!(P - 1 >= (1u64 << 30), "the rejection rests on 2^30 <= p − 1");
}

#[test]
fn depth30_zero_index_with_freely_chosen_bits_is_unprovable() {
    let truncated = (P - 1) & ((1u64 << 30) - 1);
    let (o, _) = free_bits_replica(30, 0, &le_bits(truncated, 30));
    match &o {
        Outcome::Witness(m) => {
            println!("B2: depth 30, index 0, FREE bits {truncated} — rejected at WITNESS GENERATION \
                      (the connect partition), with unsatisfiability the arithmetic fact below: {m}");
        }
        other => panic!("freely chosen bits must not open the sentinel at depth 30; got {other:?}"),
    }
    assert!((1u64 << 30) - 1 < P - 1, "every 30-bit value is strictly below p − 1");
    assert!(P - 1 >= (1u64 << 30));
}

#[test]
fn c_depth31_is_refused_at_construction() {
    let o = real_gadget(31, 0);
    match &o {
        Outcome::Construction(m) => {
            assert!(m.contains("c_slot_opening_root: depth 31"), "wrong panic: {m}");
            println!("C: depth 31 — refused at CONSTRUCTION: {m}");
        }
        other => panic!("depth 31 must be refused before a circuit exists; got {other:?}"),
    }
    assert_eq!(SLOT_OPENING_MAX_DEPTH, 30);
}

#[test]
fn d_depth31_without_the_contract_admits_index_zero() {
    let (o, root) = free_bits_replica(31, 0, &le_bits(P - 1, 31));
    assert_eq!(o, Outcome::Verified, "at depth 31 the sentinel's opening is provable — the ceiling is load-bearing");
    println!("D: depth 31, index 0 VERIFIED without the contract; root[0] = {:?}", root.unwrap()[0]);
    assert!((P - 1) >> 30 != 0, "p − 1 does not fit in 30 bits");
}

#[test]
fn e_depth31_without_the_contract_has_two_paths_for_one_index() {
    let prev: u64 = 9;
    let alias = prev + P;
    assert!(alias < (1u64 << 31), "the alias must fit the depth-31 decomposition");
    let (o1, r1) = free_bits_replica(31, prev + 1, &le_bits(prev, 31));
    let (o2, r2) = free_bits_replica(31, prev + 1, &le_bits(alias, 31));
    assert_eq!(o1, Outcome::Verified, "the honest bit pattern verifies");
    assert_eq!(o2, Outcome::Verified, "and so does the alias — same index, different path");
    let (r1, r2) = (r1.unwrap(), r2.unwrap());
    assert_ne!(r1, r2, "the two accepted patterns must reach DIFFERENT roots, or this is not an alias");
    println!("E: depth 31, index {} — two verified roots: {} vs {}", prev + 1, r1[0], r2[0]);
    assert!(prev + P >= (1u64 << 30), "at depth 30 prev + p is out of range, so there is no second pattern");
}
