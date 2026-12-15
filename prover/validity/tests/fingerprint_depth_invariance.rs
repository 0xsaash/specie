//! Checks whether the canonical constraint fingerprint describes the deployed constraint set.
//! `formal/extracted/block_tx24_full_fingerprint.txt` is taken over the block AIR at depth 2, and
//! `inner_air_crosscheck.rs` checks the fold crate against it, also at depth 2. Consensus runs at
//! depth 30, and the baked per-class verification keys are for that depth.
//! This test computes the same content digest at depth 2 and depth 30, for the canonical and
//! class-128 segment shapes, and at height 0 and a production-scale height, and asserts equality.
//! The digest is reimplemented here byte for byte so a shared-helper change cannot go unnoticed.
//!     cargo test --release --test fingerprint_depth_invariance -- --nocapture
#![recursion_limit = "256"]

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use p3_field::PrimeField32 as _;
use p3_air::BaseAir;
use p3_matrix::Matrix as _;
use p3_uni_stark::{get_symbolic_constraints, Entry, SymbolicExpression as SE};
use specie_prover::air::block_tx24::{BlockAir, Op};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Consts24;

fn h64(parts: &[u64]) -> u64 {
    let mut x: u64 = 0xcbf2_9ce4_8422_2325;
    for p in parts {
        for b in p.to_le_bytes() {
            x ^= b as u64;
            x = x.wrapping_mul(0x100_0000_01b3);
        }
    }
    x
}

fn memo_node(x: &Rc<SE<F>>, memo: &mut HashMap<*const SE<F>, u64>) -> u64 {
    let k = Rc::as_ptr(x);
    if let Some(v) = memo.get(&k) {
        return *v;
    }
    let v = node(x, memo);
    memo.insert(k, v);
    v
}

fn node(e: &SE<F>, memo: &mut HashMap<*const SE<F>, u64>) -> u64 {
    match e {
        SE::Variable(v) => {
            let (tag, off) = match v.entry {
                Entry::Main { offset } => (1u64, offset as u64),
                Entry::Preprocessed { offset } => (2, offset as u64),
                Entry::Public => (3, 0),
                _ => (4, 0),
            };
            h64(&[tag, off, v.index as u64])
        }
        SE::IsFirstRow => h64(&[10]),
        SE::IsLastRow => h64(&[11]),
        SE::IsTransition => h64(&[12]),
        SE::Constant(c) => h64(&[13, c.as_canonical_u32() as u64]),
        SE::Add { x, y, .. } => h64(&[20, memo_node(x, memo), memo_node(y, memo)]),
        SE::Sub { x, y, .. } => h64(&[21, memo_node(x, memo), memo_node(y, memo)]),
        SE::Mul { x, y, .. } => h64(&[22, memo_node(x, memo), memo_node(y, memo)]),
        SE::Neg { x, .. } => h64(&[23, memo_node(x, memo)]),
    }
}

fn content_digest(cons: &[SE<F>]) -> String {
    let mut memo: HashMap<*const SE<F>, u64> = HashMap::new();
    let mut acc: u64 = 0xff51_afd7_ed55_8ccd;
    for (i, e) in cons.iter().enumerate() {
        acc = h64(&[acc, i as u64, node(e, &mut memo)]);
    }
    format!("{acc:016x}")
}

fn child_nodes(e: &SE<F>, seen: &mut HashSet<*const SE<F>>) {
    let mut push = |x: &Rc<SE<F>>, seen: &mut HashSet<*const SE<F>>| {
        if seen.insert(Rc::as_ptr(x)) {
            child_nodes(x, seen);
        }
    };
    match e {
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
            push(x, seen);
            push(y, seen);
        }
        SE::Neg { x, .. } => push(x, seen),
        _ => {}
    }
}

fn canonical_ops() -> Vec<Op> {
    vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert]
}

fn class128_ops() -> Vec<Op> {
    let mut v = vec![Op::CoinbaseInsert];
    for _ in 0..128 {
        v.push(Op::InputDelete);
        v.push(Op::OutputInsert);
    }
    v
}

fn digest_of(depth: usize, ops: Vec<Op>, height: u64) -> (usize, usize, usize, String) {
    let c = Consts24::frozen();
    let air = BlockAir {
        c,
        depth,
        segs: ops.len(),
        ops,
        economics: true,
        derive_emission: true,
        height,
    };
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
    let cons = get_symbolic_constraints::<F, _>(&air, prep_w, 256);
    let mut seen = HashSet::new();
    for e in &cons {
        child_nodes(e, &mut seen);
    }
    (cons.len(), seen.len(), prep_w, content_digest(&cons))
}

#[test]
fn the_canonical_fingerprint_is_or_is_not_the_deployed_constraint_set() {
    let (n2, k2, p2, d2) = digest_of(2, canonical_ops(), 0);
    let (n30, k30, p30, d30) = digest_of(30, canonical_ops(), 0);
    eprintln!("---- block_tx24 symbolic constraints, by Merkle depth ----");
    eprintln!("  depth  2 : constraints {n2:>5}  child_nodes {k2:>7}  prep_w {p2:>3}  content {d2}");
    eprintln!("  depth 30 : constraints {n30:>5}  child_nodes {k30:>7}  prep_w {p30:>3}  content {d30}");
    eprintln!();
    if d2 == d30 {
        eprintln!("  DEPTH-INVARIANT: the depth-2 fingerprint IS the depth-30 constraint set, so the");
        eprintln!("  extractor's and the fold cross-check's depth-2 digests describe what the deployed");
        eprintln!("  circuit folds. parameter match is then already carried by those two gates.");
    } else {
        eprintln!("  NOT DEPTH-INVARIANT: the canonical fingerprint is taken at a depth the deployment");
        eprintln!("  does not use, so neither it nor `inner_air_crosscheck` pins the DEPLOYED constraint");
        eprintln!("  set. needs a fingerprint at the consensus depth before provenance means anything");
        eprintln!("  about the baked keys.");
    }
    let golden = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_full_fingerprint.txt"))
        .expect("the committed fingerprint must be readable");
    let want = golden.rsplit("content=").next().expect("the golden carries content=").trim();
    assert_eq!(d2, want,
        "this test's digest must reproduce the committed fingerprint; it does not, so nothing it \
         says about other depths is about the project's digest");
    assert_eq!((n2, k2, p2, &d2), (n30, k30, p30, &d30),
        "block_tx24's symbolic constraints are NOT depth-invariant: the canonical fingerprint is \
         taken at depth 2 and consensus runs at depth 30");

    let (nc, kc, pc, dc) = digest_of(30, class128_ops(), 0);
    eprintln!("  class-128 : constraints {nc:>5}  child_nodes {kc:>7}  prep_w {pc:>3}  content {dc}");
    assert_eq!((n30, k30, p30, &d30), (nc, kc, pc, &dc),
        "the constraint set depends on the SEGMENT SHAPE, so the canonical 3-op fingerprint says \
         nothing about the class-128 AIR the production circuit is built from");

    let (nh, kh, ph, dh) = digest_of(30, canonical_ops(), 1_000_000);
    eprintln!("  height 1e6: constraints {nh:>5}  child_nodes {kh:>7}  prep_w {ph:>3}  content {dh}");
    assert_eq!((n30, k30, p30, &d30), (nh, kh, ph, &dh),
        "the constraint set depends on the HEIGHT, so a fingerprint taken at height 0 says nothing \
         about the AIR at a production height");
}
