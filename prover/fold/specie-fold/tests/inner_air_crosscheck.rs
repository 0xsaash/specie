//! Checks that the fold verifies the same block_tx24 constraints the Lean proofs are about.
//! The extractor's region goldens and the Extracted*Proof.lean theorems derive from block_tx24's
//! canonical symbolic constraint set. This test computes a fingerprint of that set through the fold
//! crate's own block_tx24 dependency and compares it with the extractor's committed golden.
//! The fingerprint is the constraint count, the distinct DAG child-node count and a content digest
//! (operators, operand order, column indices, field constants). The content digest is implemented
//! independently here on purpose, so two crates disagreeing about block_tx24 makes the strings differ.
//! A constraint change trips the extractor goldens; repointing the fold at another inner AIR trips
//! this test. It is cheap and runs on every push in the fold consensus lane of the prover gate.

use p3_air::BaseAir;
use p3_matrix::Matrix as _;
use p3_uni_stark::{get_symbolic_constraints, SymbolicExpression as SE};
use specie_prover::air::block_tx24::{BlockAir, Op};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Consts24;
use std::collections::HashSet;
use std::rc::Rc;

fn visit(x: &Rc<SE<F>>, seen: &mut HashSet<*const SE<F>>) {
    if seen.insert(Rc::as_ptr(x)) {
        walk(x, seen);
    }
}
fn walk(e: &SE<F>, seen: &mut HashSet<*const SE<F>>) {
    match e {
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
            visit(x, seen);
            visit(y, seen);
        }
        SE::Neg { x, .. } => visit(x, seen),
        _ => {}
    }
}

fn content_digest(cons: &[SE<F>]) -> String {
    use p3_field::PrimeField32;
    use std::collections::HashMap;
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
    fn node(e: &SE<F>, memo: &mut HashMap<*const SE<F>, u64>) -> u64 {
        use p3_uni_stark::{Entry, SymbolicVariable};
        match e {
            SE::Variable(SymbolicVariable { entry, index, .. }) => {
                let (tag, off) = match entry {
                    Entry::Main { offset } => (1u64, *offset as u64),
                    Entry::Preprocessed { offset } => (2, *offset as u64),
                    Entry::Public => (3, 0),
                    _ => (4, 0),
                };
                h64(&[tag, off, *index as u64])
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
    fn memo_node(x: &Rc<SE<F>>, memo: &mut HashMap<*const SE<F>, u64>) -> u64 {
        let k = Rc::as_ptr(x);
        if let Some(v) = memo.get(&k) {
            return *v;
        }
        let v = node(x, memo);
        memo.insert(k, v);
        v
    }
    let mut memo: HashMap<*const SE<F>, u64> = HashMap::new();
    let mut acc: u64 = 0xff51_afd7_ed55_8ccd;
    for (i, e) in cons.iter().enumerate() {
        acc = h64(&[acc, i as u64, node(e, &mut memo)]);
    }
    format!("{acc:016x}")
}

#[test]
fn fold_inner_air_matches_the_extracted_block_tx24_fingerprint() {
    let air = BlockAir {
        c: Consts24::frozen(),
        depth: 2,
        segs: 3,
        ops: vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert],
        economics: true, derive_emission: true,
        height: 0,
    };
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
    let cons = get_symbolic_constraints::<F, _>(&air, prep_w, 256);

    let mut seen: HashSet<*const SE<F>> = HashSet::new();
    for e in &cons {
        walk(e, &mut seen);
    }
    let fp = format!(
        "block_tx24 canonical AIR (economics=true, depth=2, prep_w={prep_w}): constraints={} distinct_child_nodes={} content={}\n",
        cons.len(),
        seen.len(),
        content_digest(&cons)
    );

    let golden = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../formal/extracted/block_tx24_full_fingerprint.txt"
    ))
    .expect("read formal/extracted/block_tx24_full_fingerprint.txt");

    assert_eq!(
        fp, golden,
        "the fold's block_tx24 constraint fingerprint differs from the extractor's committed golden — the fold \
         and the Lean proofs are about DIFFERENT block_tx24 constraint sets. Reconcile: either block_tx24 \
         changed (regenerate the extractor goldens + the Extracted*Proof.lean proofs), or the fold's inner AIR \
         was repointed away from the block_tx24 the proofs target."
    );
}
