//! Regenerates the width-24 state-tree test corpus `node/consensus/tree_corpus.txt`.
//! Inserts 12 coin commitments, deletes the even ones, then records the root, one membership path
//! and one non-membership path (depth 64, 12-limb words).
//! The oracle is a naive recursive subtree rebuild, not the compact incremental arena of the C++
//! state tree, so agreement is a cross-algorithm and cross-language check.
//!
//! Run: cargo run --release --bin dump_tree_w24
use std::fs::File;
use std::io::Write;

use p3_field::AbstractField;
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};

const DEPTH: usize = 64;
const LIMB_BITS: usize = 31;

use specie_prover::poseidon2_w24::hexw as word_hex;
fn get_bit(k: &Word12, l: usize) -> bool {
    use p3_field::PrimeField32;
    (k[l / LIMB_BITS].as_canonical_u32() >> (l % LIMB_BITS)) & 1 == 1
}
fn coin(c: &Consts24, i: u32) -> Word12 {
    let owner: Word12 = core::array::from_fn(|j| F::new(i.wrapping_mul(2654435761).wrapping_add(j as u32 * 7)));
    let salt: Word12 = core::array::from_fn(|j| F::new(i.wrapping_mul(40503).wrapping_add(j as u32 * 13 + 1)));
    commitment_of_12(c, 100 + i as u64, &owner, &salt)
}

fn zero_ladder(c: &Consts24) -> Vec<Word12> {
    let mut z = vec![ZERO12; DEPTH + 1];
    for k in 1..=DEPTH {
        z[k] = hash_two_n12(c, &z[k - 1], &z[k - 1]);
    }
    z
}

fn subtree_root(c: &Consts24, z: &[Word12], items: &[Word12], level: usize) -> Word12 {
    if items.is_empty() {
        return z[level];
    }
    if level == 0 {
        return items[0];
    }
    let bit = level - 1;
    let (mut lft, mut rgt): (Vec<Word12>, Vec<Word12>) = (Vec::new(), Vec::new());
    for &it in items {
        if get_bit(&it, bit) {
            rgt.push(it);
        } else {
            lft.push(it);
        }
    }
    hash_two_n12(c, &subtree_root(c, z, &lft, level - 1), &subtree_root(c, z, &rgt, level - 1))
}

fn bits_above_match(a: &Word12, b: &Word12, level: usize) -> bool {
    for m in (level + 1)..DEPTH {
        if get_bit(a, m) != get_bit(b, m) {
            return false;
        }
    }
    true
}

fn path(c: &Consts24, z: &[Word12], items: &[Word12], key: &Word12) -> Vec<Word12> {
    let mut sibs = Vec::with_capacity(DEPTH);
    for level in 0..DEPTH {
        let kbit = get_bit(key, level);
        let sib: Vec<Word12> = items
            .iter()
            .copied()
            .filter(|it| bits_above_match(it, key, level) && get_bit(it, level) != kbit)
            .collect();
        sibs.push(subtree_root(c, z, &sib, level));
    }
    sibs
}

fn main() -> std::io::Result<()> {
    let c = Consts24::frozen();
    let z = zero_ladder(&c);
    let coins: Vec<Word12> = (0..12).map(|i| coin(&c, i)).collect();
    let live: Vec<Word12> = coins.iter().copied().enumerate().filter(|(i, _)| i % 2 == 1).map(|(_, c)| c).collect();

    let mut out = File::create("../../node/consensus/tree_corpus.txt")?;
    writeln!(out, "depth {DEPTH}")?;
    for cc in &coins {
        writeln!(out, "op insert {}", word_hex(cc))?;
    }
    for i in (0..coins.len()).step_by(2) {
        writeln!(out, "op delete {}", word_hex(&coins[i]))?;
    }
    let root = subtree_root(&c, &z, &live, DEPTH);
    writeln!(out, "root {}", word_hex(&root))?;

    let live_coin = &coins[1];
    let p = path(&c, &z, &live, live_coin);
    write!(out, "mem {} ", word_hex(live_coin))?;
    for l in 0..DEPTH {
        write!(out, "{}", if get_bit(live_coin, l) { 1 } else { 0 })?;
    }
    for pp in &p {
        write!(out, " {}", word_hex(pp))?;
    }
    writeln!(out)?;

    let gone = &coins[0];
    let p2 = path(&c, &z, &live, gone);
    write!(out, "non {} ", word_hex(gone))?;
    for l in 0..DEPTH {
        write!(out, "{}", if get_bit(gone, l) { 1 } else { 0 })?;
    }
    for pp in &p2 {
        write!(out, " {}", word_hex(pp))?;
    }
    writeln!(out)?;

    println!("wrote ../../node/consensus/tree_corpus.txt (width-24, root {})", word_hex(&root));
    Ok(())
}
