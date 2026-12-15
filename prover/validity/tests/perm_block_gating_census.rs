//! Census of which selector columns gate each Poseidon2 compression block in the block AIR.
//! The composed signature-block trace is 8,568 columns wide; 31 compression blocks of 215
//! columns each take 6,665 of them (78%), and width costs prover time. Moving work to a separate
//! AIR is measured to lose, because each extra table needs its own verifier gadget in the wrap
//! circuit. Overlaying blocks that can never fire on the same row is the remaining direction.
//! The test reports, per block, the non-permutation columns its constraints read (its gate and
//! inputs). It does not prove exclusivity: that needs the AIR's own selector constraints, and an
//! error there is a soundness bug. Treat the output as candidates only. Columns are static, so a
//! sample trace cannot answer this. Informational; run with `--release`; no proving.

#![recursion_limit = "256"]

use p3_air::BaseAir;
use p3_uni_stark::{get_symbolic_constraints, Entry, SymbolicExpression as SE, SymbolicVariable};
use specie_prover::air::block_tx24::{Op, COLUMNS, PERM_BASES, WIDTH as BLOCK_WIDTH};
use specie_prover::air::block_wots24::{BlockWotsAir, XMSS_COLUMNS, XMSS_BASE, XMSS_PERM_BASES, WOTS_PRE, WOTS_WIDTH};
use specie_prover::air::multi_wots_batch24::{PERM_BASES as BATCH_PERM_BASES, WIDTH as MB_WIDTH};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, PB2};
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// Collects every main-trace column an expression reads, visiting shared nodes once.
fn cols(e: &SE<F>, seen: &mut HashSet<*const SE<F>>, out: &mut BTreeSet<usize>) {
    if !seen.insert(e as *const SE<F>) {
        return;
    }
    match e {
        SE::Variable(SymbolicVariable { entry: Entry::Main { .. }, index, .. }) => {
            out.insert(*index);
        }
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
            cols(x, seen, out);
            cols(y, seen, out);
        }
        SE::Neg { x, .. } => cols(x, seen, out),
        _ => {}
    }
}

fn main_air() -> BlockWotsAir {
    use specie_prover::air::block_tx24::BlockAir;
    let c = Consts24::frozen();
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    BlockWotsAir {
        inner: BlockAir {
            c,
            depth: 2,
            segs: ops.len(),
            ops,
            economics: true,
            derive_emission: true,
            height: 0,
        },
        n_tx: 1,
    }
}

#[test]
fn report_which_columns_gate_each_compression_block() {
    let mut blocks: Vec<(String, usize)> = Vec::new();
    let name_at = |table: &[(&str, usize)], off: usize| -> BTreeMap<usize, String> {
        table.iter().map(|(n, c)| (c + off, n.to_string())).collect()
    };
    let block_names = name_at(COLUMNS, 0);
    let xmss_names = name_at(XMSS_COLUMNS, XMSS_BASE);
    for &b in PERM_BASES {
        blocks.push((block_names.get(&b).cloned().unwrap_or_else(|| format!("blk@{b}")), b));
    }
    for &b in BATCH_PERM_BASES {
        blocks.push((format!("mb@{b}"), b + BLOCK_WIDTH));
    }
    for &b in XMSS_PERM_BASES {
        blocks.push((xmss_names.get(&b).cloned().unwrap_or_else(|| format!("xm@{b}")), b));
    }

    println!("\n==== trace width accounting ====");
    println!("  composed width        {WOTS_WIDTH}");
    println!("  compression blocks    {} x {PB2} = {}", blocks.len(), blocks.len() * PB2);
    println!(
        "  share of width        {:.1}%",
        (blocks.len() * PB2) as f64 / WOTS_WIDTH as f64 * 100.0
    );
    println!("  everything else       {}", WOTS_WIDTH - blocks.len() * PB2);
    println!("  sections              block_tx24 0..{BLOCK_WIDTH}, mb {BLOCK_WIDTH}..{}, xmss {XMSS_BASE}..{WOTS_WIDTH}",
             BLOCK_WIDTH + MB_WIDTH);
    assert_eq!(blocks.len(), 31, "the census is written for the 31 known blocks");

    let in_block = |c: usize| blocks.iter().any(|&(_, b)| c >= b && c < b + PB2);

    let air = main_air();
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width).unwrap_or(0);
    assert_eq!(prep_w, WOTS_PRE, "preprocessed width is the composed WOTS_PRE");
    let cons = get_symbolic_constraints::<F, _>(&air, prep_w, 256);
    println!("  constraints           {}", cons.len());

    let mut gate_of: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for e in &cons {
        let mut seen = HashSet::new();
        let mut touched = BTreeSet::new();
        cols(e, &mut seen, &mut touched);
        let hit: Vec<usize> = blocks
            .iter()
            .filter(|&&(_, b)| touched.iter().any(|&c| c >= b && c < b + PB2))
            .map(|&(_, b)| b)
            .collect();
        if hit.is_empty() {
            continue;
        }
        let outside: BTreeSet<usize> = touched.iter().copied().filter(|&c| !in_block(c)).collect();
        for b in hit {
            gate_of.entry(b).or_default().extend(outside.iter().copied());
        }
    }

    println!("\n==== per compression block: the non-perm columns its constraints read ====");
    println!("     (its gate and its inputs — a SHARING CANDIDATE LIST, not a proof of exclusivity)\n");
    let nm = |c: usize| -> String {
        block_names
            .get(&c)
            .or_else(|| xmss_names.get(&c))
            .cloned()
            .unwrap_or_else(|| format!("c{c}"))
    };
    for (name, base) in &blocks {
        let g = gate_of.get(base).cloned().unwrap_or_default();
        let shown: Vec<String> = g.iter().take(14).map(|&c| nm(c)).collect();
        println!(
            "  {:<12} base {:<5} reads {:>4} non-perm col(s): {}{}",
            name,
            base,
            g.len(),
            shown.join(" "),
            if g.len() > 14 { " …" } else { "" }
        );
    }

    println!("\n==== pairs whose non-perm reads are DISJOINT ====");
    println!("     (necessary, NOT sufficient: disjoint inputs do not make two gates exclusive)\n");
    let mut pairs = 0usize;
    for i in 0..blocks.len() {
        for j in (i + 1)..blocks.len() {
            let a = gate_of.get(&blocks[i].1).cloned().unwrap_or_default();
            let b = gate_of.get(&blocks[j].1).cloned().unwrap_or_default();
            if a.is_empty() || b.is_empty() || !a.is_disjoint(&b) {
                continue;
            }
            pairs += 1;
            if pairs <= 25 {
                println!("  {:<12} / {:<12}", blocks[i].0, blocks[j].0);
            }
        }
    }
    println!("  {pairs} disjoint pair(s){}", if pairs > 25 { " (first 25 shown)" } else { "" });
    println!(
        "\n  Each overlaid block would save {PB2} columns ~= {:.1}s of a 1000-tx block prove\n  \
         at the measured ~6.4 ms/column, before any quotient-degree cost from gating.\n",
        PB2 as f64 * 0.0064
    );
}
