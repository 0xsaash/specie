//! Constraint extractor: runs the real `BlockAir::eval` (and other width-24 AIRs) over the vendored
//! `SymbolicAirBuilder`, captures every `assert_zero` as an expression tree, canonicalizes it,
//! filters to named gate regions, and emits the evaluated constraint algebra to golden files and
//! to Lean definitions under `formal/Specie/Gen`. Generated from the code, not hand-transcribed.
//! Default mode diffs the output against the checked-in goldens and fails on drift, forcing the
//! matching Lean model to be reconciled. Cost is small: traversals are memoized over the Rc DAG.
//! Regenerate after an intended gate change:
//!   EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract extract_grouping_constraints

#![recursion_limit = "256"]
mod common;
use p3_air::{Air, BaseAir};
use p3_field::PrimeField32 as _;
use p3_matrix::Matrix as _;
use p3_uni_stark::{get_symbolic_constraints, Entry, SymbolicAirBuilder, SymbolicExpression as SE, SymbolicVariable};
use specie_prover::air::ring24::{Ring24Air, ONODE_COL};
use specie_prover::air::work24::{Work24Air, CARB, PI_TARGET as W_PI_TARGET, PI_WORK as W_PI_WORK, RBIT, WBIT, WSC_DEC, WSC_LTR, NUM_PIS as W_NUM_PIS, WIDTH as W_WIDTH};
use specie_prover::air::membership24::{Membership24Air, NODE_COL};
use specie_prover::air::mint_commitment24::{MintCommitment24Air, CID_COL};
use specie_prover::air::registry_transition24::{RegistryTransition24Air, CNT_COL};
use specie_prover::poseidon2_w24::N2 as WN2;
use specie_prover::air::multi_wots_batch24::{MultiWotsBatchAir, D0_COL, D1_COL, E_COL, KPW_COL, LEFT_COL, MACC_COL, TACC_COL, WACC_COL, WORD_COL, IS_REAL_COL, BPERM_COL, MSP_COL};
use specie_prover::air::block_tx24::{ACB_COL, ASEC_COL, VSACC_COL, RELACC_COL, BLOAD_COL, BlockAir, Op, LKD_COL, LK2D_COL, CR_COL, RPNODE_COL, CB1_COL, FCB1_COL, FCB2_COL, FDB_COL, FMAX_COL, CB2_COL, CDHI_COL, CDLO_COL, DEL_COL, FEE_HI_COL, FEE_LO_COL, IAMT_COL, OSUM_COL, PREVDEL_COL, STXSW_COL, TXIDX_COL, BDACC_COL, PI_BRIDGE_OP_DIGEST, SLKTX_COL, PREVMAT_COL, SLO_SEG_COL, SLOCKW_COL, SRELW_COL, SREGW_COL, STXLOCKW_COL, SLF_COL, SRGTX_COL, SDIGFOLD_COL, SDIGRST_COL, SLASTOUT_COL, ANYDEL_COL, BIT_COL, SCB2_COL, NF_COL, RCFOLD_COL, RELPAIR_COL, RIGHTB_COL, NOUTL_COL, EM_COL_LO, EM_COL_HI, ECB1_COL, ECB2_COL, ARLO_COL, ARHI_COL, RL_COL_LO, RL_COL_HI, NINCAP_COL, NOUTCAP_COL, NIN_COL, NOUT_COL, FEE_DERIV_COL_LO, FEE_DERIV_COL_HI, SALTPERM_COL, RPPERM_COL, BFN_COL_LO, BFN_COL_HI, FD_COL_LO, PI_NETWORK, FSUM_LO_COL, ERA2_COL, ERA2_BLOCK_END_COL, SEC_DIV_COL, SEC_DIV_END_COL, SCB2C1_COL, SEGACC_COL, NINACC_COL, MAT2ACC_COL, SEC_LO_COL, SEC_HI_COL, SECBITS_COL, PI_HAS2MAT, AREL_COL, RELF_LO_COL, RELF_HI_COL, RELG_LO_COL, RELG_HI_COL};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Consts24;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

fn cols(e: &SE<F>, seen: &mut HashSet<*const SE<F>>, set: &mut BTreeSet<usize>) {
    match e {
        SE::Variable(SymbolicVariable { entry: Entry::Main { .. }, index, .. }) => {
            set.insert(*index);
        }
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
            visit(x, seen, set);
            visit(y, seen, set);
        }
        SE::Neg { x, .. } => visit(x, seen, set),
        _ => {}
    }
}
fn visit(x: &Rc<SE<F>>, seen: &mut HashSet<*const SE<F>>, set: &mut BTreeSet<usize>) {
    if seen.insert(Rc::as_ptr(x)) {
        cols(x, seen, set);
    }
}

fn pcols(e: &SE<F>, seen: &mut HashSet<*const SE<F>>, set: &mut BTreeSet<usize>) {
    match e {
        SE::Variable(SymbolicVariable { entry: Entry::Public, index, .. }) => {
            set.insert(*index);
        }
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
            pvisit(x, seen, set);
            pvisit(y, seen, set);
        }
        SE::Neg { x, .. } => pvisit(x, seen, set),
        _ => {}
    }
}
fn pvisit(x: &Rc<SE<F>>, seen: &mut HashSet<*const SE<F>>, set: &mut BTreeSet<usize>) {
    if seen.insert(Rc::as_ptr(x)) {
        pcols(x, seen, set);
    }
}

fn content_digest(cons: &[SE<F>]) -> String {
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

fn fmt(e: &SE<F>) -> String {
    match e {
        SE::Variable(v) => match v.entry {
            Entry::Main { offset } => format!("{}[{}]", if offset == 0 { "l" } else { "n" }, v.index),
            Entry::Preprocessed { offset } => format!("{}p[{}]", if offset == 0 { "l" } else { "n" }, v.index),
            Entry::Public => format!("pub[{}]", v.index),
            _ => "?".into(),
        },
        SE::IsFirstRow => "FIRST".into(),
        SE::IsLastRow => "LAST".into(),
        SE::IsTransition => "TRANS".into(),
        SE::Constant(c) => c.as_canonical_u32().to_string(),
        SE::Add { x, y, .. } => format!("({} + {})", fmt(x), fmt(y)),
        SE::Sub { x, y, .. } => format!("({} - {})", fmt(x), fmt(y)),
        SE::Neg { x, .. } => format!("(-{})", fmt(x)),
        SE::Mul { x, y, .. } => format!("({} * {})", fmt(x), fmt(y)),
    }
}

fn fmt_lean(e: &SE<F>) -> String {
    match e {
        SE::Variable(v) => match v.entry {
            Entry::Main { offset } => format!("({} {})", if offset == 0 { "l" } else { "n" }, v.index),
            Entry::Preprocessed { offset } => format!("({} {})", if offset == 0 { "lp" } else { "np" }, v.index),
            Entry::Public => format!("(pub_ {})", v.index),
            _ => "0".into(),
        },
        SE::IsFirstRow => "FIRST".into(),
        SE::IsLastRow => "LAST".into(),
        SE::IsTransition => "TRANS".into(),
        SE::Constant(c) => format!("({})", c.as_canonical_u32()),
        SE::Add { x, y, .. } => format!("({} + {})", fmt_lean(x), fmt_lean(y)),
        SE::Sub { x, y, .. } => format!("({} - {})", fmt_lean(x), fmt_lean(y)),
        SE::Neg { x, .. } => format!("(- {})", fmt_lean(x)),
        SE::Mul { x, y, .. } => format!("({} * {})", fmt_lean(x), fmt_lean(y)),
    }
}

fn write_or_check(path: &str, content: &str, label: &str) {
    if std::env::var("EXTRACT_WRITE").is_ok() {
        if let Some(dir) = std::path::Path::new(path).parent() {
            std::fs::create_dir_all(dir).unwrap();
        }
        std::fs::write(path, content).unwrap();
        eprintln!("wrote {label}: {path}");
    } else {
        let golden = std::fs::read_to_string(path).unwrap_or_else(|_| panic!("{label} missing at {path} — run once with EXTRACT_WRITE=1"));
        assert_eq!(content, golden, "{label} drifted — eval changed; reconcile the matching formal/Specie/Gen/Extracted*.lean proof + regenerate with EXTRACT_WRITE=1");
        eprintln!("{label} matches golden");
    }
}

struct Region {
    name: &'static str,
    namespace: &'static str,
    anchors: Vec<usize>,
    txt_path: &'static str,
    lean_path: &'static str,
    aliases: Vec<(String, String, String)>,
    identities: Option<&'static str>,
}

fn column_vocabulary(air: &str) -> Result<std::collections::HashMap<String, usize>, String> {
    let (symf, tables) = match air {
        "BlockAir" | "BlockWotsAir" => ("block_tx24_column_symbols.tsv",
            vec!["block_tx24_column_table.txt", "block_wots24_column_table.txt"]),
        "Work24Air" => ("work24_column_symbols.tsv", vec!["work24_column_table.txt"]),
        "BalanceWeld24Air" => ("balance_weld24_column_symbols.tsv",
            vec!["balance_weld24_column_table.txt"]),
        "MonoAdvance24Air" => ("mono_advance24_column_symbols.tsv",
            vec!["mono_advance24_column_table.txt"]),
        "WordCmp24Air" => ("word_cmp24_column_symbols.tsv",
            vec!["word_cmp24_column_table.txt"]),
        "NonmemOrder24Air" => ("nonmem_order24_column_symbols.tsv",
            vec!["nonmem_order24_column_table.txt"]),
        "Membership24Air" => ("membership24_column_symbols.tsv",
            vec!["membership24_column_table.txt"]),
        "MintCommitment24Air" => ("mint_commitment24_column_symbols.tsv",
            vec!["mint_commitment24_column_table.txt"]),
        "ChainIdFold24Air" => ("chain_id_fold24_column_symbols.tsv",
            vec!["chain_id_fold24_column_table.txt"]),
        "MultiWotsBatchAir" => ("multi_wots_batch24_column_symbols.tsv",
            vec!["multi_wots_batch24_column_table.txt"]),
        other => return Err(format!(
            "no column vocabulary is published for AIR `{other}`, so its identity golden cannot name \
             columns symbolically. work24 numbers its columns from 0 just as block_tx24 does and 319 of \
             those numbers are columns of both traces, so resolving against another space's vocabulary \
             would pin the wrong cells and still compile. Publish one in \
             ci/lean/gen_symbol_tables.py, or keep this region's golden absolute.")),
    };
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted");
    let raw = std::fs::read_to_string(format!("{dir}/{symf}"))
        .map_err(|e| format!("column vocabulary unreadable at {dir}/{symf}: {e}"))?;

    let mut by_col: std::collections::BTreeMap<usize, (String, bool)> = Default::default();
    for line in raw.lines() {
        let line = line.trim_end();
        if line.is_empty() || line.starts_with('#') { continue; }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 3 {
            return Err(format!("{symf}: expected symbol<TAB>column<TAB>head in `{line}`"));
        }
        let col: usize = f[1].parse().map_err(|_| format!("{symf}: `{}` is not a column", f[1]))?;
        if by_col.insert(col, (f[0].to_string(), f[2] == "head")).is_some() {
            return Err(format!("{symf}: column {col} appears twice — not a bijection"));
        }
    }
    if by_col.is_empty() { return Err(format!("{symf}: no rows")); }
    let top = *by_col.keys().next_back().unwrap();
    if by_col.len() != top + 1 {
        return Err(format!("{symf}: {} symbol(s) for columns 0..={top} — a gap would let one block's \
                            names run over the next block's columns", by_col.len()));
    }
    let mut heads: Vec<usize> = Vec::new();
    for t in &tables {
        let tx = std::fs::read_to_string(format!("{dir}/{t}"))
            .map_err(|e| format!("column table unreadable at {dir}/{t}: {e}"))?;
        for line in tx.lines() {
            let line = line.trim_end();
            if line.is_empty() || line.starts_with('#') { continue; }
            let f: Vec<&str> = line.split('\t').collect();
            let col: usize = f[1].parse().map_err(|_| format!("{t}: `{}` is not a column", f[1]))?;
            if col <= top { heads.push(col); }
        }
    }
    heads.sort_unstable();
    heads.dedup();
    for &h in &heads {
        if h < top && !by_col[&h].1 {
            return Err(format!("{symf}: column {h} is a named column of {tables:?} but is not a block \
                                head here — the vocabulary's block boundaries are not the AIR's"));
        }
    }
    let mut vocab = std::collections::HashMap::new();
    let mut head_sym = String::new();
    let mut head_col = 0usize;
    for (&col, (sym, is_head)) in by_col.iter() {
        if *is_head { head_sym = sym.clone(); head_col = col; }
        let want = if col == head_col { head_sym.clone() } else { format!("{head_sym}_{}", col - head_col) };
        if *sym != want {
            return Err(format!("{symf}: column {col} is `{sym}` where the block opened at {head_col} by \
                                `{head_sym}` makes it `{want}` — the offset scheme does not hold"));
        }
        if vocab.insert(sym.clone(), col).is_some() {
            return Err(format!("{symf}: the symbol `{sym}` names two columns"));
        }
    }
    Ok(vocab)
}

fn desymbolize(expr: &str, vocab: &std::collections::HashMap<String, usize>) -> Result<String, String> {
    let b = expr.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(b.len());
    let mut i = 0usize;
    while i < b.len() {
        if b[i] == b'(' && i + 3 < b.len() && (b[i + 1] == b'l' || b[i + 1] == b'n') && b[i + 2] == b' ' {
            let mut j = i + 3;
            while j < b.len() && b[j] != b')' { j += 1; }
            if j < b.len() {
                let tok = &expr[i + 3..j];
                if !tok.is_empty() && !tok.as_bytes()[0].is_ascii_digit() {
                    let col = vocab.get(tok).ok_or_else(|| format!(
                        "the identity expression names `{tok}` in an `{}` position, which is not a column \
                         symbol of this space", b[i + 1] as char))?;
                    out.push(b'(');
                    out.push(b[i + 1]);
                    out.push(b' ');
                    out.extend_from_slice(col.to_string().as_bytes());
                    out.push(b')');
                    i = j + 1;
                    continue;
                }
                return Err(format!(
                    "the identity expression holds `({} {})`, an ABSOLUTE main-trace column. A golden that \
                     names a column by number is not stable across a column insert, which is the whole \
                     reason the vocabulary exists — regenerate it with ci/lean/gen_gate_identities.py.",
                    b[i + 1] as char, tok));
            }
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8(out).map_err(|e| format!("desymbolized expression is not UTF-8: {e}"))
}
#[test]
fn column_vocabulary_verifies_and_desymbolizes() {
    let blk = column_vocabulary("BlockAir").expect("block vocabulary");
    let wots = column_vocabulary("BlockWotsAir").expect("the WOTS extension shares the block vocabulary");
    assert_eq!(blk.len(), wots.len(), "BlockAir and BlockWotsAir must share one vocabulary");
    let wk = column_vocabulary("Work24Air").expect("work24 vocabulary");

    assert_eq!(blk["c_INO"], 0, "c_INO is block column 0");
    assert_eq!(wk["w_WBIT"], 0, "w_WBIT is work column 0");
    assert_eq!(wk["w_RBIT"], 256, "w_RBIT is work column 256");
    assert!(blk.contains_key("c_TXIDX"), "TXIDX is a named block column");
    assert!(!blk.contains_key("w_RBIT"), "a work symbol must not resolve in the block vocabulary");
    assert!(!wk.contains_key("c_TXIDX"), "a block symbol must not resolve in the work vocabulary");

    assert!(column_vocabulary("Ring24Air").is_err(), "an unpublished space must refuse");

    let txidx = blk["c_TXIDX"];
    let got = desymbolize("((lp 8) * (((l c_TXIDX) - (n c_TXIDX)) - (pub_ 13)))", &blk).unwrap();
    assert_eq!(got, format!("((lp 8) * (((l {txidx}) - (n {txidx})) - (pub_ 13)))"),
               "lp/np/pub_ index other spaces and must be left exactly as they are");
    assert_eq!(desymbolize("(FIRST * (l c_INO))", &blk).unwrap(), "(FIRST * (l 0))");
    assert_eq!(desymbolize("((1) - (2130706433))", &blk).unwrap(), "((1) - (2130706433))",
               "a constant is not an accessor");

    let e = desymbolize("(l c_NOT_A_COLUMN)", &blk).unwrap_err();
    assert!(e.contains("not a column symbol"), "unknown symbol must say so, got: {e}");
    let e = desymbolize("(l 4373)", &blk).unwrap_err();
    assert!(e.contains("ABSOLUTE main-trace column"),
            "a golden that still numbers its columns must refuse, got: {e}");
    assert!(desymbolize("(l w_RBIT)", &blk).is_err(),
            "a work symbol in a block golden must refuse, not resolve");
}

fn resolve_identity(bodies: &[String], alias: &str, expr: &str) -> Result<usize, String> {
    let hits: Vec<usize> = bodies.iter().enumerate().filter(|(_, b)| b.as_str() == expr).map(|(i, _)| i).collect();
    match hits.len() {
        1 => Ok(hits[0]),
        0 => Err(format!(
            "IDENTITY `{alias}`: NO extracted gate has this expression. The constraint was CHANGED or REMOVED. \
             Reconcile the obligation deliberately — do NOT re-point the alias at a different constraint, and do \
             NOT add range assumptions so that whatever replaced it will lift.\n  expected: {expr}")),
        n => Err(format!(
            "IDENTITY `{alias}`: {n} extracted gates share this expression (positions {hits:?}) — AMBIGUOUS, so an \
             identity cannot be built from it.")),
    }
}

thread_local! {
    static UNRESOLVED_IDENTITIES: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn assert_identities_resolved() {
    let found = UNRESOLVED_IDENTITIES.with(|v| std::mem::take(&mut *v.borrow_mut()));
    let n = found.iter().filter(|e| !e.starts_with("  ")).count();
    assert!(
        found.is_empty(),
        "{} stable gate {} could not be resolved — the AIR CHANGED these obligations.\n\
         Reconcile EACH one deliberately: take the new expression from the regenerated `gcN` def, keep the \
         alias NAME (consumers depend on it), and update the consuming proof's STATEMENT in the same commit. \
         Do NOT re-point an alias at a different constraint, and do NOT add range assumptions so that \
         whatever replaced it will lift.\n\
         Each listed region's Lean was left unwritten, so no half-model was committed.\n\n{}",
        n,
        if n == 1 { "identity" } else { "identities" },
        found.join("\n"),
    );
}

struct Extracted {
    cons: Vec<SE<F>>,
    air: &'static str,
}

fn extract_of<A>(air: &A, preprocessed_width: usize, num_public_values: usize) -> Extracted
where
    A: Air<SymbolicAirBuilder<F>>,
{
    Extracted {
        cons: get_symbolic_constraints::<F, _>(air, preprocessed_width, num_public_values),
        air: std::any::type_name::<A>().rsplit("::").next().unwrap_or("UNKNOWN_AIR"),
    }
}

fn emit_region(cons: &Extracted, r: &Region) {
    let _ = emit_region_n(cons, r, 100);
}

fn emit_region_pi(cons: &Extracted, r: &Region, pi_anchors: &[usize]) {
    let _ = emit_region_sel(cons, r, pi_anchors, 100);
}

fn emit_region_n(cons: &Extracted, r: &Region, max_nodes: usize) {
    let _ = emit_region_sel(cons, r, &[], max_nodes);
}

fn emit_region_sel(cons: &Extracted, r: &Region, pi_anchors: &[usize], max_nodes: usize) -> Vec<String> {
    let mut small: Vec<(String, &SE<F>)> = Vec::new();
    let mut consumers = 0usize;
    for e in &cons.cons {
        let mut seen: HashSet<*const SE<F>> = HashSet::new();
        let mut set = BTreeSet::new();
        cols(e, &mut seen, &mut set);
        let mut pseen: HashSet<*const SE<F>> = HashSet::new();
        let mut pset = BTreeSet::new();
        pcols(e, &mut pseen, &mut pset);
        if r.anchors.iter().any(|a| set.contains(a)) || pi_anchors.iter().any(|a| pset.contains(a)) {
            if seen.len() < max_nodes {
                small.push((fmt(e), e));
            } else {
                consumers += 1;
            }
        }
    }
    small.sort_by(|a, b| a.0.cmp(&b.0));
    small.dedup_by(|a, b| a.0 == b.0);

    assert!(
        !small.is_empty(),
        "region `{}` matched NO gate: its anchors ({} main cols, {} PIs) name columns the AIR no longer \
         constrains. Writing this would REPLACE the region's model with nothing and every consumer would \
         fail somewhere else. Re-anchor it on the columns the fact lives in now.",
        r.name, r.anchors.len(), pi_anchors.len()
    );

    let anchors_s = r.anchors.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(",");
    let pi_anchors_s = if pi_anchors.is_empty() { String::new() } else {
        format!(" Anchor public inputs: [{}].",
                pi_anchors.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(","))
    };
    let txt = format!(
        "# {} gates — EXTRACTED from the AIR eval via SymbolicAirBuilder (option-3).\n\
         # Anchor columns: [{anchors_s}].{pi_anchors_s} l[c]/n[c]=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.\n\
         # {} small defining gates below; {} large Poseidon2 CONSUMERS of these columns are counted, not expanded.\n\
         # Faithful-by-construction: generated from eval, not hand-transcribed.\n{}\n",
        r.name, small.len(), consumers,
        small.iter().map(|(s, _)| s.as_str()).collect::<Vec<_>>().join("\n")
    );
    write_or_check(r.txt_path, &txt, &format!("{} string golden", r.name));

    let mut lean = String::new();
    lean += &format!("-- AUTO-GENERATED from {}::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.\n", cons.air);
    lean += &format!("-- {} gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.\n", r.name);
    lean += "set_option linter.unusedVariables false\n\n";
    lean += &format!("namespace {}\n\nabbrev Row := Nat → Int\n\n", r.namespace);
    let mut alias_idx: Vec<Option<usize>> = vec![None; r.aliases.len()];
    for (i, (s, e)) in small.iter().enumerate() {
        lean += &format!("def gc{i} (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := {}\n", fmt_lean(e));
        for (ai, (_, canon, _)) in r.aliases.iter().enumerate() {
            if s.contains(canon.as_str()) {
                alias_idx[ai] = Some(i);
            }
        }
    }
    lean += "\n";
    let mut ident_by_idx: std::collections::BTreeMap<usize, String> = Default::default();
    if let Some(idpath) = r.identities {
        let full = format!("{}/../../{}", env!("CARGO_MANIFEST_DIR"), idpath);
        let raw = std::fs::read_to_string(&full)
            .unwrap_or_else(|e| panic!("{} identity golden unreadable at {full}: {e}", r.name));
        let bodies: Vec<String> = small.iter().map(|(_, e)| fmt_lean(e)).collect();
        let vocab = column_vocabulary(cons.air)
            .unwrap_or_else(|e| panic!("{} identity golden: {e}", r.name));
        let mut rows = 0usize;
        let mut region_unresolved = 0usize;
        lean += "\n-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted\n";
        lean += "-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`\n";
        lean += "-- position: one inserted constraint renumbers every later gate, and a consumer naming the old\n";
        lean += "-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.\n";
        lean += &format!("-- golden: {idpath}\n");
        for line in raw.lines() {
            let line = line.trim_end();
            if line.is_empty() || line.starts_with('#') { continue; }
            let mut it = line.splitn(3, '\t');
            let (alias, _role, expr) = match (it.next(), it.next(), it.next()) {
                (Some(a), Some(r0), Some(e)) => (a, r0, e),
                _ => panic!("{} identity golden: expected alias<TAB>role<TAB>expr in `{line}`", r.name),
            };
            let expr_num: String = match desymbolize(expr, &vocab) {
                Ok(e) => e,
                Err(e) => {
                    UNRESOLVED_IDENTITIES.with(|v| v.borrow_mut().push(
                        format!("{} IDENTITY `{alias}`: {e}", r.name)));
                    region_unresolved += 1;
                    continue;
                }
            };
            let expr = expr_num.as_str();
            match resolve_identity(&bodies, alias, expr).map_err(|e| format!("{} {e}", r.name)) {
                Ok(i) => {
                    ident_by_idx.insert(i, alias.to_string());
                    lean += &format!("/-- identity-pinned gate `{alias}`: resolved by exact expression; `{alias}_at` records today's position. -/\n");
                    lean += &format!("def {alias} (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := {expr}\n");
                    lean += &format!("theorem {alias}_at : {alias} = gc{i} := rfl\n");
                    rows += 1;
                }
                Err(msg) => {
                    UNRESOLVED_IDENTITIES.with(|v| v.borrow_mut().push(msg));
                    region_unresolved += 1;
                }
            }
        }
        if region_unresolved > 0 {
            let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/target/unresolved-identities");
            std::fs::create_dir_all(dir).unwrap();
            let path = format!("{dir}/{}.bodies.txt", r.name);
            let dump = bodies.iter().enumerate()
                .map(|(i, b)| format!("gc{i}\t{b}"))
                .collect::<Vec<_>>().join("\n");
            std::fs::write(&path, format!("# {} — {} current gate bodies, `fmt_lean` spelling (the TSV's own \
                column 3). Copy the replacement expression from here.\n{dump}\n", r.name, bodies.len())).unwrap();
            UNRESOLVED_IDENTITIES.with(|v| v.borrow_mut().push(format!("  -> current bodies of `{}`: {path}", r.name)));
            return small.into_iter().map(|(t, _)| t).collect();
        }
        assert!(rows > 0, "{} identity golden listed no aliases", r.name);
        lean += &format!("-- {rows} identity-pinned gates.\n");
    }

    let mut alias_failed = false;
    for (ai, (aname, canon, doc)) in r.aliases.iter().enumerate() {
        match alias_idx[ai] {
            Some(i) => {
                lean += &format!("/-- {doc} -/\n");
                let target = ident_by_idx.get(&i).cloned().unwrap_or_else(|| format!("gc{i}"));
                lean += &format!("abbrev {aname} : Row → Row → Row → Row → Row → Int → Int → Int → Int := {target}\n");
                lean += &format!(
                    "theorem {aname}_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :\n  \
                     {aname} l n lp np pub_ FIRST LAST TRANS = {} := rfl\n\n",
                    fmt_lean(&small[i].1));
            }
            None => {
                UNRESOLVED_IDENTITIES.with(|v| v.borrow_mut().push(format!(
                    "{} NAMED ALIAS `{aname}`: no extracted gate contains `{canon}`. The constraint changed \
                     operands or was removed. Re-point the KEY at the column constant the constraint now \
                     uses — never at a different gate.", r.name)));
                alias_failed = true;
            }
        }
    }
    if alias_failed {
        return small.into_iter().map(|(t, _)| t).collect();
    }
    lean += &format!("end {}\n", r.namespace);
    write_or_check(r.lean_path, &lean, &format!("{} auto-translated Lean", r.name));
    small.into_iter().map(|(t, _)| t).collect()
}


#[test]
fn identity_resolver_selects_by_structure_and_fails_closed() {
    let b = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<String>>();
    let target = "(FIRST * (l 2961))";

    let at0 = b(&[target, "(l 1)", "(l 2)"]);
    let at2 = b(&["(l 1)", "(l 2)", target]);
    let inserted = b(&["(l 9)", "(l 1)", "(l 8)", "(l 2)", target]);
    assert_eq!(resolve_identity(&at0, "a", target), Ok(0));
    assert_eq!(resolve_identity(&at2, "a", target), Ok(2), "reordering must not change the SELECTION");
    assert_eq!(resolve_identity(&inserted, "a", target), Ok(4),
        "an insertion moves the POSITION (4, not 0) while the alias still names the same constraint — that is          the whole point: the position is an extraction detail");

    let gone = resolve_identity(&b(&["(l 1)", "(l 2)"]), "a", target).unwrap_err();
    assert!(gone.contains("NO extracted gate"), "{gone}");
    assert!(gone.contains("do NOT re-point"), "the message must forbid the tempting fix: {gone}");

    let changed = resolve_identity(&b(&["(FIRST * (l 2962))"]), "a", target).unwrap_err();
    assert!(changed.contains("NO extracted gate"),
        "a one-character difference must NOT resolve — substring or fuzzy matching is how an alias silently          slides onto a neighbouring constraint: {changed}");

    let dup = resolve_identity(&b(&[target, "(l 1)", target]), "a", target).unwrap_err();
    assert!(dup.contains("AMBIGUOUS") && dup.contains("[0, 2]"), "{dup}");
}

#[test]
fn extract_grouping_constraints() {
    let c = Consts24::frozen();
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    let air = BlockAir { c, depth: 2, segs: ops.len(), ops, economics: true, derive_emission: true, height: 0 };
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
    let cons = extract_of(&air, prep_w, 256);

    let mut all_child_nodes: HashSet<*const SE<F>> = HashSet::new();
    for e in &cons.cons {
        let mut set = BTreeSet::new();
        cols(e, &mut all_child_nodes, &mut set);
    }
    let fp = format!(
        "block_tx24 canonical AIR (economics=true, depth=2, prep_w={prep_w}): constraints={} distinct_child_nodes={} content={}\n",
        cons.cons.len(),
        all_child_nodes.len(),
        content_digest(&cons.cons)
    );
    write_or_check(
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_full_fingerprint.txt"),
        &fp, "block_tx24 full-constraint fingerprint",
    );

    {
        let mut t = String::new();
        t.push_str("# COLUMN NUMBERS the Lean corpus names, from block_tx24's own constants — NOT hand-typed.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract extract_grouping_constraints\n");
        t.push_str("# Read by ci/lean/check_lean_consts.py, which requires an equal `abbrev NAME : Nat := V` in Lean.\n");
        for (name, v) in [
            ("FD_D", specie_prover::air::block_tx24::FD_D_COL),
            ("PI_FEE", specie_prover::air::block_tx24::PI_FEE),
            ("PI_MATURED", specie_prover::air::block_tx24::PI_MATURED),
            ("PI_HEIGHT", specie_prover::air::block_tx24::PI_HEIGHT),
            ("PI_BRIDGE_OP_DIGEST", specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST),
            ("PI_CCB1", specie_prover::air::block_tx24::PI_CCB1),
            ("PI_HAS2", specie_prover::air::block_tx24::PI_HAS2),
            ("PI_MCB1", specie_prover::air::block_tx24::PI_MCB1),
            ("PI_HAS2MAT", specie_prover::air::block_tx24::PI_HAS2MAT),
            ("PI_PAYLOAD_LEN", specie_prover::air::block_tx24::PI_PAYLOAD_LEN),
            ("PI_BLOCK_LOAD", specie_prover::air::block_tx24::PI_BLOCK_LOAD),
            ("PI_PARENT_BF", specie_prover::air::block_tx24::PI_PARENT_BF),
            ("PI_PARENT_PL", specie_prover::air::block_tx24::PI_PARENT_PL),
            ("PI_PARENT_LD", specie_prover::air::block_tx24::PI_PARENT_LD),
            ("PI_NETWORK", specie_prover::air::block_tx24::PI_NETWORK),
            ("BLOCK_NUM_PIS", specie_prover::air::block_tx24::NUM_PIS),
        ] {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_columns.txt"),
            &t, "block_tx24 column numbers the Lean corpus names",
        );
    }

    {
        use specie_prover::air::block_tx24::PI_FEE;
        let mut hits: BTreeMap<usize, usize> = BTreeMap::new();
        for e in &cons.cons {
            let mut seen: HashSet<*const SE<F>> = HashSet::new();
            let mut set = BTreeSet::new();
            pcols(e, &mut seen, &mut set);
            for s in set {
                *hits.entry(s).or_default() += 1;
            }
        }
        let unreferenced: Vec<usize> = (0..PI_FEE).filter(|s| !hits.contains_key(s)).collect();
        assert!(
            unreferenced.is_empty(),
            "FREE PUBLIC INPUT(S) in the prefix: {unreferenced:?}. No constraint mentions these slots, \
             so the prover chooses them -- the payloadRoot class. The Lean prefix layout treats every \
             slot as carrying a block-derived value; re-derive it before trusting Specie.Gen.PubOfBlock.lean."
        );
        let mut t = String::new();
        t.push_str("# PUBLIC-INPUT COVERAGE: how many of block_tx24's constraints reference each PI slot.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract extract_grouping_constraints\n");
        t.push_str("# Read by ci/lean/gen_pub_of_block.py, which requires every PREFIX slot to appear here.\n");
        t.push_str("# NECESSARY, NOT SUFFICIENT: a slot can be referenced and still be free under a\n");
        t.push_str("# zero selector. An ABSENT prefix slot is a finding; a present one is a candidate.\n");
        for (slot, n) in &hits {
            t.push_str(&format!("{slot}\t{n}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_pub_refs.txt"),
            &t, "block_tx24 public-input coverage",
        );
    }

    {
        use specie_prover::air::block_tx24::{COLUMNS, WIDTH};
        let mut sorted: Vec<(&str, usize)> = COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert!(sorted.len() >= 200,
            "the column table holds {} entries; block_tx24's chain has ~219 and a table this short means \
             the generator stopped following it", sorted.len());
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the column table does not start at column 0, so it is not a partition of the trace");
        assert_eq!(sorted.last().map(|e| e.1), Some(WIDTH),
            "the column table ends at {:?} rather than WIDTH = {WIDTH}: a block is missing from its tail",
            sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = COLUMNS.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of block_tx24's main trace, from the AIR's own constants — NOT hand-typed.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract extract_grouping_constraints\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK, so a column's symbol is its block's\n");
        t.push_str("# name at offset 0 and `<NAME>_<k>` inside it; the last entry is WIDTH and bounds nothing.\n");
        t.push_str("# Several names may share a column (a block head and an exported interior pointer).\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_column_table.txt"),
            &t, "block_tx24 column table (every named column of the main trace)",
        );
    }

    {
        use specie_prover::air::balance_weld24::{COLUMNS, WIDTH};
        let mut sorted: Vec<(&str, usize)> = COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert_eq!(sorted.len(), 7,
            "balance_weld24's column table holds {} entries, not the 7 of its chain \
             (OBIT, NBIT, MBIT, CARRY, CAPB, CAPC, WIDTH)", sorted.len());
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the balance_weld24 column table does not start at column 0, so it is not a partition");
        assert_eq!(sorted.last().map(|e| e.1), Some(WIDTH),
            "the balance_weld24 column table ends at {:?} rather than WIDTH = {WIDTH}",
            sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = COLUMNS.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the balance_weld24 column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of balance_weld24's main trace, from the AIR's own constants.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK, so a column's symbol is its\n");
        t.push_str("# block's name at offset 0 and `<NAME>_<k>` inside it; the last entry is WIDTH.\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/balance_weld24_column_table.txt"),
            &t, "balance_weld24 column table (every named column of the main trace)",
        );
    }

    {
        use specie_prover::air::mono_advance24::{COLUMNS, WIDTH};
        let mut sorted: Vec<(&str, usize)> = COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert_eq!(sorted.len(), 5,
            "mono_advance24's column table holds {} entries, not the 5 of its chain \
             (OBIT, NBIT, DBIT, CARRY, WIDTH)", sorted.len());
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the mono_advance24 column table does not start at column 0, so it is not a partition");
        assert_eq!(sorted.last().map(|e| e.1), Some(WIDTH),
            "the mono_advance24 column table ends at {:?} rather than WIDTH = {WIDTH}",
            sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = COLUMNS.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the mono_advance24 column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of mono_advance24's main trace, from the AIR's own constants.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK; the last entry is WIDTH.\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/mono_advance24_column_table.txt"),
            &t, "mono_advance24 column table (every named column of the main trace)",
        );
    }

    {
        use specie_prover::air::word_cmp24::{COLUMNS, WIDTH};
        let mut sorted: Vec<(&str, usize)> = COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert_eq!(sorted.len(), 6,
            "word_cmp24's column table holds {} entries, not the 6 of its chain \
             (ABIT, BBIT, DEC, LTR, CANON, WIDTH)", sorted.len());
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the word_cmp24 column table does not start at column 0, so it is not a partition");
        assert_eq!(sorted.last().map(|e| e.1), Some(WIDTH),
            "the word_cmp24 column table ends at {:?} rather than WIDTH = {WIDTH}",
            sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = COLUMNS.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the word_cmp24 column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of word_cmp24's main trace, from the AIR's own constants.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK; the last entry is WIDTH.\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/word_cmp24_column_table.txt"),
            &t, "word_cmp24 column table (every named column of the main trace)",
        );
    }

    {
        use specie_prover::air::nonmem_order24::{COLUMNS, WIDTH};
        let mut sorted: Vec<(&str, usize)> = COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert_eq!(sorted.len(), 8,
            "nonmem_order24's column table holds {} entries, not the 8 of its chain (C1, C2, IZ, INV, RP, PTRP, LEAFP, WIDTH)",
            sorted.len());
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the nonmem_order24 column table does not start at column 0, so it is not a partition");
        assert_eq!(sorted.last().map(|e| e.1), Some(WIDTH),
            "the nonmem_order24 column table ends at {:?} rather than WIDTH = {WIDTH}",
            sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = COLUMNS.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the nonmem_order24 column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of nonmem_order24's main trace, from the AIR's own constants.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK; the last entry is WIDTH.\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/nonmem_order24_column_table.txt"),
            &t, "nonmem_order24 column table (every named column of the main trace)",
        );
    }

    {
        use specie_prover::air::membership24::{COLUMNS, WIDTH};
        let mut sorted: Vec<(&str, usize)> = COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert_eq!(sorted.len(), 6,
            "membership24's column table holds {} entries, not the 6 of its chain (BIT, NODE, SIB, INPUT, PERM, WIDTH)",
            sorted.len());
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the membership24 column table does not start at column 0, so it is not a partition");
        assert_eq!(sorted.last().map(|e| e.1), Some(WIDTH),
            "the membership24 column table ends at {:?} rather than WIDTH = {WIDTH}",
            sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = COLUMNS.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the membership24 column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of membership24's main trace, from the AIR's own constants.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK; the last entry is WIDTH.\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/membership24_column_table.txt"),
            &t, "membership24 column table (every named column of the main trace)",
        );
    }

    {
        use specie_prover::air::mint_commitment24::{COLUMNS, WIDTH};
        let mut sorted: Vec<(&str, usize)> = COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert_eq!(sorted.len(), 8,
            "mint_commitment24's column table holds {} entries, not the 8 of its chain (CID, TID, DEST, NONCE, P0, P1, P2, WIDTH)",
            sorted.len());
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the mint_commitment24 column table does not start at column 0, so it is not a partition");
        assert_eq!(sorted.last().map(|e| e.1), Some(WIDTH),
            "the mint_commitment24 column table ends at {:?} rather than WIDTH = {WIDTH}",
            sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = COLUMNS.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the mint_commitment24 column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of mint_commitment24's main trace, from the AIR's own constants.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK; the last entry is WIDTH.\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/mint_commitment24_column_table.txt"),
            &t, "mint_commitment24 column table (every named column of the main trace)",
        );
    }

    {
        use specie_prover::air::chain_id_fold24::{COLUMNS, WIDTH};
        let mut sorted: Vec<(&str, usize)> = COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert_eq!(sorted.len(), 6,
            "chain_id_fold24's column table holds {} entries, not the 6 of its chain (FOLD0..FOLD4, WIDTH)",
            sorted.len());
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the chain_id_fold24 column table does not start at column 0, so it is not a partition");
        assert_eq!(sorted.last().map(|e| e.1), Some(WIDTH),
            "the chain_id_fold24 column table ends at {:?} rather than WIDTH = {WIDTH}",
            sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = COLUMNS.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the chain_id_fold24 column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of chain_id_fold24's main trace, from the AIR's own constants.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK; the last entry is WIDTH.\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/chain_id_fold24_column_table.txt"),
            &t, "chain_id_fold24 column table (every named column of the main trace)",
        );
    }

    {
        use specie_prover::air::multi_wots_batch24::{COLUMNS, WIDTH};
        let mut sorted: Vec<(&str, usize)> = COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert_eq!(sorted.len(), 22,
            "multi_wots_batch24's column table holds {} entries, not the 22 of its chain (MB_A0..MB_WIDTH)",
            sorted.len());
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the multi_wots_batch24 column table does not start at column 0, so it is not a partition");
        assert_eq!(sorted.last().map(|e| e.1), Some(WIDTH),
            "the multi_wots_batch24 column table ends at {:?} rather than WIDTH = {WIDTH}",
            sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = COLUMNS.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the multi_wots_batch24 column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of multi_wots_batch24's main trace, from the AIR's own constants.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK; the last entry is WIDTH.\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/multi_wots_batch24_column_table.txt"),
            &t, "multi_wots_batch24 column table (every named column of the main trace)",
        );
    }


    {
        use specie_prover::air::block_wots24::{XMSS_BASE, XMSS_COLUMNS, WOTS_WIDTH};
        use specie_prover::air::block_tx24::WIDTH as TX_WIDTH;
        use specie_prover::air::multi_wots_batch24::COLUMNS as MB_COLUMNS;

        let mut ext: Vec<(&str, usize)> = Vec::new();
        for &(n, v) in MB_COLUMNS {
            ext.push((n, TX_WIDTH + v));
        }
        for &(n, v) in XMSS_COLUMNS {
            ext.push((n, XMSS_BASE + v));
        }
        ext.sort_by_key(|&(n, v)| (v, n));

        assert_eq!(ext.first().map(|e| e.1), Some(TX_WIDTH),
            "the WOTS extension does not begin at block_tx24's WIDTH = {TX_WIDTH}, so it is not a \
             continuation of that trace");
        assert_eq!(ext.last().map(|e| e.1), Some(WOTS_WIDTH),
            "the WOTS extension ends at {:?} rather than WOTS_WIDTH = {WOTS_WIDTH}: a block is missing \
             from its tail", ext.last().map(|e| e.1));
        assert!(ext.iter().any(|&(_, v)| v == XMSS_BASE),
            "no entry sits at XMSS_BASE = {XMSS_BASE}; the two chains do not meet");
        assert!(ext.len() >= 30,
            "the WOTS extension table holds {} entries; the two chains have 22 and 12, and a table this \
             short means one of them stopped being followed", ext.len());
        let mut names: Vec<&str> = ext.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the WOTS extension table names a column twice");

        let mut t = String::new();
        t.push_str("# THE WOTS EXTENSION of block_tx24's trace, from the AIRs' own constants — NOT hand-typed.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract extract_grouping_constraints\n");
        t.push_str("# `BlockWotsAir { inner: BlockAir, .. }` appends multi_wots_batch24's columns at block_tx24's\n");
        t.push_str("# WIDTH and the inline XMSS region at XMSS_BASE, so the first 6053 columns ARE block_tx24's\n");
        t.push_str("# and these continue the SAME space. Values are ABSOLUTE. Read together with\n");
        t.push_str("# block_tx24_column_table.txt, the two chains partition 0..WOTS_WIDTH.\n");
        t.push_str("# Names carry MB_ / XM_ tags: a column symbol is a global token.\n");
        for (name, v) in &ext {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_wots24_column_table.txt"),
            &t, "block_wots24 column table (the WOTS extension of the main trace)",
        );
    }

    {
        use specie_prover::air::work24::{COLUMNS as W_COLUMNS, WIDTH as W_WIDTH};

        let mut sorted: Vec<(&str, usize)> = W_COLUMNS.to_vec();
        sorted.sort_by_key(|&(n, v)| (v, n));
        assert_eq!(sorted.first().map(|e| e.1), Some(0),
            "the work24 column table does not begin at column 0");
        assert_eq!(sorted.last().map(|e| e.1), Some(W_WIDTH),
            "the work24 column table ends at {:?} rather than WIDTH = {W_WIDTH}: a block is missing \
             from its tail", sorted.last().map(|e| e.1));
        let mut names: Vec<&str> = sorted.iter().map(|&(n, _)| n).collect();
        names.sort_unstable();
        let before = names.len();
        names.dedup();
        assert_eq!(before, names.len(), "the work24 column table names a column twice");

        let mut t = String::new();
        t.push_str("# EVERY NAMED COLUMN of work24's main trace, from the AIR's own constants — NOT hand-typed.\n");
        t.push_str("# Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract extract_grouping_constraints\n");
        t.push_str("# A DIFFERENT TRACE from block_tx24, numbered from 0 like it: a column number here means\n");
        t.push_str("# nothing without the space, and 319 of these numbers are also block_tx24 columns. Symbols\n");
        t.push_str("# generated from this table carry a `w_` prefix for that reason — a column symbol is a\n");
        t.push_str("# global token, and `c_WBIT` would collide with the block trace's namespace.\n");
        t.push_str("# Sorted by column. Consecutive entries bound a BLOCK; the last entry is WIDTH.\n");
        for (name, v) in &sorted {
            t.push_str(&format!("{name}\t{v}\n"));
        }
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/work24_column_table.txt"),
            &t, "work24 column table (every named column of the Work trace)",
        );
    }

    emit_region(&cons, &Region {
        name: "grouping",
        namespace: "Specie.Extracted.Grouping",
        anchors: vec![STXSW_COL, TXIDX_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_grouping_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedGrouping.lean"),
        aliases: vec![(
            "stxswDerivation".into(),
            format!("(l[{}] - (l[{}] * (1 - l[{}])))", STXSW_COL, DEL_COL, PREVDEL_COL),
            format!("The STXSW derivation gate `STXSW − sdel·(1−prevdel)` (cols {STXSW_COL}/{DEL_COL}/{PREVDEL_COL}), extracted from eval."),
        )],
        identities: Some("formal/extracted/block_tx24_grouping_gate_identities.tsv"),
    });

    emit_region(&cons, &Region {
        name: "conservation",
        namespace: "Specie.Extracted.Cons",
        anchors: vec![FEE_LO_COL, FEE_HI_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_conservation_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedConservation.lean"),
        aliases: vec![
            (
                "consBorrowLo".into(),
                format!("l[{}] - l[{}]", IAMT_COL, OSUM_COL),
                format!("The lo-limb conservation borrow gate `STXEW·(IAMT_lo − OSUM_lo − a_lock_lo − reg_lo·SRGTX − FEE_LO − q·2^16)` (cols IAMT={IAMT_COL} OSUM={OSUM_COL} FEE_LO={FEE_LO_COL}; reg_lo = REGISTRATION_FEE lo, registration-fee weld), extracted from eval."),
            ),
            (
                "consBorrowHi".into(),
                format!("l[{}] - l[{}]", IAMT_COL + 1, OSUM_COL + 1),
                format!("The hi-limb conservation borrow gate `STXEW·(IAMT_hi − OSUM_hi − a_lock_hi − reg_hi·SRGTX − FEE_HI + q)` (cols IAMT_hi={} OSUM_hi={} FEE_HI={FEE_HI_COL}; reg_hi = REGISTRATION_FEE hi, registration-fee weld), extracted from eval.", IAMT_COL + 1, OSUM_COL + 1),
            ),
        ],
        identities: Some("formal/extracted/block_tx24_conservation_gate_identities.tsv"),
    });

    emit_region_n(&cons, &Region {
        name: "emission",
        namespace: "Specie.Extracted.Emission",
        anchors: (ERA2_COL..ERA2_BLOCK_END_COL).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_emission_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedEmission.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_emission_gate_identities.tsv"),
    }, 400);

    {
        use specie_prover::air::block_tx24::ISACT_COL;
        emit_region_n(&cons, &Region {
            name: "padding_tail",
            namespace: "Specie.Extracted.PaddingTail",
            anchors: vec![ISACT_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_padding_tail_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedPaddingTail.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_padding_tail_gate_identities.tsv"),
        }, 12);
    }
    {
        use specie_prover::air::block_tx24::{OWD_COL, MSGD_COL, MSG_COL, TXMSG_COL};
        emit_region_n(&cons, &Region {
            name: "auth_seam",
            namespace: "Specie.Extracted.AuthSeam",
            anchors: [OWD_COL, MSGD_COL, MSG_COL, TXMSG_COL].iter().flat_map(|&b| b..b + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_auth_seam_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedAuthSeam.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_auth_seam_gate_identities.tsv"),
        }, 12);
    }
    {
        use specie_prover::air::block_tx24::{SLKTX_COL, SRGTX_COL, STXLOCKW_COL, STXSW_COL, STXEW_COL};
        emit_region_n(&cons, &Region {
            name: "tx_version",
            namespace: "Specie.Extracted.TxVersion",
            anchors: vec![SLKTX_COL, SRGTX_COL, STXLOCKW_COL, STXSW_COL, STXEW_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_tx_version_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedTxVersion.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_tx_version_gate_identities.tsv"),
        }, 22);
    }
    {
        use specie_prover::air::block_tx24::DIGIN_COL;
        emit_region_n(&cons, &Region {
            name: "w0_mux",
            namespace: "Specie.Extracted.W0Mux",
            anchors: (DIGIN_COL..DIGIN_COL + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_w0_mux_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedW0Mux.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_w0_mux_gate_identities.tsv"),
        }, 80);
    }
    {
        use specie_prover::air::block_tx24::{FD_COL_HI, FD_COL_LO};
        emit_region_n(&cons, &Region {
            name: "fork_domain",
            namespace: "Specie.Extracted.ForkDomain",
            anchors: (FD_COL_LO..FD_COL_HI).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_fork_domain_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedForkDomain.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_fork_domain_gate_identities.tsv"),
        }, 200);
    }
    {
        use specie_prover::air::block_tx24::{LWIN_COL, LWORD_COL, LKA_COL};
        emit_region_n(&cons, &Region {
            name: "lock_content",
            namespace: "Specie.Extracted.LockContent",
            anchors: (LWIN_COL..LWIN_COL + 12).chain(LWORD_COL..LWORD_COL + 12).chain(LKA_COL..LKA_COL + 2).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_lock_content_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedLockContent.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_lock_content_gate_identities.tsv"),
        }, 40);
    }
    {
        use specie_prover::air::block_tx24::DIGACC_COL;
        emit_region_n(&cons, &Region {
            name: "dig_fold",
            namespace: "Specie.Extracted.DigFold",
            anchors: (DIGACC_COL..DIGACC_COL + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_dig_fold_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedDigFold.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_dig_fold_gate_identities.tsv"),
        }, 40);
    }
    {
        let mut small: Vec<String> = Vec::new();
        let mut consumers = 0usize;
        for e in &cons.cons {
            let mut seen: HashSet<*const SE<F>> = HashSet::new();
            let mut set = BTreeSet::new();
            cols(e, &mut seen, &mut set);
            if seen.len() < 400 {
                let s = fmt(e);
                if s.len() > 2000 { small.push(format!("#LARGE len={} blake3={}", s.len(), blake3::hash(s.as_bytes()).to_hex())); } else { small.push(s); }
            } else { consumers += 1; }
        }
        small.sort(); small.dedup();
        let txt = format!("# ALL small gates of block_tx24 (node cap 400; {} Poseidon2 consumers not expanded; gates printing over 2000 chars recorded as #LARGE len+blake3). Text only.\n{}\n", consumers, small.join("\n"));
        write_or_check(concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_all_small_gates.txt"), &txt, "all-small-gates string golden");
    }
    {
        use specie_prover::air::block_tx24::HOSTW_COL;
        emit_region_n(&cons, &Region {
            name: "slf_host",
            namespace: "Specie.Extracted.SlfHost",
            anchors: vec![HOSTW_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_slf_host_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedSlfHost.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_slf_host_gate_identities.tsv"),
        }, 40);
    }
    {
        use specie_prover::air::block_tx24::CWOWN_COL;
        emit_region_n(&cons, &Region {
            name: "change_word",
            namespace: "Specie.Extracted.ChangeWord",
            anchors: (CWOWN_COL..CWOWN_COL + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_change_word_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedChangeWord.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_change_word_gate_identities.tsv"),
        }, 30);
    }
    {
        use specie_prover::air::block_tx24::HCNT_COL;
        emit_region_n(&cons, &Region {
            name: "head_counts",
            namespace: "Specie.Extracted.HeadCounts",
            anchors: vec![HCNT_COL, HCNT_COL + 1],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_head_counts_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedHeadCounts.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_head_counts_gate_identities.tsv"),
        }, 30);
    }
    {
        use specie_prover::air::block_tx24::{FMAXB_COL, FEEB_COL, FEE_HI_COL};
        emit_region_n(&cons, &Region {
            name: "fee_ceiling_full",
            namespace: "Specie.Extracted.FeeCeilFull",
            anchors: [FMAX_COL, FMAX_COL + 1, FCB1_COL, FCB2_COL, FEE_LO_COL, FEE_HI_COL].into_iter()
                .chain(FMAXB_COL..FMAXB_COL + 32).chain(FEEB_COL..FEEB_COL + 32).chain(FDB_COL..FDB_COL + 32).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_fee_ceiling_full_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedFeeCeilFull.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_fee_ceiling_full_gate_identities.tsv"),
        }, 400);
    }
    {
        use specie_prover::air::block_tx24::{EXPB_COL, HB_COL, EDB_COL};
        emit_region_n(&cons, &Region {
            name: "expiry_full",
            namespace: "Specie.Extracted.ExpiryFull",
            anchors: [ECB1_COL, ECB2_COL].into_iter()
                .chain(EXPB_COL..EXPB_COL + 32).chain(HB_COL..HB_COL + 32).chain(EDB_COL..EDB_COL + 32).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_expiry_full_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedExpiryFull.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_expiry_full_gate_identities.tsv"),
        }, 400);
    }
    {
        use specie_prover::air::block_tx24::{MACC_COL, MLANES_COL, TXMSG_COL, MWLO_COL, MWHI_COL, MWZ_COL, MWINV_COL};
        emit_region_n(&cons, &Region {
            name: "msg_lane",
            namespace: "Specie.Extracted.MsgLane",
            anchors: (MACC_COL..MACC_COL + 12).chain(MLANES_COL..MLANES_COL + 16).chain(TXMSG_COL..TXMSG_COL + 12)
                .chain(MWLO_COL..MWLO_COL + 16).chain(MWHI_COL..MWHI_COL + 15).chain([MWZ_COL, MWINV_COL]).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_msg_lane_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedMsgLane.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_msg_lane_gate_identities.tsv"),
        }, 200);
    }
    {
        use specie_prover::air::block_tx24::{SLASTOUT_COL, OUT_COL, INS_COL, HASNEXT_COL};
        emit_region_n(&cons, &Region {
            name: "slastout",
            namespace: "Specie.Extracted.SlastOut",
            anchors: vec![SLASTOUT_COL, OUT_COL, INS_COL, HASNEXT_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_slastout_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedSlastOut.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_slastout_gate_identities.tsv"),
        }, 14);
    }
    {
        use specie_prover::air::block_tx24::{DEL_COL, INS_COL, MAT_COL, SLOCKW_COL, SREGW_COL, SRELW_COL, ISACT_COL, OUT_COL, STXSW_COL, STXEW_COL, PREVDEL_COL, PREVOUT_COL, ANYDEL_COL, SCB2_COL};
        emit_region_n(&cons, &Region {
            name: "op_structure",
            namespace: "Specie.Extracted.OpStructure",
            anchors: vec![DEL_COL, INS_COL, MAT_COL, SLOCKW_COL, SREGW_COL, SRELW_COL, ISACT_COL, OUT_COL, STXSW_COL, STXEW_COL, PREVDEL_COL, PREVOUT_COL, ANYDEL_COL, SCB2_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_op_structure_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedOpStructure.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_op_structure_gate_identities.tsv"),
        }, 22);
    }
    {
        use specie_prover::air::block_tx24::{IAMT_COL, OSUM_COL, NIN_COL, NOUT_COL, AIN_COL, AOUT_COL};
        emit_region_n(&cons, &Region {
            name: "tx_sums",
            namespace: "Specie.Extracted.TxSums",
            anchors: vec![IAMT_COL, IAMT_COL + 1, OSUM_COL, OSUM_COL + 1, NIN_COL, NOUT_COL, AIN_COL, AIN_COL + 1, AOUT_COL, AOUT_COL + 1],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_tx_sums_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedTxSums.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_tx_sums_gate_identities.tsv"),
        }, 26);
    }
    {
        use specie_prover::air::block_tx24::{ONODE_COL, NNODE_COL, CR_COL, PO_OUT_COL, PN_OUT_COL};
        emit_region_n(&cons, &Region {
            name: "state_rail",
            namespace: "Specie.Extracted.StateRail",
            anchors: (ONODE_COL..ONODE_COL + 12).chain(NNODE_COL..NNODE_COL + 12).chain(CR_COL..CR_COL + 12)
                .chain(PO_OUT_COL..PO_OUT_COL + 12).chain(PN_OUT_COL..PN_OUT_COL + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_state_rail_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedStateRail.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_state_rail_gate_identities.tsv"),
        }, 40);
    }
    {
        use specie_prover::air::block_tx24::{IDXLO_COL, IDXHI_COL, IDXFLO_COL, IDXFHI_COL, IDXLO_W_COL, IDXHI_W_COL, SOPW_COL};
        emit_region_n(&cons, &Region {
            name: "placement",
            namespace: "Specie.Extracted.Placement",
            anchors: vec![IDXLO_COL, IDXHI_COL, IDXFLO_COL, IDXFHI_COL, IDXLO_W_COL, IDXHI_W_COL, SOPW_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_placement_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedPlacement.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_placement_gate_identities.tsv"),
        }, 14);
    }
    {
        use specie_prover::air::block_tx24::{DACC_COL, RIGHTB_COL};
        emit_region_n(&cons, &Region {
            name: "op_digest",
            namespace: "Specie.Extracted.OpDigest",
            anchors: (DACC_COL..DACC_COL + 12).chain(RIGHTB_COL..RIGHTB_COL + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_op_digest_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedOpDigest.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_op_digest_gate_identities.tsv"),
        }, 30);
    }
    {
        use specie_prover::air::block_tx24::{INS_COL, MAT_COL, HOSTW_COL};
        emit_region_n(&cons, &Region {
            name: "op_selectors",
            namespace: "Specie.Extracted.OpSelectors",
            anchors: vec![INS_COL, DEL_COL, MAT_COL, SLOCKW_COL, SREGW_COL, SRELW_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_op_selectors_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedOpSelectors.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_op_selectors_gate_identities.tsv"),
        }, 5);
    }
    {
        use specie_prover::air::block_tx24::STXEW_COL;
        emit_region_n(&cons, &Region {
            name: "last_row_stxe",
            namespace: "Specie.Extracted.LastRowStxe",
            anchors: vec![STXEW_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_last_row_stxe_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedLastRowStxe.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_last_row_stxe_gate_identities.tsv"),
        }, 24);
    }
    {
        use specie_prover::air::block_tx24::TXEND_COL;
        emit_region_n(&cons, &Region {
            name: "tx_end_count",
            namespace: "Specie.Extracted.TxEndCount",
            anchors: vec![TXEND_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_tx_end_count_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedTxEndCount.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_tx_end_count_gate_identities.tsv"),
        }, 24);
    }
    emit_region_n(&cons, &Region {
        name: "acb_bind",
        namespace: "Specie.Extracted.AcbBind",
        anchors: (ACB_COL..ACB_COL + 2).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_acb_bind_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedAcbBind.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_acb_bind_gate_identities.tsv"),
    }, 200);

    {
        use specie_prover::air::block_tx24::CBK2_COL;
        emit_region_n(&cons, &Region {
            name: "coinbase_carry",
            namespace: "Specie.Extracted.CoinbaseCarry",
            anchors: (CBK2_COL..CBK2_COL + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_coinbase_carry_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedCoinbaseCarry.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_coinbase_carry_gate_identities.tsv"),
        }, 200);
    }

    emit_region_n(&cons, &Region {
        name: "sec_accum",
        namespace: "Specie.Extracted.SecAccum",
        anchors: (ASEC_COL..ASEC_COL + 2).chain([SEC_LO_COL, SEC_HI_COL])
            .chain(SECBITS_COL..SECBITS_COL + 32).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_sec_accum_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedSecAccum.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_sec_accum_gate_identities.tsv"),
    }, 300);

    emit_region_n(&cons, &Region {
        name: "release_fee_accum",
        namespace: "Specie.Extracted.ReleaseFeeAccum",
        anchors: (AREL_COL..AREL_COL + 2)
            .chain([RELF_LO_COL, RELF_HI_COL, RELG_LO_COL, RELG_HI_COL]).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_release_fee_accum_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedReleaseFeeAccum.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_release_fee_accum_gate_identities.tsv"),
    }, 300);

    emit_region_n(&cons, &Region {
        name: "release_fee_remainder",
        namespace: "Specie.Extracted.ReleaseFeeRemainder",
        anchors: specie_prover::air::block_tx24::RELEASE_REMAINDER_BITS.collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_release_fee_remainder_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedReleaseFeeRemainder.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_release_fee_remainder_gate_identities.tsv"),
    }, 300);

    use specie_prover::air::block_tx24::{ANYBRG_COL, ANYREL_COL, PREVBRG_COL};
    emit_region_n(&cons, &Region {
        name: "bridge_suffix",
        namespace: "Specie.Extracted.BridgeSuffix",
        anchors: [ANYBRG_COL, ANYREL_COL, PREVBRG_COL].into_iter().collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_bridge_suffix_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedBridgeSuffix.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_bridge_suffix_gate_identities.tsv"),
    }, 300);

    emit_region_n(&cons, &Region {
        name: "sec_div",
        namespace: "Specie.Extracted.SecDiv",
        anchors: (SEC_DIV_COL..SEC_DIV_END_COL).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_sec_div_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedSecDiv.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_sec_div_gate_identities.tsv"),
    }, 400);

    emit_region_n(&cons, &Region {
        name: "occupancy",
        namespace: "Specie.Extracted.Occupancy",
        anchors: vec![VSACC_COL, RELACC_COL, SEGACC_COL, NINACC_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_occupancy_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedOccupancy.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_occupancy_gate_identities.tsv"),
    }, 300);
    emit_region_pi(&cons, &Region {
        name: "maturation_accum",
        namespace: "Specie.Extracted.MaturationAccum",
        anchors: vec![PREVMAT_COL, MAT2ACC_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_maturation_accum_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedMaturationAccum.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_maturation_accum_gate_identities.tsv"),
    }, &[PI_HAS2MAT]);

    emit_region_n(&cons, &Region {
        name: "path_bit",
        namespace: "Specie.Extracted.PathBit",
        anchors: vec![BIT_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_path_bit_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedPathBit.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_path_bit_gate_identities.tsv"),
    }, 100);


    emit_region_n(&cons, &Region {
        name: "block_load",
        namespace: "Specie.Extracted.BlockLoad",
        anchors: vec![BLOAD_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_block_load_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedBlockLoad.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_block_load_gate_identities.tsv"),
    }, 100);

    emit_region_n(&cons, &Region {
        name: "tx_cap",
        namespace: "Specie.Extracted.Cap",
        anchors: (NINCAP_COL..NINCAP_COL + 6).chain(NOUTCAP_COL..NOUTCAP_COL + 6).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_tx_cap_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedCap.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_tx_cap_gate_identities.tsv"),
    }, 100);

    emit_region_n(&cons, &Region {
        name: "fee_deriv",
        namespace: "Specie.Extracted.FeeDeriv",
        anchors: (FEE_DERIV_COL_LO..FEE_DERIV_COL_HI).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_fee_deriv_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedFeeDeriv.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_fee_deriv_gate_identities.tsv"),
    }, 400);

    emit_region_n(&cons, &Region {
        name: "base_fee_next",
        namespace: "Specie.Extracted.BaseFeeNext",
        anchors: (BFN_COL_LO..BFN_COL_HI).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_base_fee_next_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedBaseFeeNext.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_base_fee_next_gate_identities.tsv"),
    }, 4000);

    emit_region_n(&cons, &Region {
        name: "coinbase_salt",
        namespace: "Specie.Extracted.Salt",
        anchors: (SALTPERM_COL..SALTPERM_COL + 215).chain(std::iter::once(SCB2C1_COL)).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_coinbase_salt_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedSalt.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_coinbase_salt_gate_identities.tsv"),
    }, 30);

    emit_region_n(&cons, &Region {
        name: "chained_spend",
        namespace: "Specie.Extracted.Chained",
        anchors: (RPPERM_COL..RPPERM_COL + 215).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_chained_spend_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedChained.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_chained_spend_gate_identities.tsv"),
    }, 30);

    emit_region_n(&cons, &Region {
        name: "ramp",
        namespace: "Specie.Extracted.Ramp",
        anchors: (RL_COL_LO..RL_COL_HI).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_ramp_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedRamp.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_ramp_gate_identities.tsv"),
    }, 300);

    emit_region_n(&cons, &Region {
        name: "amount",
        namespace: "Specie.Extracted.Amount",
        anchors: (ARLO_COL..ARLO_COL + 16).chain(ARHI_COL..ARHI_COL + 16).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_amount_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedAmount.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_amount_gate_identities.tsv"),
    }, 200);

    emit_region(&cons, &Region {
        name: "expiry",
        namespace: "Specie.Extracted.Expiry",
        anchors: vec![ECB1_COL, ECB2_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_expiry_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedExpiry.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_tx24_expiry_gate_identities.tsv"),
    });

    emit_region(&cons, &Region {
        name: "fee_ceiling",
        namespace: "Specie.Extracted.FeeCeil",
        anchors: vec![FCB2_COL, FMAX_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_fee_ceiling_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedFeeCeiling.lean"),
        aliases: vec![
            (
                "feeCeilCompareLo".into(),
                format!("l[{}] - l[{}]", FMAX_COL, FSUM_LO_COL),
                format!("The lo-limb fee-ceiling compare `gstxe·(FMAX_lo − FSUM_lo − d_lo + FCB1·2^16)` (FMAX={FMAX_COL}, FSUM_LO={FSUM_LO_COL}, FDB={FDB_COL}, FCB1={FCB1_COL}), extracted from eval. The subtrahend is the canonical FEE + SEC sum: the ceiling bounds BOTH fee components."),
            ),
            (
                "feeCeilCb2Pin".into(),
                format!("* l[{}])", FCB2_COL),
                format!("The fee-ceiling pin `gstxe·FCB2` (FCB2={FCB2_COL}); FCB2==0 ⇔ realized ≤ fee_max, extracted from eval."),
            ),
        ],
        identities: Some("formal/extracted/block_tx24_fee_ceiling_gate_identities.tsv"),
    });

    emit_region(&cons, &Region {
        name: "bridge_welds",
        namespace: "Specie.Extracted.Bridge",
        anchors: (LKD_COL..LKD_COL + 12).chain(LK2D_COL..LK2D_COL + 12).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_bridge_welds_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedBridge.lean"),
        aliases: vec![(
            "bridgeLockWeld".into(),
            format!("l[{}] - l[{}]", LKD_COL, LK2D_COL),
            format!("The lock weld `LAST·(LKD[0] − LK2D[0])` (LKD={LKD_COL} tx-side, LK2D={LK2D_COL} lock-side a_lock digest): on the block's last row the tx-side lock digest equals the lock-segment digest, extracted from eval."),
        )],
        identities: Some("formal/extracted/block_tx24_bridge_welds_gate_identities.tsv"),
    });

    emit_region(&cons, &Region {
        name: "bridge_opdigest",
        namespace: "Specie.Extracted.BridgeOpDigest",
        anchors: (BDACC_COL..BDACC_COL + 12).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_bridge_opdigest_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedBridgeOpDigest.lean"),
        aliases: vec![
            (
                "bdaccPiWeld".into(),
                format!("l[{}] - pub[{}]", BDACC_COL, PI_BRIDGE_OP_DIGEST),
                format!("The bridge-op-digest weld `LAST·(BDACC[0] − PI_BRIDGE_OP_DIGEST[0])` (BDACC={BDACC_COL} accumulator, PI={PI_BRIDGE_OP_DIGEST}): on the block's last row the internal MD-fold accumulator equals the exposed public input the fold's bridge aggregate is welded to, extracted from eval."),
            ),
            (
                "bdaccBase".into(),
                format!("(FIRST * l[{}])", BDACC_COL),
                format!("The bridge-op-digest base gate `FIRST·BDACC[0]` (BDACC={BDACC_COL}): the accumulator is seeded ZERO12 on the first row, extracted from eval."),
            ),
        ],
        identities: Some("formal/extracted/block_tx24_bridge_opdigest_gate_identities.tsv"),
    });

    emit_region(&cons, &Region {
        name: "bridge_release",
        namespace: "Specie.Extracted.BridgeRelease",
        anchors: vec![NF_COL, RCFOLD_COL, RELPAIR_COL, RIGHTB_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_bridge_release_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedBridgeRelease.lean"),
        aliases: vec![(
            "releaseRightIsPair".into(),
            format!("l[{}] - ", RIGHTB_COL),
            format!("The op-4 leaf right-input mux `RIGHTB = SRELW·pair + (SLOCKW+SREGW)·ONODE + (1−SRELW−SLOCKW−SREGW)·oo` (RIGHTB={RIGHTB_COL}): on a release row the folded op-leaf's right-input is the RELPAIR pair `h2(RC, nf)` (RC = the domain-separated released coin), not the plain commitment, extracted from eval."),
        )],
        identities: Some("formal/extracted/block_tx24_bridge_release_gate_identities.tsv"),
    });

    emit_region(&cons, &Region {
        name: "anydel_recurrence",
        namespace: "Specie.Extracted.AnyDel",
        anchors: vec![ANYDEL_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_anydel_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedAnyDel.lean"),
        identities: Some("formal/extracted/block_tx24_anydel_gate_identities.tsv"),
        aliases: vec![
            (
                "anydelOr".into(),
                format!("n[{}] - ", ANYDEL_COL),
                format!("The ANYDEL seg-end recurrence `TRANS·smlast·(next.ANYDEL − OR(ANYDEL, SDEL))` (ANYDEL={ANYDEL_COL}): on a segment boundary the carry advances to ANYDEL OR SDEL, extracted from eval."),
            ),
        ],
    });

    emit_region(&cons, &Region {
        name: "slo_seg_pin",
        namespace: "Specie.Extracted.SloSeg",
        anchors: vec![SLKTX_COL, SLO_SEG_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_slo_seg_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedSloSeg.lean"),
        aliases: vec![
            (
                "slktxLockPin".into(),
                format!("l[{}]) * (1 - n[{}])", SLKTX_COL, SLOCKW_COL),
                format!("The SLKTX structural pin `TRANS·STXEW·SLKTX·(1−next.SLOCKW)` (SLKTX={SLKTX_COL}, SLOCKW={SLOCKW_COL}): a tx-end carrying SLKTX=1 (which decouples the v1 message-lane weld) MUST be immediately followed by a BridgeLock seg — closing the free-selector fee/expiry bypass, extracted from eval."),
            ),
            (
                "sloSegDef".into(),
                format!("l[{}] - (l[", SLO_SEG_COL),
                format!("The SLO_SEG definition `SLO_SEG = SLASTOUT·(1−SLKTX) + SLOCKW` (SLO_SEG={SLO_SEG_COL}): where the MACC==TXMSG weld runs, extracted from eval."),
            ),
        ],
        identities: Some("formal/extracted/block_tx24_slo_seg_gate_identities.tsv"),
    });

    emit_region(&cons, &Region {
        name: "merkle_rails",
        namespace: "Specie.Extracted.Rails",
        anchors: (CR_COL..CR_COL + 12).chain(RPNODE_COL..RPNODE_COL + 12).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_merkle_rails_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedMerkleRails.lean"),
        aliases: vec![
            (
                "crSeedRprev".into(),
                format!("l[{}] - pub[0]", CR_COL),
                format!("The CR-seed weld `sc_first·(CR[0] − R[0])` (CR={CR_COL}, R = public input 0): the carried root is anchored to the header's entering-root PI, extracted from eval."),
            ),
            (
                "crHeld".into(),
                format!("n[{}] - l[{}]", CR_COL, CR_COL),
                format!("The CR-hold weld `TRANS·(1−smlast)·(next.CR[0] − CR[0])` (CR={CR_COL}): the carried root is threaded unchanged between fold updates, extracted from eval."),
            ),
        ],
        identities: Some("formal/extracted/block_tx24_merkle_rails_gate_identities.tsv"),
    });

    emit_region(&cons, &Region {
        name: "floor",
        namespace: "Specie.Extracted.Floor",
        anchors: vec![CDLO_COL, CDHI_COL, CB1_COL, CB2_COL],
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_floor_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedFloor.lean"),
        aliases: vec![
            (
                "floorCompareLo".into(),
                "l[0] - 21000".into(),
                "The lo-limb FLOOR compare `g_floor·(amount_lo − FLOOR − d_lo + CB1·2^16)` (INO_lo=0, FLOOR=21000, CDLO=2919.., CB1=2951), extracted from eval.".into(),
            ),
            (
                "floorCb2Pin".into(),
                format!("* l[{}])", CB2_COL),
                format!("The FLOOR final-borrow pin `g_floor·CB2` (CB2={CB2_COL}); CB2==0 ⇔ amount ≥ FLOOR, extracted from eval."),
            ),
        ],
        identities: Some("formal/extracted/block_tx24_floor_gate_identities.tsv"),
    });

    {
        use specie_prover::air::block_tx24::{LK_COL_HI, LK_COL_LO};
        emit_region(&cons, &Region {
            name: "lock_floor",
            namespace: "Specie.Extracted.LockFloor",
            anchors: (LK_COL_LO..LK_COL_HI).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_tx24_lock_floor_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedLockFloor.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_lock_floor_gate_identities.tsv"),
        });
    }

    assert_identities_resolved();
}

#[test]
fn extract_ring24_constraints() {
    let air = Ring24Air::new(Consts24::frozen());
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
    let cons = extract_of(&air, prep_w, 64);

    emit_region(&cons, &Region {
        name: "ring_maturity",
        namespace: "Specie.Extracted.Ring",
        anchors: (ONODE_COL..ONODE_COL + 12).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/ring24_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedRing.lean"),
        aliases: vec![(
            "ringSeedsLeafOld".into(),
            format!("l[{}] - pub[0]", ONODE_COL),
            format!("The ring fold-seed weld `FIRST·(ONODE[0] − leaf_old[0])` (ONODE={ONODE_COL}, leaf_old = public input 0): the old-fold running node starts at the matured-coinbase leaf, extracted from eval."),
        )],
        identities: None,
    });
}

fn refs_of(canon: &str) -> (BTreeSet<usize>, BTreeSet<usize>) {
    let mut cols = BTreeSet::new();
    let mut pis = BTreeSet::new();
    let bytes = canon.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let (is_pi, skip) = if canon[i..].starts_with("pub[") {
            (true, 4)
        } else if canon[i..].starts_with("l[") {
            (false, 2)
        } else {
            i += 1;
            continue;
        };
        let mut j = i + skip;
        let mut n = 0usize;
        let mut any = false;
        while j < bytes.len() && bytes[j].is_ascii_digit() {
            n = n * 10 + (bytes[j] - b'0') as usize;
            j += 1;
            any = true;
        }
        if any {
            if is_pi { pis.insert(n); } else { cols.insert(n); }
        }
        i = j;
    }
    (cols, pis)
}

fn pick1(strings: &[String], family: &str, index: usize, pred: impl Fn(&str, &BTreeSet<usize>, &BTreeSet<usize>) -> bool) -> usize {
    let mut hits: Vec<usize> = Vec::new();
    for (p, t) in strings.iter().enumerate() {
        let (cols, pis) = refs_of(t);
        if pred(t, &cols, &pis) {
            hits.push(p);
        }
    }
    match hits.len() {
        1 => hits[0],
        0 => panic!("work24 family `{family}` index {index}: NO extracted gate matches — the AIR changed shape, or the matcher is wrong. Reconcile before regenerating."),
        n => panic!("work24 family `{family}` index {index}: {n} extracted gates match (positions {hits:?}) — the match is AMBIGUOUS and an accessor cannot be built from it."),
    }
}

fn emit_work24_families(strings: &[String], order_label: &str, write: bool) -> String {
    use specie_prover::air::work24::{CARB as C, RBIT as R, WBIT as W, WIDTH as WD, WSC_DEC as SD, WSC_LTR as SL};
    const CB: usize = 14;
    const NP: usize = 63;
    let carb_end = SD;

    let mut bool_pos: Vec<usize> = Vec::with_capacity(1892);
    for c in 0..1892usize {
        bool_pos.push(pick1(strings, "boolCol", c, |t, cols, pis| {
            pis.is_empty() && cols.len() == 1 && cols.contains(&c) && t.contains(&format!("l[{c}] - 1"))
        }));
    }

    let mut tbit_pos: Vec<usize> = Vec::with_capacity(256);
    for st in 0..256usize {
        tbit_pos.push(pick1(strings, "targetBit", st, |t, cols, pis| {
            cols.is_empty() && pis.len() == 1 && pis.contains(&st) && t.contains(&format!("pub[{st}] - 1"))
        }));
    }

    let mut piw_pos: Vec<usize> = Vec::with_capacity(16);
    for g in 0..16usize {
        let want: BTreeSet<usize> = (0..16).map(|j| W + 16 * g + j).collect();
        piw_pos.push(pick1(strings, "workPiBind", g, |_, cols, pis| {
            pis.len() == 1 && pis.contains(&(256 + g)) && *cols == want
        }));
    }

    let blocks = |cols: &BTreeSet<usize>| -> BTreeSet<usize> {
        cols.iter().filter(|&&c| c >= C && c < carb_end).map(|&c| (c - C) / CB).collect()
    };
    let mut prod_pos: Vec<usize> = Vec::with_capacity(NP);
    for k in 0..NP {
        let want: BTreeSet<usize> = if k == 0 {
            [0usize].into_iter().collect()
        } else if k == NP - 1 {
            [NP - 2].into_iter().collect()
        } else {
            [k - 1, k].into_iter().collect()
        };
        prod_pos.push(pick1(strings, "prodColumn", k, |_, cols, pis| {
            let w_refs = cols.iter().filter(|&&c| c < R).count();
            blocks(cols) == want && w_refs >= 2 && pis.iter().any(|&q| q < 256)
        }));
    }

    let mut dec_pos: Vec<usize> = Vec::with_capacity(256);
    let mut ltr_pos: Vec<usize> = Vec::with_capacity(256);
    for st in 0..256usize {
        dec_pos.push(pick1(strings, "scanDec", st, |_, cols, pis| {
            cols.contains(&(SD + st)) && !cols.iter().any(|&c| c >= SL) && pis.len() == 1 && pis.contains(&st)
                && cols.iter().any(|&c| c >= R && c < C)
        }));
        ltr_pos.push(pick1(strings, "scanLtr", st, |_, cols, pis| {
            cols.contains(&(SL + st)) && pis.len() == 1 && pis.contains(&st)
                && cols.iter().any(|&c| c >= R && c < C)
        }));
    }
    let boundary_pos = pick1(strings, "scanBoundary", 0, |_, cols, pis| {
        pis.is_empty() && cols.contains(&(SD + 255)) && cols.contains(&(SL + 255))
            && !cols.iter().any(|&c| c < SD)
    });

    let seen = |p: usize| refs_of(&strings[p]);
    for (c, &p) in bool_pos.iter().enumerate() {
        let (cols, _) = seen(p);
        assert!(cols.len() == 1 && cols.contains(&c), "boolCol {c} selected a gate referencing {cols:?}");
    }
    for (g, &p) in piw_pos.iter().enumerate() {
        let (_, pis) = seen(p);
        assert!(pis.contains(&(256 + g)), "workPiBind {g} selected a gate whose PIs are {pis:?}");
    }
    for (k, &p) in prod_pos.iter().enumerate() {
        let (cols, _) = seen(p);
        assert!(!blocks(&cols).is_empty(), "prodColumn {k} selected a gate with no carry block");
    }

    let lst = |v: &[usize]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
    let mut out = String::new();
    out += "-- AUTO-GENERATED by pq_w24_constraint_extract (emit_work24_families) — DO NOT EDIT.\n";
    out += "-- Regenerate: EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract extract_work24\n";
    out += "--\n";
    out += "-- index ↦ POSITION in Specie.Extracted.Work.allGates, per family, matched STRUCTURALLY on the\n";
    out += "-- columns and public inputs each extracted gate references. Fail-closed: a missing or ambiguous\n";
    out += "-- match aborts generation naming the family and index. Nothing here restates a constraint —\n";
    out += "-- every entry points at a gate the extraction already emitted.\n";
    out += &format!("-- gate order at generation: {order_label}\n");
    out += "import Specie.Gen.ExtractedWork\nimport Specie.Machines.WorkNth\n\n";
    out += "set_option maxRecDepth 100000\nset_option maxHeartbeats 2000000\n\n";
    out += "namespace Specie.Extracted.WorkIndex\n\n";
    out += &format!("/-- every extracted work24 gate, in extraction order ({} of them) -/\ndef allGates : List (Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Int → Int → Int → Int) :=\n  [{}]\n\n",
        strings.len(),
        (0..strings.len()).map(|i| format!("Specie.Extracted.Work.gc{i}")).collect::<Vec<_>>().join(", "));
    out += &format!("theorem allGates_length : allGates.length = {} := by rfl\n\n", strings.len());
    for (name, v, doc) in [
        ("boolColPos", &bool_pos, "index = main column c; the gate `l[c]·(l[c]−1)`. Every one of work24's 1892 columns is constrained boolean, with no gap."),
        ("targetBitPos", &tbit_pos, "index = target public-input bit s; the gate `pub[s]·(pub[s] − 1)`. All 256 are present, covering pub 0..255 with no gap. A SEPARATE family from boolColPos, which indexes main columns."),
        ("workPiPos", &piw_pos, "index = 16-bit group g; the gate tying `pub[PI_WORK+g]` to group g's WBIT bits."),
        ("prodColPos", &prod_pos, "index = product column k; identified by its carry blocks — out into k (k<62), in from k−1 (k≥1), so k=0 and k=62 are the initial and final carry boundaries."),
        ("scanDecPos", &dec_pos, "index = scan step s; the `dec` recurrence, which touches no WSC_LTR column."),
        ("scanLtrPos", &ltr_pos, "index = scan step s; the `ltr` recurrence."),
    ] {
        out += &format!("/-- {doc} -/\ndef {name} : List Nat := [{}]\n", lst(v));
        out += &format!("theorem {name}_length : {name}.length = {} := by rfl\n", v.len());
        out += &format!("theorem {name}_bounded : ∀ i ∈ {name}, i < allGates.length := by decide\n\n");
    }
    out += "/-- the uniform booleanity polynomial, for the identities below -/\n";
    out += "def boolGate (c : Nat) : Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Int → Int → Int → Int :=\n  fun l _ _ _ _ _ _ _ => l c * (l c - 1)\n\n";
    out += "/-- the uniform work-PI binding polynomial: group g's sixteen WBIT bits, LE, minus pub[256+g] -/\n";
    out += "def workPiGate (g : Nat) : Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Int → Int → Int → Int :=\n";
    out += "  fun l _ _ _ pub_ _ _ _ =>\n    (";
    for j in 0..16usize {
        if j == 0 {
            out += &format!("0 + l (16 * g + {j}) * {}", 1u32 << j);
        } else {
            out += &format!(" + l (16 * g + {j}) * {}", 1u32 << j);
        }
    }
    out += ") - pub_ (256 + g)\n\n";
    out += "/-- the uniform target-bit booleanity polynomial -/\n";
    out += "def targetBitGate (s : Nat) : Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Specie.Extracted.Work.Row → Int → Int → Int → Int :=\n  fun _ _ _ _ pub_ _ _ _ => pub_ s * (pub_ s - 1)\n\n";
    for (c, &pos) in bool_pos.iter().enumerate() {
        out += &format!("theorem boolCol_eq_{c} : Specie.Extracted.Work.gc{pos} = boolGate {c} := by rfl\n");
    }
    out += "\n";
    for (st, &pos) in tbit_pos.iter().enumerate() {
        out += &format!("theorem targetBit_eq_{st} : Specie.Extracted.Work.gc{pos} = targetBitGate {st} := by rfl\n");
    }
    out += "\n";    for (g, &pos) in piw_pos.iter().enumerate() {
        out += &format!("theorem workPiBind_eq_{g} : Specie.Extracted.Work.gc{pos} = workPiGate {g} := by rfl\n");
    }
    out += "\n";
    out += "/-- the 8-bit work limb `i`: `WBIT + 8i .. +7`, little-endian -/\ndef wbyteG (l : Specie.Extracted.Work.Row) (i : Nat) : Int :=\n  ";
    out += &(0..8).map(|b| format!("l (8 * i + {b}) * {}", 1u32 << b)).collect::<Vec<_>>().join(" + ");
    out += "\n\n/-- the 8-bit remainder limb `i`: `RBIT + 8i .. +7` -/\ndef rbyteG (l : Specie.Extracted.Work.Row) (i : Nat) : Int :=\n  ";
    out += &(0..8).map(|b| format!("l (256 + 8 * i + {b}) * {}", 1u32 << b)).collect::<Vec<_>>().join(" + ");
    out += "\n\n/-- the 8-bit target limb `j`, assembled from the MSB-FIRST target public inputs: LE byte j is\n    BE byte 31−j, and bit b is scan position 8(31−j) + (7−b) -/\ndef tbyteG (pub_ : Specie.Extracted.Work.Row) (j : Nat) : Int :=\n  ";
    out += &(0..8).map(|b| format!("pub_ (8 * (31 - j) + {}) * {}", 7 - b, 1u32 << b)).collect::<Vec<_>>().join(" + ");
    out += "\n\n/-- the witnessed 14-bit carry out of product column `k` -/\ndef carryG (l : Specie.Extracted.Work.Row) (k : Nat) : Int :=\n  ";
    out += &(0..14).map(|b| format!("l (512 + 14 * k + {b}) * {}", 1u32 << b)).collect::<Vec<_>>().join(" + ");
    out += "\n\n";
    for (k, &pos) in prod_pos.iter().enumerate() {
        let mut rhs: Vec<String> = Vec::new();
        if k >= 1 { rhs.push(format!("carryG l {}", k - 1)); }
        for i in 0..=k.min(31) {
            let j = k - i;
            if j < 32 { rhs.push(format!("wbyteG l {i} * tbyteG pub_ {j}")); }
        }
        if k < 32 { rhs.push(format!("wbyteG l {k}")); rhs.push(format!("rbyteG l {k}")); }
        let mut lhs = rhs.join(" + ");
        if k == 32 { lhs += " - 1"; }
        if k < NP - 1 { lhs += &format!(" - 256 * carryG l {k}"); }
        out += &format!("/-- product column {k}: the extracted gate IS this polynomial (proved by `ring`). -/\ntheorem prodColumn_eq_{k} (l n lp np pub_ : Specie.Extracted.Work.Row) (FIRST LAST TRANS : Int) :\n  Specie.Machines.WorkNth.nth allGates (Specie.Machines.WorkNth.nthN prodColPos {k}) l n lp np pub_ FIRST LAST TRANS\n    = {lhs} := by\n  show Specie.Extracted.Work.gc{pos} l n lp np pub_ FIRST LAST TRANS = _\n  simp only [Specie.Extracted.Work.gc{pos}, wbyteG, rbyteG, tbyteG, carryG]\n  ring\n\n");
    }
    out += &format!("/-- the remainder's bit at MSB-first scan position `s`: BE byte 31−s/8, bit 7−s%8 (RBIT={R}) -/\ndef rbitG (l : Specie.Extracted.Work.Row) (s : Nat) : Int := l ({R} + 8 * (31 - s / 8) + (7 - s % 8))\n\n");
    out += "/-- the target's bit at scan position `s` — the target public inputs are MSB-first already -/\ndef tbitG (pub_ : Specie.Extracted.Work.Row) (s : Nat) : Int := pub_ s\n\n";
    out += &format!("/-- the `dec` rail at step `s` (WSC_DEC={SD}): has a differing bit been seen at or above `s` -/\ndef decG (l : Specie.Extracted.Work.Row) (s : Nat) : Int := l ({SD} + s)\n\n");
    out += &format!("/-- the `ltr` rail at step `s` (WSC_LTR={SL}): did the first differing bit have r=0, target=1 -/\ndef ltrG (l : Specie.Extracted.Work.Row) (s : Nat) : Int := l ({SL} + s)\n\n");
    out += "/-- the rails ENTERING step `s`. Both start at zero, which is what makes step 0's gate shorter\n    than the rest — the AIR seeds `prev_dec`/`prev_ltr` with the constant 0. -/\ndef prevDecG (l : Specie.Extracted.Work.Row) (s : Nat) : Int := if s = 0 then 0 else decG l (s - 1)\n\ndef prevLtrG (l : Specie.Extracted.Work.Row) (s : Nat) : Int := if s = 0 then 0 else ltrG l (s - 1)\n\n";
    out += "/-- step `s`'s `dec` recurrence, as the polynomial that must vanish: latch once decided, else a\n    differing bit decides. `(rb − tb)^2` is the AIR's own difference indicator. -/\ndef scanDecPoly (l pub_ : Specie.Extracted.Work.Row) (s : Nat) : Int :=\n  decG l s - prevDecG l s - (1 - prevDecG l s) * (rbitG l s - tbitG pub_ s) ^ 2\n\n";
    out += "/-- step `s`'s `ltr` recurrence: record `r < target` at the FIRST differing bit only — note the\n    gate gates on `prevDec`, not `prevLtr`. -/\ndef scanLtrPoly (l pub_ : Specie.Extracted.Work.Row) (s : Nat) : Int :=\n  ltrG l s - prevLtrG l s - (1 - prevDecG l s) * ((1 - rbitG l s) * tbitG pub_ s)\n\n";
    for (st, &pos) in dec_pos.iter().enumerate() {
        out += &format!("theorem scanDec_eq_{st} (l n lp np pub_ : Specie.Extracted.Work.Row) (FIRST LAST TRANS : Int) :\n  Specie.Machines.WorkNth.nth allGates (Specie.Machines.WorkNth.nthN scanDecPos {st}) l n lp np pub_ FIRST LAST TRANS\n    = scanDecPoly l pub_ {st} := by\n  show Specie.Extracted.Work.gc{pos} l n lp np pub_ FIRST LAST TRANS = _\n  norm_num [Specie.Extracted.Work.gc{pos}, scanDecPoly, decG, prevDecG, rbitG, tbitG]\n  try ring\n\n");
    }
    for (st, &pos) in ltr_pos.iter().enumerate() {
        out += &format!("theorem scanLtr_eq_{st} (l n lp np pub_ : Specie.Extracted.Work.Row) (FIRST LAST TRANS : Int) :\n  Specie.Machines.WorkNth.nth allGates (Specie.Machines.WorkNth.nthN scanLtrPos {st}) l n lp np pub_ FIRST LAST TRANS\n    = scanLtrPoly l pub_ {st} := by\n  show Specie.Extracted.Work.gc{pos} l n lp np pub_ FIRST LAST TRANS = _\n  norm_num [Specie.Extracted.Work.gc{pos}, scanLtrPoly, ltrG, prevLtrG, decG, prevDecG, rbitG, tbitG]\n  try ring\n\n");
    }
    for c in W..WD {
        let pos = bool_pos[c];
        out += &format!("theorem colBool_eq_{c} (l n lp np pub_ : Specie.Extracted.Work.Row) (FIRST LAST TRANS : Int) :\n  Specie.Machines.WorkNth.nth allGates (Specie.Machines.WorkNth.nthN boolColPos {c}) l n lp np pub_ FIRST LAST TRANS\n    = l {c} * (l {c} - 1) := by\n  show Specie.Extracted.Work.gc{pos} l n lp np pub_ FIRST LAST TRANS = _\n  rfl\n\n");
    }
    for (st, &pos) in tbit_pos.iter().enumerate() {
        out += &format!("theorem tbitBool_eq_{st} (l n lp np pub_ : Specie.Extracted.Work.Row) (FIRST LAST TRANS : Int) :\n  Specie.Machines.WorkNth.nth allGates (Specie.Machines.WorkNth.nthN targetBitPos {st}) l n lp np pub_ FIRST LAST TRANS\n    = tbitG pub_ {st} * (tbitG pub_ {st} - 1) := by\n  show Specie.Extracted.Work.gc{pos} l n lp np pub_ FIRST LAST TRANS = _\n  rfl\n\n");
    }
    out += "/-- a product of two byte-valued limbs, bounded — supplied to `omega` as an ATOM so the column\n    bounds below stay linear. Local to this file: the lift layer that would otherwise provide it imports\n    this one. -/\ntheorem prodAtom_bound {a b : Int} (ha : 0 ≤ a ∧ a ≤ 255) (hb : 0 ≤ b ∧ b ≤ 255) :\n    0 ≤ a * b ∧ a * b ≤ 65025 := by\n  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb\n  exact ⟨mul_nonneg a0 b0, by nlinarith⟩\n\n";
    for (k, _) in prod_pos.iter().enumerate() {
        let mut terms: Vec<String> = Vec::new();
        let mut haves: Vec<String> = Vec::new();
        if k >= 1 {
            terms.push(format!("carryG l {}", k - 1));
            haves.push(format!("  have hin := hc {} (by norm_num)\n", k - 1));
        }
        for i in 0..=k.min(31) {
            let j = k - i;
            if j < 32 {
                terms.push(format!("wbyteG l {i} * tbyteG pub_ {j}"));
                haves.push(format!("  have hp{i} := prodAtom_bound (hw {i} (by norm_num)) (ht {j} (by norm_num))\n"));
            }
        }
        if k < 32 {
            terms.push(format!("wbyteG l {k}"));
            terms.push(format!("rbyteG l {k}"));
            haves.push(format!("  have hwk := hw {k} (by norm_num)\n"));
            haves.push(format!("  have hrk := hrb {k} (by norm_num)\n"));
        }
        let mut poly = terms.join(" + ");
        if k == 32 { poly += " - 1"; }
        if k < NP - 1 {
            poly += &format!(" - 256 * carryG l {k}");
            haves.push(format!("  have hout := hc {k} (by norm_num)\n"));
        }
        out += &format!("/-- product column {k}'s value is far inside (−p, p) — the conservative bound the field lift needs. -/\ntheorem prodColumn_boundF_{k} (l pub_ : Specie.Extracted.Work.Row)\n    (hw : ∀ i, i < 32 → 0 ≤ wbyteG l i ∧ wbyteG l i ≤ 255)\n    (hrb : ∀ i, i < 32 → 0 ≤ rbyteG l i ∧ rbyteG l i ≤ 255)\n    (ht : ∀ j, j < 32 → 0 ≤ tbyteG pub_ j ∧ tbyteG pub_ j ≤ 255)\n    (hc : ∀ k, k < 62 → 0 ≤ carryG l k ∧ carryG l k ≤ 16383) :\n    -2130706433 < ({poly}) ∧ ({poly}) < 2130706433 := by\n{}  omega\n\n", haves.concat());
    }
    out += "/-- the scan's TERMINAL constraint `prev_dec·(1 − prev_ltr)` at step 255. -/\n";
    out += &format!("def scanBoundaryPos : Nat := {boundary_pos}\n");
    out += "theorem scanBoundaryPos_bounded : scanBoundaryPos < allGates.length := by decide\n\n";
    out += "/-- the terminal polynomial: decided implies `r < target` was recorded. -/\ndef scanBoundaryPoly (l : Specie.Extracted.Work.Row) : Int := decG l 255 * (1 - ltrG l 255)\n\n";
    out += &format!("theorem scanBoundary_eq (l n lp np pub_ : Specie.Extracted.Work.Row) (FIRST LAST TRANS : Int) :\n  Specie.Machines.WorkNth.nth allGates scanBoundaryPos l n lp np pub_ FIRST LAST TRANS = scanBoundaryPoly l := by\n  show Specie.Extracted.Work.gc{boundary_pos} l n lp np pub_ FIRST LAST TRANS = _\n  norm_num [Specie.Extracted.Work.gc{boundary_pos}, scanBoundaryPoly, decG, ltrG]\n  try ring\n\n");
    out += "end Specie.Extracted.WorkIndex\n";

    if write {
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedWorkIndex.lean"),
            &out,
            "work24 family index",
        );
    }
    out
}

#[test]
fn extract_work24_constraints() {
    let air = Work24Air;
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
    let cons = extract_of(&air, prep_w, W_NUM_PIS);

    let mut anchors: Vec<usize> = (WBIT..W_WIDTH).collect();
    anchors.dedup();
    let pi_anchors: Vec<usize> = (W_PI_TARGET..W_PI_WORK + 16).collect();

    let strings = emit_region_sel(&cons, &Region {
        name: "work24 (work = floor(2^256/(target+1)))",
        namespace: "Specie.Extracted.Work",
        anchors,
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/work24_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedWork.lean"),
        aliases: vec![
            (
                "workPiBindsBits".into(),
                format!("pub[{}]", W_PI_WORK),
                format!("The work PUBLIC INPUT's group 0 tied to the witnessed WBIT bits (PI_WORK={W_PI_WORK}, WBIT={WBIT}): the claimed work is the recomposition of the bits the product columns use, not an independent value."),
            ),
            (
                "remainderScanRail".into(),
                format!("l[{WSC_DEC}]"),
                format!("The `r <= target` MSB-first scan's first decided rail (WSC_DEC={WSC_DEC}, WSC_LTR={WSC_LTR}): the comparison that makes the division witness unique."),
            ),
            (
                "carryWitness".into(),
                format!("l[{CARB}]"),
                format!("The first witnessed product-column carry bit (CARB={CARB}): the limb-product accumulation's carries, which are what make field equality integer equality (every column sum < 2^22 << p)."),
            ),
            (
                "remainderBitZero".into(),
                format!("l[{RBIT}]"),
                format!("The division remainder's bit 0 (RBIT={RBIT}): `r` is witnessed in bits, so the integer `r` of the identity is a recomposition."),
            ),
        ],
        identities: Some("formal/extracted/work24_gate_identities.tsv"),
    }, &pi_anchors, 100_000);

    let forward = emit_work24_families(&strings, "extraction order", true);

    let mut reversed: Vec<String> = strings.clone();
    reversed.reverse();
    let backward = emit_work24_families(&reversed, "REVERSED (control)", false);
    assert_ne!(forward, backward, "reversing the gate list must move the POSITIONS — else this control proves nothing");
    let pos_of = |text: &str, name: &str| -> Vec<usize> {
        let head = format!("def {name} : List Nat := [");
        let i = text.find(&head).unwrap_or_else(|| panic!("{name} missing from the emitted index")) + head.len();
        let j = text[i..].find(']').unwrap() + i;
        text[i..j].split(',').filter(|x| !x.trim().is_empty()).map(|x| x.trim().parse::<usize>().unwrap()).collect()
    };
    for fam in ["boolColPos", "workPiPos", "prodColPos", "scanDecPos", "scanLtrPos"] {
        let f = pos_of(&forward, fam);
        let b = pos_of(&backward, fam);
        assert_eq!(f.len(), b.len(), "{fam}: family size changed under reordering");
        for (idx, (&pf, &pb)) in f.iter().zip(b.iter()).enumerate() {
            assert_eq!(
                strings[pf], reversed[pb],
                "{fam} index {idx}: reordering changed WHICH GATE the accessor selects — the mapping is not semantic"
            );
        }
    }

    assert_identities_resolved();
}

#[test]
fn extract_other_airs() {
    let c = Consts24::frozen();

    {
        let air = Membership24Air { c: c.clone() };
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), 64);
        emit_region(&cons, &Region {
            name: "membership", namespace: "Specie.Extracted.Mem",
            anchors: (NODE_COL..NODE_COL + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/membership24_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedMembership.lean"),
            aliases: vec![(
                "memSeedsLeaf".into(), format!("l[{}] - pub[0]", NODE_COL),
                format!("The membership fold-seed weld `FIRST·(NODE[0] − leaf[0])` (NODE={NODE_COL}, leaf = PI 0): the membership fold starts at the claimed leaf, extracted from eval."),
            )],
            identities: Some("formal/extracted/membership24_gate_identities.tsv"),
        });
    }

    {
        let air = MultiWotsBatchAir { c: c.clone(), n: 2 };
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), 128);
        emit_region(&cons, &Region {
            name: "active", namespace: "Specie.Extracted.Active",
            anchors: vec![IS_REAL_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/multi_wots_is_real_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedActive.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/multi_wots_is_real_gate_identities.tsv"),
        });
    }

    {
        use specie_prover::air::chain_id_fold24::{ChainIdFold24Air, CHAIN_ID_OFF, NUM_PIS as CIF_PIS, NW};
        use specie_prover::poseidon2_w24::N2;
        use specie_prover::poseidon2_w24::{pend_out, PB2};
        let air = ChainIdFold24Air { c: c.clone() };
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), CIF_PIS);
        let out0 = (NW - 1) * PB2 + pend_out(0);
        emit_region(&cons, &Region {
            name: "chain_id_fold", namespace: "Specie.Extracted.ChainId",
            anchors: (out0..out0 + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/chain_id_fold24_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedChainIdFold.lean"),
            aliases: vec![(
                "foldOutputIsChainId".into(), format!("l[{out0}] - pub[{CHAIN_ID_OFF}]"),
                format!("The chain_id OUTPUT weld `acc_final[0] − chain_id[0]` (out col {out0} = (NW−1)·PB2+pend_out(0); chain_id = PI {CHAIN_ID_OFF}): chain_id is FORCED to equal the computed fold output, not a free PI — a chain cannot expose chain_id ≠ fold(its 5 params). Extracted from eval."),
            )],
            identities: Some("formal/extracted/chain_id_fold24_gate_identities.tsv"),
        });

        // spec: rule:bridgeregister
        let cfg = (NW - 1) * N2;
        let pi_o13: Vec<usize> = (cfg..cfg + N2).collect();
        emit_region_pi(&cons, &Region {
            name: "chain_id_o13", namespace: "Specie.Extracted.ChainIdO13",
            anchors: vec![],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/chain_id_fold24_o13_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedChainIdO13.lean"),
            aliases: vec![
                ("envelopeVersionPinned".into(), format!("pub[{cfg}] -"),
                 format!("The config word's limb 0 (PI {cfg}) is pinned to ENVELOPE_VERSION_V1 — one admitted verifier profile, and the whole of in-circuit envelope conformance. Extracted from eval.")),
                ("cfgReservedPinned2".into(), format!("pub[{}]", cfg + 2),
                 format!("The config word's reserved limb 2 (PI {}) is pinned to zero; its nine siblings are pinned by the same gate shape, so no future field can ride into chain_id unchecked. Extracted from eval.", cfg + 2)),
            ],
            identities: Some("formal/extracted/chain_id_fold24_o13_gate_identities.tsv"),
        }, &pi_o13);
    }

    {
        let air = MintCommitment24Air { c: c.clone() };
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), 64);
        emit_region(&cons, &Region {
            name: "mint", namespace: "Specie.Extracted.Mint",
            anchors: (0..37).chain((0..12).map(|i| specie_prover::air::mint_commitment24::P2_COL + specie_prover::poseidon2_w24::pend_out(i))).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/mint_commitment24_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedMint.lean"),
            aliases: vec![(
                "mintCidBound".into(), format!("l[{}] - pub[0]", CID_COL),
                format!("The mint chain_id weld `CID[0] − PI_CID[0]` (CID={CID_COL} = PI 0): the mint commitment's chain_id is bound to its public input, extracted from eval."),
            )],
            identities: Some("formal/extracted/mint_commitment24_gate_identities.tsv"),
        });
    }

    {
        let air = RegistryTransition24Air { c: c.clone() };
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), 64);
        emit_region(&cons, &Region {
            name: "registry", namespace: "Specie.Extracted.Reg",
            anchors: vec![CNT_COL],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/registry_transition24_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedRegistry.lean"),
            aliases: vec![(
                "registryCntFull".into(), "l[1] - 30".into(),
                "The registry fold-length counter reaching DEPTH `LAST·(CNT − 30)` (CNT=1, DEPTH=30): the transition folds the full tree depth, extracted from eval.".into(),
            )],
            identities: None,
        });
    }


    {
        use specie_prover::air::nonmem_order24::{NonmemOrder24Air, RP as NM_RP};
        let air = NonmemOrder24Air { c: c.clone() };
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), 64);
        emit_region(&cons, &Region {
            name: "nonmem_order", namespace: "Specie.Extracted.NonmemOrder",
            anchors: (NM_RP..NM_RP + 12).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/nonmem_order24_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedNonmemOrder.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/nonmem_order24_gate_identities.tsv"),
        });
    }

    {
        use specie_prover::air::balance_weld24::{BalanceWeld24Air, CARRY as BW_CARRY};
        let air = BalanceWeld24Air;
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), 64);
        emit_region(&cons, &Region {
            name: "balance_weld", namespace: "Specie.Extracted.BalanceWeld",
            anchors: (BW_CARRY..BW_CARRY + 4).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/balance_weld24_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedBalanceWeld.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/balance_weld24_gate_identities.tsv"),
        });
    }

    {
        use specie_prover::air::mono_advance24::{MonoAdvance24Air, CARRY as MA_CARRY};
        let air = MonoAdvance24Air;
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), 64);
        emit_region(&cons, &Region {
            name: "mono_advance", namespace: "Specie.Extracted.MonoAdvance",
            anchors: (MA_CARRY..MA_CARRY + 2).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/mono_advance24_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedMonoAdvance.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/mono_advance24_gate_identities.tsv"),
        });
    }

    {
        use specie_prover::air::word_cmp24::{WordCmp24Air, CANON as WC_CANON};
        let air = WordCmp24Air;
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), 64);
        emit_region(&cons, &Region {
            name: "word_cmp_canon", namespace: "Specie.Extracted.WordCmpCanon",
            anchors: vec![WC_CANON, WC_CANON + 1],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/word_cmp24_canon_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedWordCmpCanon.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/word_cmp24_canon_gate_identities.tsv"),
        });
    }

    {
        use specie_prover::air::word_cmp24::{WordCmp24Air, DEC as WC_DEC, LTR as WC_LTR};
        let air = WordCmp24Air;
        let cons = extract_of(&air, BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0), 64);
        emit_region(&cons, &Region {
            name: "word_cmp_lex", namespace: "Specie.Extracted.WordCmpLex",
            anchors: vec![WC_DEC + 1, WC_LTR + 1],
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/word_cmp24_lex_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedWordCmpLex.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/word_cmp24_lex_gate_identities.tsv"),
        });
    }

    assert_identities_resolved();
}


fn occ_under_mul(col: usize, e: &SE<F>, under_mul: bool, out: &mut Vec<bool>) {
    match e {
        SE::Variable(SymbolicVariable { entry: Entry::Main { offset }, index, .. }) => {
            if *offset == 0 && *index == col { out.push(under_mul); }
        }
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } => { occ_under_mul(col, x, under_mul, out); occ_under_mul(col, y, under_mul, out); }
        SE::Mul { x, y, .. } => { occ_under_mul(col, x, true, out); occ_under_mul(col, y, true, out); }
        SE::Neg { x, .. } => occ_under_mul(col, x, under_mul, out),
        _ => {}
    }
}

fn is_constant(e: &SE<F>) -> bool {
    match e {
        SE::Constant(_) => true,
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => is_constant(x) && is_constant(y),
        SE::Neg { x, .. } => is_constant(x),
        _ => false,
    }
}

fn pinning_occ(col: usize, e: &SE<F>, blocked: bool, out: &mut Vec<bool>) {
    match e {
        SE::Variable(SymbolicVariable { entry: Entry::Main { offset }, index, .. }) => {
            if *offset == 0 && *index == col { out.push(blocked); }
        }
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } => { pinning_occ(col, x, blocked, out); pinning_occ(col, y, blocked, out); }
        SE::Mul { x, y, .. } => {
            pinning_occ(col, x, blocked || !is_constant(y), out);
            pinning_occ(col, y, blocked || !is_constant(x), out);
        }
        SE::Neg { x, .. } => pinning_occ(col, x, blocked, out),
        _ => {}
    }
}

fn value_pinned(col: usize, e: &SE<F>) -> bool {
    let mut o = Vec::new();
    pinning_occ(col, e, false, &mut o);
    o.iter().any(|blocked| !blocked)
}

fn refs_target(col: usize, e: &SE<F>) -> bool {
    match e {
        SE::Variable(SymbolicVariable { entry: Entry::Main { offset }, index, .. }) => !(*offset == 0 && *index == col),
        SE::Variable(_) => true,
        SE::IsFirstRow | SE::IsLastRow | SE::IsTransition => true,
        SE::Constant(_) => false,
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => refs_target(col, x) || refs_target(col, y),
        SE::Neg { x, .. } => refs_target(col, x),
    }
}

fn pow2_coeffs(e: &SE<F>, out: &mut BTreeSet<u32>) {
    fn has_var(e: &SE<F>) -> bool {
        match e {
            SE::Variable(_) | SE::IsFirstRow | SE::IsLastRow | SE::IsTransition => true,
            SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => has_var(x) || has_var(y),
            SE::Neg { x, .. } => has_var(x),
            SE::Constant(_) => false,
        }
    }
    let pow2 = |e: &SE<F>| -> Option<u32> {
        if let SE::Constant(c) = e { let v = c.as_canonical_u32(); if v >= 2 && v.is_power_of_two() { return Some(v); } }
        None
    };
    match e {
        SE::Mul { x, y, .. } => {
            if let Some(v) = pow2(x) { if has_var(y) { out.insert(v); } }
            if let Some(v) = pow2(y) { if has_var(x) { out.insert(v); } }
            pow2_coeffs(x, out); pow2_coeffs(y, out);
        }
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } => { pow2_coeffs(x, out); pow2_coeffs(y, out); }
        SE::Neg { x, .. } => pow2_coeffs(x, out),
        _ => {}
    }
}
fn is_decomposition(e: &SE<F>) -> bool {
    let mut s = BTreeSet::new();
    pow2_coeffs(e, &mut s);
    s.len() >= 4
}

fn contains_local(col: usize, e: &SE<F>) -> bool {
    match e {
        SE::Variable(SymbolicVariable { entry: Entry::Main { offset }, index, .. }) => *offset == 0 && *index == col,
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => contains_local(col, x) || contains_local(col, y),
        SE::Neg { x, .. } => contains_local(col, x),
        _ => false,
    }
}

fn is_booleanity_for(col: usize, e: &SE<F>) -> bool {
    const P_MINUS_1: u32 = 2_130_706_432;
    fn factors<'a>(e: &'a SE<F>, out: &mut Vec<&'a SE<F>>) {
        match e {
            SE::Mul { x, y, .. } => { factors(x, out); factors(y, out); }
            _ => out.push(e),
        }
    }
    let is_col = |e: &SE<F>| matches!(e,
        SE::Variable(SymbolicVariable { entry: Entry::Main { offset }, index, .. }) if *offset == 0 && *index == col);
    let is_col_minus_one = |e: &SE<F>| match e {
        SE::Sub { x, y, .. } => is_col(x) && matches!(&**y, SE::Constant(c) if c.as_canonical_u32() == 1),
        SE::Add { x, y, .. } => (is_col(x) && matches!(&**y, SE::Constant(c) if c.as_canonical_u32() == P_MINUS_1))
                            || (is_col(y) && matches!(&**x, SE::Constant(c) if c.as_canonical_u32() == P_MINUS_1)),
        _ => false,
    };
    let mut fs = Vec::new();
    factors(e, &mut fs);
    fs.iter().any(|f| is_col(f)) && fs.iter().any(|f| is_col_minus_one(f))
}

fn has_additive(e: &SE<F>) -> bool {
    match e {
        SE::Add { .. } | SE::Sub { .. } => true,
        SE::Mul { x, y, .. } => has_additive(x) || has_additive(y),
        SE::Neg { x, .. } => has_additive(x),
        _ => false,
    }
}

fn peel_gates(e: &SE<F>) -> (Vec<&SE<F>>, Vec<&SE<F>>) {
    fn flat<'a>(e: &'a SE<F>, out: &mut Vec<&'a SE<F>>) {
        match e { SE::Mul { x, y, .. } => { flat(x, out); flat(y, out); } _ => out.push(e) }
    }
    let mut fs = Vec::new();
    flat(e, &mut fs);
    let (core, gates): (Vec<_>, Vec<_>) = fs.into_iter().partition(|f| has_additive(f));
    (gates, core)
}

fn const_scaled_only(col: usize, e: &SE<F>) -> bool {
    match e {
        SE::Mul { x, y, .. } => match (contains_local(col, x), contains_local(col, y)) {
            (false, false) => true,
            (true, false) => !refs_target(col, y) && const_scaled_only(col, x),
            (false, true) => !refs_target(col, x) && const_scaled_only(col, y),
            (true, true) => false,
        },
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } =>
            const_scaled_only(col, x) && const_scaled_only(col, y),
        SE::Neg { x, .. } => const_scaled_only(col, x),
        _ => true,
    }
}

fn is_weighted_term_of(col: usize, e: &SE<F>) -> bool {
    let (gates, core) = peel_gates(e);
    if gates.iter().any(|g| contains_local(col, g)) { return false; }
    core.iter().all(|c| const_scaled_only(col, c))
}

fn in_gate_position(col: usize, e: &SE<F>) -> bool {
    in_gate_pos(col, e, false)
}
fn in_gate_pos(col: usize, e: &SE<F>, in_sum: bool) -> bool {
    match e {
        SE::Mul { x, y, .. } => {
            (contains_local(col, x) && refs_target(col, y))
                || (contains_local(col, y) && refs_target(col, x))
                || in_gate_pos(col, x, in_sum) || in_gate_pos(col, y, in_sum)
        }
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } =>
            in_gate_pos(col, x, true) || in_gate_pos(col, y, true),
        SE::Neg { x, .. } => in_gate_pos(col, x, in_sum),
        _ => false,
    }
}

fn free_selector_candidates(cons: &[SE<F>]) -> Vec<usize> {
    let small: Vec<&SE<F>> = cons.iter().filter(|e| {
        let mut seen = HashSet::new();
        let mut set = BTreeSet::new();
        cols(e, &mut seen, &mut set);
        seen.len() < 100
    }).collect();
    let mut all_cols = BTreeSet::new();
    for e in &small {
        let mut seen = HashSet::new();
        let mut set = BTreeSet::new();
        cols(e, &mut seen, &mut set);
        all_cols.extend(set);
    }
    let boolean_like = |col: usize| -> bool {
        small.iter().any(|e| {
            let mut o = Vec::new();
            occ_under_mul(col, e, false, &mut o);
            if o.len() < 2 { return false; }
            let mut seen = HashSet::new();
            let mut set = BTreeSet::new();
            cols(e, &mut seen, &mut set);
            set.len() <= 2
        })
    };
    let mut candidates: Vec<usize> = Vec::new();
    for &col in &all_cols {
        if !boolean_like(col) { continue; }
        let determined = small.iter().any(|e| value_pinned(col, e));
        let gated = small.iter().any(|e|
            !is_booleanity_for(col, e)
                && !(is_decomposition(e) && is_weighted_term_of(col, e))
                && in_gate_position(col, e));
        if gated && !determined { candidates.push(col); }
    }
    candidates.sort();
    candidates
}

#[test]
fn determinacy_scan_free_selectors() {
    let c = Consts24::frozen();
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    let air = BlockAir { c, depth: 2, segs: ops.len(), ops, economics: true, derive_emission: true, height: 0 };
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
    let cons = get_symbolic_constraints::<F, _>(&air, prep_w, 256);
    let candidates_of = || free_selector_candidates(&cons);

    let name = |col: usize| -> &'static str {
        match col {
            x if x == SLKTX_COL => "SLKTX",
            x if x == SRGTX_COL => "SRGTX",
            x if x == SLF_COL => "SLF",
            x if x == SLOCKW_COL => "SLOCKW",
            x if x == SRELW_COL => "SRELW",
            x if x == SREGW_COL => "SREGW",
            x if x == STXLOCKW_COL => "STXLOCKW",
            x if x == SLO_SEG_COL => "SLO_SEG",
            x if x == SDIGFOLD_COL => "SDIGFOLD",
            x if x == SDIGRST_COL => "SDIGRST",
            x if x == SLASTOUT_COL => "SLASTOUT",
            x if x == BDACC_COL => "BDACC",
            x if x == ANYDEL_COL => "ANYDEL",
            x if x == BIT_COL => "BIT",
            x if x == SCB2_COL => "SCB2",
            x if x == PREVMAT_COL => "PREVMAT",
            x if x == specie_prover::air::block_tx24::ANYREL_COL => "ANYREL",
            x if x == NOUTL_COL => "NOUTL",
            _ => "?",
        }
    };
    let allow: std::collections::HashMap<usize, &str> = [
        (SLKTX_COL,   "ROBUSTNESS: free boolean, but the pin STXEW·SLKTX·(1-next.SLOCKW) forces a real BridgeLock lane whenever SLKTX=1, re-pinning W0F ⇒ a free value can't disable fee/expiry (slktx_free_selector_disables_v1_weld + slktx_fix_spurious_lock_rejected)"),
        (SRGTX_COL,   "ROBUSTNESS: v3 mirror of SLKTX; pin STXEW·SRGTX·(1-next.SREGW) + slktx·srgtx==0 (v3_register_block_dig_fee_expiry_enforced)"),
        (specie_prover::air::block_tx24::HOSTW_COL,   "DETERMINED (SLF binding): boolean, held within a segment, pinned on every segment-last row to next.SLOCKW + next.SREGW and to 0 on the trace's last row ⇒ a function of the bridge selectors (Specie.Machines.SlfOwnership.lean host_next_bridge / host_last); mutation rows 'SLF binding: HOST *' KILLED"),
        (SRELW_COL,   "DETERMINED-CONDITIONAL: op-partition; NOTE release mint-containment is a FOLD obligation (soundness-audit-selectors) — gates RELEASE activation"),
        (SLO_SEG_COL, "DETERMINED-CONDITIONAL: sc1·(SLO_SEG - SLASTOUT·(1-SLKTX-SRGTX) - SLOCKW - SREGW) defines it where sc1=1; boolean+const-in-seg elsewhere; the SLKTX/SRGTX freedom inside is handled by their pins above"),
        (ANYDEL_COL,  "RECURRENCE — MACHINE-DISCHARGED (formal/Specie/Machines/ExtractedAnyDelProof.lean): next.ANYDEL is FORCED = ANYDEL OR SDEL at seg-ends (anydel_advance_forced) + hold + first-row seed 0 ⇒ determined by the recurrence, not free. The determinacy obligation SLKTX would have FAILED, ANYDEL passes"),
        (BIT_COL,     "SAFE-BY-WELD — DISCHARGED, machine-checked (formal/Specie/Block/ExtractedMembershipProof.lean: bit0_input_is_node_sib / bit1_input_is_sib_node / bit_flip_changes_perm_input — the ANYDEL standard) + tested (pq_w24_membership::w24_membership_free_bit_cannot_hit_committed_root), plan 1.1: free merkle path direction bit, but the extracted order gates FORCE the perm input from (BIT,node,sib) — BIT=0⇒(node,sib), BIT=1⇒SWAP(sib,node) — so a wrong bit swaps the perm input ⇒ (Poseidon2 injectivity, external, as for the seed) a different fold root ⇒ the fold==root weld rejects. block_tx24's fixed-R membership IS this component. Same class as STXLOCKW's LKD==LK2D"),
        (specie_prover::air::block_tx24::ANYREL_COL, "RECURRENCE: sticky OR of prior SRELW — first_row=0, const-in-seg, next.ANYREL == ANYREL + srel − ANYREL·srel at seg boundaries (identical recurrence class to ANYDEL/PREVMAT). Determined by the SRELW sequence; gates `stxs·ANYREL == 0` so no tx may start after any release. Tested: bridge_k_scaling_air::contiguous_bridge_tx_suffix_and_multi_ops"),
        (PREVMAT_COL, "VALUE-DETERMINED — the linear scan can't see it because the sticky OR is nonlinear. PREVMAT is a FORWARD RECURRENCE with NO witness freedom: first_row=0; within-seg constant; at a seg boundary next.PREVMAT == OR(smat, prevmat) = smat+prevmat−smat·prevmat. Given the MAT sequence (itself pinned by the op-partition DEL+INS+MAT+LOCK+REG==IS_ACTIVE one-hot and the matc1·(oo−matured_leaf) weld), PREVMAT is a deterministic function of the trace — an attacker cannot choose it (any off-recurrence value violates the boundary/constant/first-row constraints). It gates matc1_first=matc1·(1−PREVMAT) / matc1_second=matc1·PREVMAT; the stickiness makes the FIRST matured coin the earliest only, so every later maturation is 'second' (fires MAT2ACC), and has2_mat==Σ matc1·PREVMAT is boolean-bounded ⇒ ≤1 first + ≤1 second, each welded to a distinct popped-slot coin (mcb0/mcb1) pinned by the leaf_old fold — closing the double-insert. Tested: coinbase_maturation (honest 1/2-coin + forged-mcb1 + omit-second negatives)."),
        (specie_prover::air::block_tx24::FSUMC_COL, "VALUE-DETERMINED (the FEE+SEC lo->hi carry): boolean by its own pin, and the gated pair FEE_LO+SEC_LO == FSUM_LO + cf*2^16 / FEE_HI+SEC_HI+cf == FSUM_HI with FEE_*, SEC_* and FSUM_* each range-checked under 2^16 leaves exactly one (FSUM_LO, cf): FEE_LO+SEC_LO < 2^17, so cf is its carry and FSUM_LO its residue. Nothing is free. Tested: pq_w24_block_expiry::block24_fee_ceiling_enforced (exact cap accepts, one unit over rejects)."),
        (specie_prover::air::block_tx24::CB2_COL, "COMPARISON BORROW-OUT — VALUE-DETERMINED, and the pin IS the enforcement. Each of the AIR's four two-limb comparisons writes `a_lo − b_lo − d_lo + c1·2^16 = 0` and `a_hi − b_hi − c1 − d_hi + c2·2^16 = 0` with d's limbs range-checked under 2^16 and c1, c2 boolean. Given the compared values — themselves pinned elsewhere — that pair has exactly ONE solution (d, c1, c2), so the borrow-out is a FUNCTION of the comparison, not a free witness: when a < b it is forced to 1 and the pin `G·c2 == 0` fails. Zeroing it is not available to a prover, which is why the pin enforces the inequality rather than being bypassed by it. The scan reports these because the pin is a product, and a product cannot say which factor is the target. THIS ONE: the FLOOR compare, pinned by `g_floor = sflr + slock·sc0` (an ordinary output or a v2 lock's a_lock). Tested: mutation_batch_soundness::{below_floor_rejected_mutation_proven, bridge_lock_amount_below_floor_rejected_mutation_proven}"),
        (specie_prover::air::block_tx24::FCB2_COL, "COMPARISON BORROW-OUT — VALUE-DETERMINED, and the pin IS the enforcement. Each of the AIR's four two-limb comparisons writes `a_lo − b_lo − d_lo + c1·2^16 = 0` and `a_hi − b_hi − c1 − d_hi + c2·2^16 = 0` with d's limbs range-checked under 2^16 and c1, c2 boolean. Given the compared values — themselves pinned elsewhere — that pair has exactly ONE solution (d, c1, c2), so the borrow-out is a FUNCTION of the comparison, not a free witness: when a < b it is forced to 1 and the pin `G·c2 == 0` fails. Zeroing it is not available to a prover, which is why the pin enforces the inequality rather than being bypassed by it. The scan reports these because the pin is a product, and a product cannot say which factor is the target. THIS ONE: fee-carry's fee ceiling, pinned by STXEW — FCB2 == 0 iff realized_fee + sec_fee <= fee_max. Tested: pq_w24_block_expiry::block24_fee_ceiling_enforced (the exact cap accepts, one unit over rejects, and the one-over witness still clears the realized fee alone)"),
        (specie_prover::air::block_tx24::ECB2_COL, "COMPARISON BORROW-OUT — VALUE-DETERMINED, and the pin IS the enforcement. Each of the AIR's four two-limb comparisons writes `a_lo − b_lo − d_lo + c1·2^16 = 0` and `a_hi − b_hi − c1 − d_hi + c2·2^16 = 0` with d's limbs range-checked under 2^16 and c1, c2 boolean. Given the compared values — themselves pinned elsewhere — that pair has exactly ONE solution (d, c1, c2), so the borrow-out is a FUNCTION of the comparison, not a free witness: when a < b it is forced to 1 and the pin `G·c2 == 0` fails. Zeroing it is not available to a prover, which is why the pin enforces the inequality rather than being bypassed by it. The scan reports these because the pin is a product, and a product cannot say which factor is the target. THIS ONE: the expiry weld, pinned on the tx-start GRST row — ECB2 == 0 iff expiry >= H. Tested: pq_w24_block_expiry::block24_expiry_height_enforced (height == expiry accepts, one above rejects)"),
        (specie_prover::air::block_tx24::ERATB_COL + 1, "COMPARISON BORROW-OUT — VALUE-DETERMINED, and the pin IS the enforcement. Each of the AIR's four two-limb comparisons writes `a_lo − b_lo − d_lo + c1·2^16 = 0` and `a_hi − b_hi − c1 − d_hi + c2·2^16 = 0` with d's limbs range-checked under 2^16 and c1, c2 boolean. Given the compared values — themselves pinned elsewhere — that pair has exactly ONE solution (d, c1, c2), so the borrow-out is a FUNCTION of the comparison, not a free witness: when a < b it is forced to 1 and the pin `G·c2 == 0` fails. Zeroing it is not available to a prover, which is why the pin enforces the inequality rather than being bypassed by it. The scan reports these because the pin is a product, and a product cannot say which factor is the target. THIS ONE: the terminal-era compare, pinned by the one-hot's TERMINAL slot — tb2 == 0 iff height >= 27*HALVING_INTERVAL. Tested: sec_fee_soundness::the_terminal_era_slot_and_its_padding_tail_slack (both sides of the boundary, the slot read off the trace, and padding-tail mutation controls in both directions)"),
        (specie_prover::air::block_tx24::FDLO_COL + 7, "SURPLUS-SLACK HIGH BITS, pinned to ZERO and determined. The surplus identity forces `q = recon(FDLO) − 64` to the actual borrow of `Sigma in − Sigma out − fees`, and the 16-bit decomposition then determines every bit of it. Additionally pins bits 7..15 to zero on tx-end rows, which is what bounds |q| <= 64 and makes the mod-p surplus identity INTEGER-exact — a 16-bit q allowed |q·2^16| past p, so the lo constraint could absorb a full wrap and certify a non-integer surplus. Zeroing these bits is therefore the INTENT of the pin, not a bypass of it. Tested: mutation_batch_soundness::bad_conservation_surplus_identity_mutation_proven"),
        (specie_prover::air::block_tx24::FDLO_COL + 8, "surplus-slack high bit: see FDLO_COL + 7."),
        (specie_prover::air::block_tx24::FDLO_COL + 9, "surplus-slack high bit: see FDLO_COL + 7."),
        (specie_prover::air::block_tx24::FDLO_COL + 10, "surplus-slack high bit: see FDLO_COL + 7."),
        (specie_prover::air::block_tx24::FDLO_COL + 11, "surplus-slack high bit: see FDLO_COL + 7."),
        (specie_prover::air::block_tx24::FDLO_COL + 12, "surplus-slack high bit: see FDLO_COL + 7."),
        (specie_prover::air::block_tx24::FDLO_COL + 13, "surplus-slack high bit: see FDLO_COL + 7."),
        (specie_prover::air::block_tx24::FDLO_COL + 14, "surplus-slack high bit: see FDLO_COL + 7."),
        (specie_prover::air::block_tx24::FDLO_COL + 15, "surplus-slack high bit: see FDLO_COL + 7."),
        (specie_prover::air::block_tx24::VW2_COL, "DERIVED-VSIZE word 2, base-256 digit bits. Reported because the digits are weighted by the baseFee BYTES in the division gates, not by constants, so they are not plain range bits. They are nonetheless DETERMINED: `stxe·(vsize - vw0 - 2^8*vw1 - 2^16*vw2) == 0` pins the three words to the in-circuit DERIVED vsize, and with vw0/vw1/vw2 range-checked at 8/8/2 bits the base-256 digits of a given vsize are unique. A wrong digit contradicts that pin, so nothing here is free. Tested: pq_w24_base_fee_sweep (a conserving block at each baseFee on the trajectory) and the base-fee division mutation rows"),
        (specie_prover::air::block_tx24::VW2_COL + 1, "derived-vsize word 2, second bit: see VW2_COL."),
        (SCB2_COL,    "SAFE-BY-WELD/ROBUSTNESS (MAXCB=2, the optional 2nd coinbase output): free boolean, but NOT free-spurious. scb2·(1−sins) ⇒ INSERT, scb2·(1−IS_SEG1) pins it to seg 1, and the salt weld SCB2C1·(INO_salt − coinbase_salt_12(h,1)) FORCES seg-1's salt to the derived index-1 coinbase salt ⇒ scb2=1 on a non-coinbase-salted insert is UNPROVABLE. Its amount joins the ACB emission bucket (ΣACB==emission bounds it — no inflation), its commitment is welded to the ccb1 PI (SCB2C1·(oo−ccb1)) and routed to the RING not S (SCB2C1 NNODE cancel). Conversely scb2=0 on a genuine 2nd coinbase degrades it to an OUT = sins·(1−scb−scb2−srel)=1 caught by the economics conservation identity (Σin−Σout==fee) ⇒ no mint either way. Same ROBUSTNESS class as SLKTX. Tested: coinbase_ring_no_s::{forged_ccb1_is_unprovable, three_output_coinbase_is_unprovable, coinbase_cannot_be_claimed_into_s}"),
    ].into_iter().collect();

    use specie_prover::air::block_tx24::{EM_COL_LO, EM_COL_HI, RL_COL_LO, RL_COL_HI, BL_WIT_LO, BL_WIT_HI, BFN_COL_LO, BFN_COL_HI, BFN_GE_COL, BFN_EQ_COL, BFN_GT_COL, LK_COL_LO, LK_COL_HI, REL_WIT_LO, REL_WIT_HI, RELACC_COL, WIDTH};
    let ranges = [("emission", EM_COL_LO, EM_COL_HI, false),
                  ("release-slack", RL_COL_LO, RL_COL_HI, false),
                  ("lock-minimum slack", LK_COL_LO, LK_COL_HI, false),
                  ("op-4 release witnesses", REL_WIT_LO, REL_WIT_HI, true),
                  ("occupancy block_load", BL_WIT_LO, BL_WIT_HI, false)];
    assert_eq!(ranges.iter().filter(|r| r.3).count(), 1, "exactly one range may be the final block");
    assert_eq!(REL_WIT_HI, WIDTH, "the op-4 release witness block is declared final, so its end must BE the \
                                   current WIDTH — if a block was appended after it, clear is_last and re-point this");
    for (name, lo, hi, is_last) in ranges {
        assert!(hi < WIDTH || is_last, "{name} range ends at WIDTH — it would exempt every later column");
        assert!(hi <= WIDTH, "{name} range ends past WIDTH");
        assert!(hi <= BFN_COL_LO || lo >= BFN_COL_HI, "{name} range overlaps the parent base-fee fragment [{BFN_COL_LO},{BFN_COL_HI})");
        assert!(!(lo <= RELACC_COL && RELACC_COL < hi), "{name} range covers RELACC");
    }
    assert_eq!(BL_WIT_HI, BFN_COL_LO, "occupancy range must end exactly at the parent base-fee fragment");
    let mut base_fee_allow: std::collections::HashMap<usize, &str> = [
        (BFN_EQ_COL, "VALUE-DETERMINED (eq ⇔ used = tau): extracted-AIR constraint eq·A = 0 and extracted-AIR constraint (2ge−1)(U−tau) − A − (1−eq) = 0 with A range-checked nonneg — eq=1 forces A=0 ⇒ U=tau; U=tau forces eq=1 (else A=−1). Model mutation_every_field_rejected (`eq` flip); Lean ExtractedBaseFeeNextProof fact register"),
        (BFN_GE_COL, "VALUE-DETERMINED (ge ⇔ used ≥ tau): U≠tau ⇒ gives (2ge−1)(U−tau) = A+1 ≥ 1, fixing ge to the sign of U−tau; U=tau ⇒ eq=1 ⇒ eq·(1−ge)=0 forces ge=1. Model (`ge` flip); Lean "),
        (specie_prover::air::block_tx24::BFN_FL_COL, "VALUE-DETERMINED (fl <=> raw < F_FEE), pinned in BOTH directions by forward `fl·raw_i = 0` for i>=1 and `fl·(raw_0 − bit0) = 0` force raw in {0,1} when fl=1; the converse `(1−fl)·(raw_0 + 2(Sigma raw_{1..3} + cp) − 2 − e8) = 0` with e8 an 11-bit NONNEG slack forces raw >= 2 when fl=0. So fl is a function of raw. `cp·fl = 0` is then a consistency check over two determined values, not a gate either of them controls"),
        (specie_prover::air::block_tx24::BFN_CP_COL, "VALUE-DETERMINED (cp = the cap carry-out): cp is the final carry of the base-2^8 raw reconstruction `r(3) + rc[2] + cp·2^8`, integer-exact as `raw_full = Sigma raw_k·2^8k + cp·2^32`, so the byte/carry chain forces it. Read by weld (cp ? BASE_FEE_MAX : max(raw,2)) and by exclusivity with fl"),
        (specie_prover::air::block_tx24::BFN_DZ_COL, "VALUE-DETERMINED (dz <=> delta == 0) — and this is a decomposition's ENABLING FACTOR, the shape a whole-equation exclusion hides: `pp8·(dz·Sigma delta bytes) == 0`. Pinned in BOTH directions, so it is not free: `dz·dl[i] = 0` for every delta byte forces delta = 0 when dz = 1, and `(1-dz)·(dsum - 1 - e7) = 0` with e7 a 10-bit NONNEG slack forces delta >= 1 when dz = 0, with `dz·e7 = 0` closing the pair. So dz is a function of the delta bytes, and zeroing it cannot drop the check it enables"),
        (BFN_GT_COL, "DEFINED: gt − ge·(1−eq) = 0 (a unit definition over two determined booleans). Model (`gt` flip); Lean "),
    ].into_iter().collect();
    {
        const RAW: &str = "VALUE-DETERMINED (BFN_RAW byte bit): the raw-fee base-2^8 reconstruction with signed carries forces every byte from the parent baseFee and the quotient (integer-exact: raw_full = Sigma raw_k*2^8k + cp*2^32). Reported rather than treated as a plain range bit because the chain multiplies these bits against carries and the cap flag, so they are not purely constant-scaled. Read by the floor gate and the header-fee weld. Tested: pq_w24_base_fee_sweep + base_fee_next_air";
        for i in 0..32 { base_fee_allow.insert(specie_prover::air::block_tx24::BFN_RAW_COL + i, RAW); }
    }

    let candidates = candidates_of();
    if let Some(q) = std::env::var("WHY").ok().and_then(|v| v.parse::<usize>().ok()) {
        let small: Vec<&SE<F>> = cons.iter().filter(|e| {
            let mut seen = HashSet::new(); let mut set = BTreeSet::new();
            cols(e, &mut seen, &mut set); seen.len() < 100
        }).collect();
        for e in small.iter().filter(|e| contains_local(q, e)) {
            let f = fmt(e);
            eprintln!("WHY {q}: gate={} decomp={} boolpin={} :: {}",
                in_gate_position(q, e), is_decomposition(e), is_booleanity_for(q, e),
                &f[..f.len().min(200)]);
        }
    }
    eprintln!("=== determinacy scan: {} gate∧¬unit-determined columns ===", candidates.len());
    let em_justification = "SAFE-BY-GATE/VALUE-DETERMINED (emission-from-height): sfin-gated era one-hot + rem/borrow decomposition, uniquely determined by the height PI (Σera==1, height==Σera·k·HI+rem, rem<HI); a wrong witness breaks the decomposition ⇒ unprovable. Same class as PREVMAT/NOUTL. Tested: a16_emission.";
    let rl_justification = "SAFE-BY-GATE (ramp-release height slack): srel-gated 29-bit decomposition of height−(AGG_LAG+1); a wrong d breaks the srel-gated height==(AGG_LAG+1)+d pin (⇒ unprovable), and on a release-free block (srel≡0) it is inert. Same class as the emission range. 29 bits is the SOUNDNESS width, not a convenience: a 32-bit d can exceed p, and the gate is a mod-p identity, so d = p−1 would satisfy it at h = AGG_LAG and admit a release one block early. Tested: pq_w24_bridge_release_weld::ramp_release_height_gate; sec_fee_soundness::{forged_slack_cannot_admit_an_early_release, ramp_slack_cannot_wrap_the_field}.";
    use specie_prover::air::block_tx24::MWHI_COL;
    let mwhi_top = |col: usize| col >= MWHI_COL + 8 && col < MWHI_COL + 15;
    assert!(MWHI_COL + 15 < WIDTH);
    let mut unjustified = Vec::new();
    for &col in &candidates {
        let ok = allow.contains_key(&col) || base_fee_allow.contains_key(&col) || (col >= EM_COL_LO && col < EM_COL_HI) || (col >= RL_COL_LO && col < RL_COL_HI) || (col >= BL_WIT_LO && col < BL_WIT_HI) || mwhi_top(col);
        let _ = (em_justification, rl_justification);
        let why = if let Some(j) = base_fee_allow.get(&col) { format!("JUSTIFIED (base-fee per-column): {}", &j[..j.find(':').unwrap_or(j.len())]) } else if ok { "JUSTIFIED".into() } else { "*** UNJUSTIFIED — FREE GATING SELECTOR (finding) ***".into() };
        eprintln!("  col {:>4} {:<10} {}", col, name(col), why);
        if !ok { unjustified.push(col); }
        if !ok && std::env::var("TRIAGE").is_ok() {
            let gates: Vec<String> = cons.iter()
                .filter(|e| {
                    let mut seen = HashSet::new();
                    let mut set = BTreeSet::new();
                    cols(e, &mut seen, &mut set);
                    seen.len() < 100
                })
                .filter(|e| in_gate_position(col, e) && !is_booleanity_for(col, e))
                .map(|e| format!("[decomp={} weighted={}] {}",
                    is_decomposition(e), is_weighted_term_of(col, e), fmt(e)))
                .collect();
            eprintln!("    TRIAGE col {col} ({}) in gate position in {} small constraint(s):", name(col), gates.len());
            for g in gates.iter().take(3) { eprintln!("        {}", &g[..g.len().min(300)]); }
        }
    }
    assert!(
        unjustified.is_empty(),
        "determinacy gate: {} gating column(s) are neither value-determined nor justified — attempt a \
         determinacy proof; a failed proof on a gating selector IS the hole (the SLKTX class). Cols: {:?}",
        unjustified.len(), unjustified,
    );

    {
        let cand: std::collections::BTreeSet<usize> = candidates.iter().copied().collect();
        let mut stale = stale_allow_entries(allow.keys().chain(base_fee_allow.keys()).copied(), &cand);
        let named: Vec<String> = stale.iter().map(|c| format!("{c} ({})", name(*c))).collect();
        assert!(stale.is_empty(),
            "determinacy gate: {} allow entry/entries for columns that are no longer free gating \
             candidates — the pin landed or the column was retired, so DELETE them: {named:?}",
            stale.len());
    }
}


#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RowSel { First, Last, Trans, Every }

fn row_sel(e: &SE<F>) -> RowSel {
    fn walk(e: &SE<F>, seen: &mut HashSet<*const SE<F>>, f: &mut [bool; 3]) {
        match e {
            SE::IsFirstRow => f[0] = true,
            SE::IsLastRow => f[1] = true,
            SE::IsTransition => f[2] = true,
            SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
                if seen.insert(Rc::as_ptr(x)) { walk(x, seen, f); }
                if seen.insert(Rc::as_ptr(y)) { walk(y, seen, f); }
            }
            SE::Neg { x, .. } => { if seen.insert(Rc::as_ptr(x)) { walk(x, seen, f); } }
            _ => {}
        }
    }
    let mut f = [false; 3];
    walk(e, &mut HashSet::new(), &mut f);
    if f[1] { RowSel::Last } else if f[0] { RowSel::First } else if f[2] { RowSel::Trans } else { RowSel::Every }
}

#[derive(Clone, Copy)]
struct Dual { v: F, dv: F, tv: bool, td: bool }
fn eval_at(e: &SE<F>, target: (usize, usize), tval: F, pi_known: bool, pp: &p3_matrix::dense::RowMajorMatrix<F>, r: usize, memo: &mut std::collections::HashMap<*const SE<F>, Dual>) -> Dual {
    use p3_field::AbstractField as _;
    let key = e as *const SE<F>;
    if let Some(v) = memo.get(&key) { return *v; }
    let c = |v: F| Dual { v, dv: F::zero(), tv: false, td: false };
    let d = match e {
        SE::Variable(SymbolicVariable { entry: Entry::Main { offset }, index, .. }) => {
            if (*index, *offset) == target { Dual { v: tval, dv: F::one(), tv: false, td: false } }
            else { Dual { v: F::zero(), dv: F::zero(), tv: true, td: false } }
        }
        SE::Variable(SymbolicVariable { entry: Entry::Preprocessed { offset }, index, .. }) => c(pp.get((r + *offset) % pp.height(), *index)),
        SE::Variable(_) => if pi_known { c(F::one()) } else { Dual { v: F::zero(), dv: F::zero(), tv: true, td: false } },
        SE::IsFirstRow => c(F::zero()),
        SE::IsLastRow | SE::IsTransition => c(F::one()),
        SE::Constant(k) => c(*k),
        SE::Add { x, y, .. } => { let (a, b) = (eval_at(x, target, tval, pi_known, pp, r, memo), eval_at(y, target, tval, pi_known, pp, r, memo));
            Dual { v: a.v + b.v, dv: a.dv + b.dv, tv: a.tv || b.tv, td: a.td || b.td } }
        SE::Sub { x, y, .. } => { let (a, b) = (eval_at(x, target, tval, pi_known, pp, r, memo), eval_at(y, target, tval, pi_known, pp, r, memo));
            Dual { v: a.v - b.v, dv: a.dv - b.dv, tv: a.tv || b.tv, td: a.td || b.td } }
        SE::Mul { x, y, .. } => { let (a, b) = (eval_at(x, target, tval, pi_known, pp, r, memo), eval_at(y, target, tval, pi_known, pp, r, memo));
            let dep = |z: &Dual| z.dv != F::zero() || z.td;
            Dual { v: a.v * b.v, dv: a.v * b.dv + a.dv * b.v, tv: a.tv || b.tv,
                   td: a.td || b.td || (a.tv && dep(&b)) || (b.tv && dep(&a)) } }
        SE::Neg { x, .. } => { let a = eval_at(x, target, tval, pi_known, pp, r, memo); Dual { v: -a.v, dv: -a.dv, tv: a.tv, td: a.td } }
    };
    memo.insert(key, d);
    d
}

fn pin_strength(e: &SE<F>, col: usize, off: usize, pi_known: bool, pp: &p3_matrix::dense::RowMajorMatrix<F>, r: usize) -> Option<bool> {
    use p3_field::AbstractField as _;
    let two = F::one() + F::one();
    let d2 = eval_at(e, (col, off), two, pi_known, pp, r, &mut std::collections::HashMap::new());
    if d2.dv == F::zero() || d2.td { return None; }
    let d3 = eval_at(e, (col, off), two + F::one(), pi_known, pp, r, &mut std::collections::HashMap::new());
    Some(d3.dv == d2.dv)
}

fn mentions_next(e: &SE<F>, col: usize) -> bool {
    fn walk(e: &SE<F>, col: usize, seen: &mut HashSet<*const SE<F>>) -> bool {
        match e {
            SE::Variable(SymbolicVariable { entry: Entry::Main { offset: 1 }, index, .. }) => *index == col,
            SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
                (seen.insert(Rc::as_ptr(x)) && walk(x, col, seen)) || (seen.insert(Rc::as_ptr(y)) && walk(y, col, seen))
            }
            SE::Neg { x, .. } => seen.insert(Rc::as_ptr(x)) && walk(x, col, seen),
            _ => false,
        }
    }
    walk(e, col, &mut HashSet::new())
}

fn local_cols(e: &SE<F>) -> BTreeSet<usize> {
    fn walk(e: &SE<F>, seen: &mut HashSet<*const SE<F>>, set: &mut BTreeSet<usize>) {
        match e {
            SE::Variable(SymbolicVariable { entry: Entry::Main { offset: 0 }, index, .. }) => { set.insert(*index); }
            SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
                if seen.insert(Rc::as_ptr(x)) { walk(x, seen, set); }
                if seen.insert(Rc::as_ptr(y)) { walk(y, seen, set); }
            }
            SE::Neg { x, .. } => { if seen.insert(Rc::as_ptr(x)) { walk(x, seen, set); } }
            _ => {}
        }
    }
    let mut set = BTreeSet::new();
    walk(e, &mut HashSet::new(), &mut set);
    set
}

struct Reach { col: usize, lost: Vec<usize>, bound: bool, held: bool, read: bool, origin_free: bool }
fn covers(reaching: Option<bool>, lost_affine: bool) -> bool { matches!(reaching, Some(k) if k || !lost_affine) }
fn last_row_reach(cons: &[SE<F>], pp: &p3_matrix::dense::RowMajorMatrix<F>, real: Option<usize>) -> Vec<Reach> {
    let r = pp.height() - 1;
    let tagged: Vec<(&SE<F>, RowSel, BTreeSet<usize>)> = cons.iter().map(|e| (e, row_sel(e), local_cols(e))).collect();
    let mut all_cols = BTreeSet::new();
    for (_, _, s) in &tagged { all_cols.extend(s.iter().copied()); }
    let dbg: Option<usize> = std::env::var("REACH_COL").ok().and_then(|v| v.parse().ok());
    let mut out = Vec::new();
    for &col in &all_cols {
        if dbg == Some(col) {
            for (e, rs, s) in &tagged {
                if !s.contains(&col) && !mentions_next(e, col) { continue; }
                let t = fmt(e);
                eprintln!("    [{rs:?}] l-pin@r={:?} n-pin@r-1={:?} mentions_next={} :: {}", pin_strength(e, col, 0, true, pp, r), pin_strength(e, col, 1, false, pp, r - 1), mentions_next(e, col), &t[..t.len().min(160)]);
            }
        }
        let lost_k: Vec<(usize, bool)> = tagged.iter().enumerate().filter_map(|(i, (e, rs, s))| {
            if *rs != RowSel::Trans || !s.contains(&col) || mentions_next(e, col) { return None; }
            pin_strength(e, col, 0, true, pp, r).map(|k| (i, k))
        }).collect();
        let lost_affine = lost_k.iter().any(|(_, k)| *k);
        let lost: Vec<usize> = lost_k.iter().map(|(i, _)| *i).collect();
        let bound = tagged.iter().any(|(e, rs, s)| matches!(rs, RowSel::Last | RowSel::Every) && s.contains(&col) && covers(pin_strength(e, col, 0, false, pp, r), lost_affine));
        let held = tagged.iter().any(|(e, rs, _)| *rs == RowSel::Trans && covers(pin_strength(e, col, 1, false, pp, r - 1), lost_affine));
        let read = tagged.iter().any(|(e, rs, s)| matches!(rs, RowSel::Last | RowSel::Every) && s.contains(&col));
        let bound_val = tagged.iter().any(|(e, rs, s)| matches!(rs, RowSel::Last | RowSel::Every) && s.contains(&col) && matches!(pin_strength(e, col, 0, false, pp, r), Some(true)));
        let origin_free = match real {
            Some(real) if held && !bound_val && real < r => {
                let at_prev = tagged.iter().any(|(e, rs, _)| *rs == RowSel::Trans && matches!(pin_strength(e, col, 1, false, pp, real - 1), Some(true)));
                let at_origin = tagged.iter().any(|(e, rs, s)| matches!(rs, RowSel::Every | RowSel::Trans) && s.contains(&col) && !mentions_next(e, col) && matches!(pin_strength(e, col, 0, false, pp, real), Some(true)));
                !(at_prev || at_origin)
            }
            _ => false,
        };
        out.push(Reach { col, lost, bound, held, read, origin_free });
    }
    out
}

#[test]
fn last_row_reach_scan_block_tx24() {
    use specie_prover::air::block_tx24::{STXEW_COL, HASNEXT_COL, SFLRW_COL, PREVOUT_COL, STXSW_COL, ISACT_COL, INS_COL, IDXLO_W_COL, LWORD_COL};
    let c = Consts24::frozen();
    let shapes: [(&str, Vec<Op>); 2] = [
        ("padded", vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert]),
        ("exact-fill", vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert, Op::OutputInsert]),
    ];
    let name = |col: usize| -> &'static str {
        match col {
            x if x == STXEW_COL => "STXEW",
            x if x == HASNEXT_COL => "HASNEXT",
            x if x == SFLRW_COL => "SFLRW",
            x if x == PREVOUT_COL => "PREVOUT",
            x if x == STXSW_COL => "STXSW",
            x if x == DEL_COL => "DEL",
            x if x == SLKTX_COL => "SLKTX",
            x if x == SRGTX_COL => "SRGTX",
            x if x == STXLOCKW_COL => "STXLOCKW",
            x if x == PREVMAT_COL => "PREVMAT",
            x if x == ANYDEL_COL => "ANYDEL",
            x if x == PREVDEL_COL => "PREVDEL",
            x if x == SLASTOUT_COL => "SLASTOUT",
            x if x == SDIGFOLD_COL => "SDIGFOLD",
            x if x == SLO_SEG_COL => "SLO_SEG",
            x if x == SLOCKW_COL => "SLOCKW",
            x if x == SRELW_COL => "SRELW",
            x if x == SREGW_COL => "SREGW",
            x if x == SCB2_COL => "SCB2",
            x if x == NOUTL_COL => "NOUTL",
            x if x == NIN_COL => "NIN",
            x if x == NOUT_COL => "NOUT",
            x if x == TXIDX_COL => "TXIDX",
            x if x == ISACT_COL => "ISACT",
            x if x == INS_COL => "INS",
            x if x == IDXLO_W_COL => "IDXLO_W",
            x if x == IDXLO_W_COL + 1 => "IDXHI_W",
            _ => "?",
        }
    };
    let allow: std::collections::HashMap<(&str, usize), &str> = [
        (("padded", HASNEXT_COL), "INERT: read only via SLASTOUT = sdf_v1·OUT·(1−HASNEXT) and SFLR = OCM0·(PREVOUT ∨ HASNEXT); OUT = INS·(1−SCB−SREL) = 0 on the tail, OCM0 = sc0·OUT = 0"),
        (("padded", SLO_SEG_COL), "INERT (extra-constraint only): a forged SLO_SEG = 1 on the tail ADDS the MACC == TXMSG weld on held values (equal since the last real tx ended on its last output); it never removes a check"),
        (("padded", SLKTX_COL), "INERT: enters vsize and the fee family only under STXE, which the placement pin to 0 on the tail; slktx·srgtx == 0 and booleanity still hold"),
        (("padded", SRGTX_COL), "INERT: as SLKTX"),
        (("padded", IDXLO_W_COL), "INERT: the held placement-slot limb enters the op leaf (LPERM) whose DACC/BDACC folds are sc1-gated (off on the tail) and the smlast·SOPW weld (off)"),
        (("padded", IDXLO_W_COL + 1), "INERT: IDXHI_W, as IDXLO_W"),
    ].into_iter().chain((0..12).map(|i| (("padded", LWORD_COL + i), "INERT: the carried lock word is read only by its lock-segment pins `sc0·slock·(LWORD − INO)` and `next.smlast·slock·(LWIN − LWORD)` (slock = 0 on a padding row: the op partition with ISACT = 0) and by its own in-seg hold; it feeds no PI"))).collect();
    let mut open = Vec::new();
    let mut live: BTreeSet<(&str, usize)> = BTreeSet::new();
    for (shape, ops) in shapes {
        let air = BlockAir { c: c.clone(), depth: 2, segs: ops.len(), ops, economics: true, derive_emission: true, height: 0 };
        let pp = BaseAir::<F>::preprocessed_trace(&air).expect("preprocessed");
        let cons = get_symbolic_constraints::<F, _>(&air, pp.width(), 256);
        let r = pp.height() - 1;
        let smlast_last = pp.get(r, 3);
        let real = { let h = air.depth + 2; let n = air.segs * h; if n < pp.height() { Some(n) } else { None } };
        let rows = last_row_reach(&cons, &pp, real);
        let hits: Vec<&Reach> = rows.iter().filter(|x| (!x.lost.is_empty() && !x.bound && x.read) || (x.origin_free && x.read)).collect();
        let unread: Vec<usize> = rows.iter().filter(|x| !x.lost.is_empty() && !x.bound && !x.read).map(|x| x.col).collect();
        eprintln!("=== last-row reach scan [{shape}: {} rows, last-row smlast={smlast_last}]: {} hit(s), {} free-but-unread ===", pp.height(), hits.len(), unread.len());
        eprintln!("  free-but-unread: {:?}", unread.iter().map(|&c| format!("{c}:{}", name(c))).collect::<Vec<_>>());
        for x in &hits {
            let col = x.col;
            live.insert((shape, col));
            let why = allow.get(&(shape, col)).copied().unwrap_or("*** UNREVIEWED ***");
            eprintln!("  col {:>4} {:<9} held={} origin_free={} {}", col, name(col), x.held, x.origin_free, why);
            if std::env::var("REACH_VERBOSE").is_ok() {
                for &i in &x.lost { let t = fmt(&cons[i]); eprintln!("        lost pin: {}", &t[..t.len().min(220)]); }
            }
            if !allow.contains_key(&(shape, col)) { open.push((shape, col)); }
        }
    }
    let stale: Vec<_> = allow.keys().filter(|k| !live.contains(*k)).collect();
    assert!(stale.is_empty(), "last-row reach gate: allow-list entries that are no longer live hits (the pin landed — delete them): {:?}", stale);
    assert!(open.is_empty(), "last-row reach gate: {} (shape, column) hit(s) — a when_transition pin would bind the column on \
        that shape's last row but is excluded there, nothing else binds it, and a last-row/every-row gate reads it. \
        Classify (LAST-TWIN / OPEN+patch / INERT / COVERED) or pin it: {:?}", open.len(), open);
}

#[test]
fn last_row_reach_scan_component_airs() {
    use p3_matrix::dense::RowMajorMatrix;
    let c = Consts24::frozen();
    let dummy = |h: usize| RowMajorMatrix::new(vec![F::default(); h], 1);
    let mut all_hits: Vec<(&str, usize)> = Vec::new();
    let allow: std::collections::HashMap<(&str, usize), &str> = [
    ].into_iter().collect();
    macro_rules! scan {
        ($name:expr, $air:expr) => {{
            let air = $air;
            let pp = BaseAir::<F>::preprocessed_trace(&air).unwrap_or_else(|| dummy(8));
            let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
            let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
            let rows = last_row_reach(&cons, &pp, None);
            let hits: Vec<&Reach> = rows.iter().filter(|x| !x.lost.is_empty() && !x.bound && x.read).collect();
            let unread: Vec<usize> = rows.iter().filter(|x| !x.lost.is_empty() && !x.bound && !x.read).map(|x| x.col).collect();
            let lost_any = rows.iter().filter(|x| !x.lost.is_empty()).count();
            let trans = cons.iter().filter(|e| row_sel(e) == RowSel::Trans).count();
            eprintln!("=== last-row reach scan [{}]: {} cols, {} TRANS constraints, {} col(s) with a lost pin (covered/held), {} hit(s), free-but-unread {:?} ===", $name, rows.len(), trans, lost_any, hits.len(), unread);
            if std::env::var("REACH_VERBOSE").is_ok() {
                for x in rows.iter().filter(|x| !x.lost.is_empty() && (x.bound || !x.read)) {
                    eprintln!("  covered col {:>4} bound={} held={} read={}", x.col, x.bound, x.held, x.read);
                    for &i in &x.lost { let t = fmt(&cons[i]); eprintln!("        lost pin: {}", &t[..t.len().min(160)]); }
                }
            }
            for x in &hits {
                let why = allow.get(&($name, x.col)).copied().unwrap_or("*** UNREVIEWED ***");
                eprintln!("  col {:>4} held={} {}", x.col, x.held, why);
                if std::env::var("REACH_VERBOSE").is_ok() {
                    for &i in &x.lost { let t = fmt(&cons[i]); eprintln!("        lost pin: {}", &t[..t.len().min(220)]); }
                }
                all_hits.push(($name, x.col));
            }
        }};
    }
    scan!("ring24", Ring24Air::new(c.clone()));
    scan!("membership24", Membership24Air { c: c.clone() });
    scan!("mint_commitment24", MintCommitment24Air { c: c.clone() });
    scan!("registry_transition24", RegistryTransition24Air { c: c.clone() });
    scan!("multi_wots_batch24", MultiWotsBatchAir { c: c.clone(), n: 1 });
    scan!("chain_id_fold24", specie_prover::air::chain_id_fold24::ChainIdFold24Air { c: c.clone() });
    scan!("nonmem_order24", specie_prover::air::nonmem_order24::NonmemOrder24Air { c: c.clone() });
    scan!("balance_weld24", specie_prover::air::balance_weld24::BalanceWeld24Air);
    scan!("burn_attest", specie_prover::bridge_verify::BurnAttestAir { c: c.clone() });
    let open: Vec<_> = all_hits.iter().filter(|k| !allow.contains_key(*k)).collect();
    let stale: Vec<_> = allow.keys().filter(|k| !all_hits.contains(*k)).collect();
    assert!(stale.is_empty(), "last-row reach gate (components): stale allow entries {:?}", stale);
    assert!(open.is_empty(), "last-row reach gate (components): {} unreviewed hit(s) {:?} — a when_transition pin would bind the \
        column on the last row but is excluded there, nothing else binds it, and a last-row/every-row gate reads it", open.len(), open);
}

#[test]
fn wots_group_layout_matches_lean_model() {
    use p3_field::AbstractField as _;
    use specie_prover::air::block_wots24::BlockWotsAir;
    let c = Consts24::frozen();
    assert_eq!(specie_prover::air::block_tx24::PRE, 43, "the Lean lp column numbers 43..52 assume block PRE = 43");
    assert_eq!(specie_prover::wots_w24::CHAINS, 133, "GroupLayout's 0..132 assumes CHAINS = 133");
    assert_eq!(specie_prover::air::multi_wots_batch24::NMSG, 128, "SpongeLayout's 16 words assume NMSG = 128");
    assert_eq!(specie_prover::air::multi_wots_batch24::PER_WORD, 8, "WordLayout's 8 digits assume PER_WORD = 8");
    assert_eq!(specie_prover::air::multi_wots_batch24::LAST_CHAIN, 132, "PSLAST local");
    for n in [1usize, 2, 3, 5] {
        let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
        let air = BlockWotsAir {
            inner: BlockAir { c: c.clone(), depth: 2, segs: ops.len(), ops, economics: true, derive_emission: false, height: 0 },
            n_tx: n,
        };
        let pp = BaseAir::<F>::preprocessed_trace(&air).expect("preprocessed");
        let t = pp.height();
        for g in 0..n {
            let base = g * 256;
            assert!(base + 148 < t, "group {g} rows (n {n}, T {t})");
            assert_eq!(pp.get(base, 44), F::one(), "PSFIRST local 0 (g {g})");
            assert_eq!(pp.get(base, 45), F::zero(), "PSADV local 0 (g {g})");
            assert_eq!(pp.get(base + 132, 46), F::one(), "PSLAST local 132 (g {g})");
            for k in 1..=132usize {
                assert_eq!(pp.get(base + k, 44), F::zero(), "PSFIRST local {k} (g {g})");
            }
            for k in 1..132usize {
                assert_eq!(pp.get(base + k, 45), F::one(), "PSADV local {k} (g {g})");
            }
            for k in 0..=132usize {
                assert_eq!(pp.get(base + k, 43), F::new(k as u32), "PCHIDX local {k} (g {g})");
                let wt: u64 = if k < 128 { 1 } else { 4u64.pow((k - 128) as u32) };
                assert_eq!(pp.get(base + k, 51), F::new(wt as u32), "PTCOEF local {k} (g {g})");
            }
            for j in 0..16usize {
                let wb = base + 8 * j;
                assert_eq!(pp.get(wb, 48), F::one(), "PWSTART word {j} (g {g})");
                assert_eq!(pp.get(wb + 7, 52), F::one(), "PWEND word {j} (g {g})");
                for m in 0..7usize {
                    assert_eq!(pp.get(wb + m, 49), F::one(), "PWADV word {j} offset {m} (g {g})");
                }
                for m in 0..=7usize {
                    assert_eq!(pp.get(wb + m, 50), F::new(4u32.pow(m as u32)), "PWCOEF word {j} offset {m} (g {g})");
                }
            }
        }
    }
}

#[test]
fn preprocessed_layout_matches_lean_model() {
    use p3_field::AbstractField as _;
    let c = Consts24::frozen();
    let production: Vec<(usize, usize)> = specie_prover::state_machine::SIG_CLASSES.iter().map(|&c| (8 * c as usize - 1, 30)).collect();
    for (segs, depth) in [(3usize, 2usize), (4, 2), (5, 14), (7, 30)].into_iter().chain(production) {
        let ops: Vec<Op> = (0..segs).map(|i| if i == 0 { Op::CoinbaseInsert } else if i % 2 == 1 { Op::InputDelete } else { Op::OutputInsert }).collect();
        let air = BlockAir { c: c.clone(), depth, segs, ops, economics: true, derive_emission: true, height: 0 };
        let pp = BaseAir::<F>::preprocessed_trace(&air).expect("preprocessed");
        let h = depth + 2;
        let real = segs * h;
        assert_eq!(pp.height(), real.next_power_of_two(), "T = next_pow2(segs·h)");
        if depth == 30 && (segs + 1) % 8 == 0 {
            assert_eq!(pp.height(), real + 32, "a production class (segs = 8C − 1, h = 32) has exactly a 32-row padding tail: T = 256C");
            assert!(real < pp.height(), "hpad: segs·h < T on every production class");
        }
        for r in 0..pp.height() {
            let b = |x: bool| if x { F::one() } else { F::zero() };
            assert_eq!(pp.get(r, 0), b(r < real && r % h == 0), "SC0 row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 1), b(r < real && r % h == 1), "SC1 row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 2), b(r < real && 2 <= r % h), "SM row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 6), b(r < h), "SCB row {r} (segs {segs}, depth {depth})");
            let pw = |e: u32| F::from_canonical_u32(1u32 << e);
            assert_eq!(pp.get(r, 37), if r < real && 2 <= r % h && r % h < 18 { pw((r % h - 2) as u32) } else { F::zero() }, "PLO row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 38), if r < real && 18 <= r % h { pw((r % h - 18) as u32) } else { F::zero() }, "PHI row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 39), b(r < real && 2 <= r % h && r % h + 1 < h), "FMID row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 33), b(19 <= h && r < real && r % h == 2), "LEXP row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 40), b(5 <= h && r < real && r % h == 2), "row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 41), b(5 <= h && r < real && r % h == 3), "row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 42), b(5 <= h && r < real && r % h == 4), "row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 32), b(r == 1 && r < real), "SCBC1 row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 36), b(h <= r && r < 2 * h && r < real), "IS_SEG1 row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 34), b(19 <= h && r < real && 2 <= r % h && r % h < 18), "LFOLD row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 35), b(19 <= h && r < real && r % h == 18), "LCMP row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 3), b(r < real && r % h == h - 1), "SMLAST row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 7), b(r == 0), "SGEN row {r} (segs {segs}, depth {depth})");
            assert_eq!(pp.get(r, 8), b(r + 1 == real), "SFIN row {r} (segs {segs}, depth {depth})");
        }
        eprintln!("layout twin: segs {segs} depth {depth}: {} rows ({} real) match Layout", pp.height(), real);
    }
}

#[test]
fn batch_group_layout_matches_lean_model() {
    use p3_field::AbstractField as _;
    use specie_prover::air::block_wots24::BlockWotsAir;
    let c = Consts24::frozen();
    assert_eq!(specie_prover::air::block_tx24::PRE, 43, "the Lean lp column numbers (53 / 54 / 55 / 58 / 62) assume block PRE = 43");
    assert_eq!(specie_prover::xmss_w24::H, 16, "PA_LAST local = CHAINS + H − 1 = 148 assumes H = 16");
    for n in [1usize, 2, 3, 5, 128] {
        let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
        let air = BlockWotsAir {
            inner: BlockAir { c: c.clone(), depth: 2, segs: ops.len(), ops, economics: true, derive_emission: false, height: 0 },
            n_tx: n,
        };
        let pp = BaseAir::<F>::preprocessed_trace(&air).expect("preprocessed");
        let t = pp.height();
        assert!(n * 256 <= t, "BatchLayout.rows: n·256 ≤ T (n {n}, T {t})");
        let b = |x: bool| if x { F::one() } else { F::zero() };
        for r in 0..t {
            assert_eq!(pp.get(r, 53), b(r < n * 256 && r % 256 == 127), "PMSGDONE row {r} (n {n})");
            assert_eq!(pp.get(r, 58), b(r < n * 256 && r % 256 == 148), "PA_LAST row {r} (n {n})");
            assert_eq!(pp.get(r, 55), b(r < n * 256 && r % 256 != 255), "PGLINK row {r} (n {n})");
            assert_eq!(pp.get(r, 54), b(r == (n - 1) * 256 + 127), "PMSDBIND row {r} (n {n})");
            assert_eq!(pp.get(r, 62), b(r == (n - 1) * 256 + 148), "PA_RSDBIND row {r} (n {n})");
            let local = r % 256;
            let auth = r < n * 256 && 133 <= local && local <= 148;
            assert_eq!(pp.get(r, 56), b(auth), "PA_ROW row {r} (n {n})");
            assert_eq!(pp.get(r, 57), b(r < n * 256 && local == 133), "PA_FIRST row {r} (n {n})");
            assert_eq!(pp.get(r, 59), b(r < n * 256 && 133 <= local && local < 148), "PA_LINK row {r} (n {n})");
            assert_eq!(pp.get(r, 60), if auth { F::from_canonical_u32((local - 133) as u32) } else { F::zero() }, "PA_HT row {r} (n {n})");
            assert_eq!(pp.get(r, 61), b(r < n * 256 && local == 132), "PA_SEAM row {r} (n {n})");
        }
        eprintln!("batch layout twin: n {n}: {t} rows match BatchLayout + AuthLayout");
    }
}


#[derive(Clone, Copy)]
struct GDual { v: F, dv: F, tv: bool, td: bool }
fn eval_assign(e: &SE<F>, target: (usize, usize), tval: F, cell: &dyn Fn(usize, usize) -> Option<F>,
               pp: &p3_matrix::dense::RowMajorMatrix<F>, pis: &[F], pi_known: &dyn Fn(usize) -> bool, r: usize, memo: &mut std::collections::HashMap<*const SE<F>, GDual>) -> GDual {
    use p3_field::AbstractField as _;
    let key = e as *const SE<F>;
    if let Some(v) = memo.get(&key) { return *v; }
    let c = |v: F| GDual { v, dv: F::zero(), tv: false, td: false };
    let d = match e {
        SE::Variable(SymbolicVariable { entry: Entry::Main { offset }, index, .. }) => {
            if (*index, *offset) == target { GDual { v: tval, dv: F::one(), tv: false, td: false } }
            else { match cell(*index, *offset) { Some(v) => c(v), None => GDual { v: F::zero(), dv: F::zero(), tv: true, td: false } } }
        }
        SE::Variable(SymbolicVariable { entry: Entry::Preprocessed { offset }, index, .. }) => c(pp.get((r + *offset) % pp.height(), *index)),
        SE::Variable(SymbolicVariable { entry: Entry::Public, index, .. }) => { let v = pis.get(*index).copied().unwrap_or(F::zero()); if pi_known(*index) { c(v) } else { GDual { v, dv: F::zero(), tv: true, td: false } } },
        SE::Variable(_) => c(F::one()),
        SE::IsFirstRow => c(if r == 0 { F::one() } else { F::zero() }),
        SE::IsLastRow => c(if r + 1 == pp.height() { F::one() } else { F::zero() }),
        SE::IsTransition => c(if r + 1 < pp.height() { F::one() } else { F::zero() }),
        SE::Constant(k) => c(*k),
        SE::Add { x, y, .. } => { let (a, b) = (eval_assign(x, target, tval, cell, pp, pis, pi_known, r, memo), eval_assign(y, target, tval, cell, pp, pis, pi_known, r, memo));
            GDual { v: a.v + b.v, dv: a.dv + b.dv, tv: a.tv || b.tv, td: a.td || b.td } }
        SE::Sub { x, y, .. } => { let (a, b) = (eval_assign(x, target, tval, cell, pp, pis, pi_known, r, memo), eval_assign(y, target, tval, cell, pp, pis, pi_known, r, memo));
            GDual { v: a.v - b.v, dv: a.dv - b.dv, tv: a.tv || b.tv, td: a.td || b.td } }
        SE::Mul { x, y, .. } => { let (a, b) = (eval_assign(x, target, tval, cell, pp, pis, pi_known, r, memo), eval_assign(y, target, tval, cell, pp, pis, pi_known, r, memo));
            let dep = |z: &GDual| z.dv != F::zero() || z.td;
            GDual { v: a.v * b.v, dv: a.v * b.dv + a.dv * b.v, tv: a.tv || b.tv, td: a.td || b.td || (a.tv && dep(&b)) || (b.tv && dep(&a)) } }
        SE::Neg { x, .. } => { let a = eval_assign(x, target, tval, cell, pp, pis, pi_known, r, memo); GDual { v: -a.v, dv: -a.dv, tv: a.tv, td: a.td } }
    };
    memo.insert(key, d);
    d
}

fn mentions_public(e: &SE<F>) -> bool {
    fn walk(e: &SE<F>, seen: &mut HashSet<*const SE<F>>) -> bool {
        match e {
            SE::Variable(SymbolicVariable { entry: Entry::Public, .. }) => true,
            SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => (seen.insert(Rc::as_ptr(x)) && walk(x, seen)) || (seen.insert(Rc::as_ptr(y)) && walk(y, seen)),
            SE::Neg { x, .. } => seen.insert(Rc::as_ptr(x)) && walk(x, seen),
            _ => false,
        }
    }
    walk(e, &mut HashSet::new())
}

fn main_cells(e: &SE<F>) -> BTreeSet<(usize, usize)> {
    fn walk(e: &SE<F>, seen: &mut HashSet<*const SE<F>>, set: &mut BTreeSet<(usize, usize)>) {
        match e {
            SE::Variable(SymbolicVariable { entry: Entry::Main { offset }, index, .. }) => { set.insert((*index, *offset)); }
            SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
                if seen.insert(Rc::as_ptr(x)) { walk(x, seen, set); }
                if seen.insert(Rc::as_ptr(y)) { walk(y, seen, set); }
            }
            SE::Neg { x, .. } => { if seen.insert(Rc::as_ptr(x)) { walk(x, seen, set); } }
            _ => {}
        }
    }
    let mut set = BTreeSet::new();
    walk(e, &mut HashSet::new(), &mut set);
    set
}

struct GateInfo<'a> { e: &'a SE<F>, sel: RowSel, cells: BTreeSet<(usize, usize)>, small: bool }


fn perm_inputs(cons: &[SE<F>], base: usize) -> Vec<(usize, usize)> {
    use specie_prover::poseidon2_w24::{pbeg, PB2, W2};
    let first: BTreeSet<usize> = (0..W2).map(|i| base + pbeg(0, i)).collect();
    let mut inputs: BTreeSet<(usize, usize)> = BTreeSet::new();
    for e in cons {
        let cells = main_cells(e);
        if !cells.iter().any(|&(c, o)| o == 0 && first.contains(&c)) { continue; }
        for &(c, o) in &cells { if !(c >= base && c < base + PB2) { inputs.insert((c, o)); } }
    }
    inputs.into_iter().collect()
}

fn grounding_from(cons: &[SE<F>], trace: &p3_matrix::dense::RowMajorMatrix<F>, pp: &p3_matrix::dense::RowMajorMatrix<F>, pis: &[F],
                  start: usize, seed_prev_all: bool, pi_ok: &dyn Fn(usize) -> bool,
                  width: usize, bool_cols: &BTreeSet<usize>, perm_bases: &[usize], fixed: &dyn Fn(usize, usize) -> bool) -> Vec<BTreeSet<usize>> {
    use p3_field::AbstractField as _;
    use specie_prover::poseidon2_w24::PB2;
    let real = start;
    let t_rows = pp.height();
    let verbose = std::env::var("GROUNDING_VERBOSE").is_ok();
    let gates: Vec<GateInfo> = cons.iter().enumerate().map(|(i, e)| {
        let mut seen = HashSet::new(); let mut set = BTreeSet::new(); cols(e, &mut seen, &mut set);
        if verbose && (i % 250 == 0 || seen.len() >= 120) { eprintln!("    [grounding] setup gate {i}/{}: {} nodes, rss {} MB", cons.len(), seen.len(), rss_mb()); }
        GateInfo { e, sel: row_sel(e), cells: main_cells(e), small: seen.len() < 120 }
    }).collect();
    if verbose { eprintln!("    [grounding] setup: gate infos built, rss {} MB", rss_mb()); }
    let mut by_next: std::collections::HashMap<usize, Vec<usize>> = Default::default();
    let mut by_local: std::collections::HashMap<usize, Vec<usize>> = Default::default();
    for (i, g) in gates.iter().enumerate() {
        if !g.small { continue; }
        for &(c, off) in &g.cells { if off == 1 { by_next.entry(c).or_default().push(i); } else { by_local.entry(c).or_default().push(i); } }
    }
    let honest = |col: usize, row: usize| -> F { trace.values[(row % t_rows) * width + col] };
    let mut dependents: std::collections::HashMap<usize, BTreeSet<usize>> = Default::default();
    for g in gates.iter().filter(|g| g.small) {
        for &(a, _) in &g.cells { for &(b, _) in &g.cells { if a != b { dependents.entry(a).or_default().insert(b); } } }
    }
    if verbose { eprintln!("    [grounding] setup: dependents built, rss {} MB", rss_mb()); }
    let perm_in: std::collections::HashMap<usize, Vec<(usize, usize)>> = perm_bases.iter().map(|&b| (b, perm_inputs(cons, b))).collect();
    if verbose { eprintln!("    [grounding] setup: perm inputs built, rss {} MB", rss_mb()); }
    let mut known: Vec<BTreeSet<usize>> = vec![if seed_prev_all { (0..width).collect() } else { BTreeSet::new() }];
    for row in real..t_rows { known.push((0..width).filter(|&c| fixed(c, row)).collect()); }
    let mut memo: std::collections::HashMap<*const SE<F>, GDual> = std::collections::HashMap::with_capacity(4096);
    let dbg: Option<usize> = std::env::var("GROUNDING_DEBUG_COL").ok().and_then(|v| v.parse().ok());
    if std::env::var("GROUNDING_VERBOSE").is_ok() { eprintln!("    [grounding] setup done: {} gates, {} perm bases, rss {} MB", gates.len(), perm_bases.len(), rss_mb()); }
    for sweep in 0..6 {
        let mut changed = false;
        for row in real..t_rows {
            let t0 = std::time::Instant::now();
            let mut pops = 0usize;
            let mut cur: BTreeSet<usize> = known[row - real + 1].clone();
            let before_len = cur.len();
            let mut work: BTreeSet<usize> = by_next.keys().chain(by_local.keys()).copied().collect();
            loop {
                while let Some(col) = work.pop_first() {
                    pops += 1;
                    if (pops <= 40 || pops % 2000 == 0) && std::env::var("GROUNDING_VERBOSE").is_ok() {
                        eprintln!("    [grounding] sweep {sweep} row {row}: {pops} pops, cur {} grounded, work {} pending, {:.0}s, rss {} MB", cur.len(), work.len(), t0.elapsed().as_secs_f64(), rss_mb());
                    }
                    let prev = &known[row - real];
                    if cur.contains(&col) { continue; }
                    let mut cands: Vec<(usize, usize, usize)> = Vec::new();
                    if row > 0 { if let Some(v) = by_next.get(&col) { for &gi in v { if matches!(gates[gi].sel, RowSel::Trans | RowSel::Every) || (gates[gi].sel == RowSel::First && row == 1) { cands.push((gi, 1, row - 1)); } } } }
                    if let Some(v) = by_local.get(&col) { for &gi in v { if matches!(gates[gi].sel, RowSel::Every) || (gates[gi].sel == RowSel::Last && row + 1 == t_rows) || (gates[gi].sel == RowSel::First && row == 0) || (gates[gi].sel == RowSel::Trans && row + 1 < t_rows) { cands.push((gi, 0, row)); } } }
                    let next_known: Option<&BTreeSet<usize>> = known.get(row - real + 2);
                    let grounded_at = |c: usize, off: usize, er: usize| -> bool {
                        let rr = er + off;
                        if row > 0 && rr == row - 1 { prev.contains(&c) } else if rr == row { cur.contains(&c) } else if rr == row + 1 { next_known.map(|k| k.contains(&c)).unwrap_or(false) } else if rr < real { seed_prev_all } else { false }
                    };
                    let cands: Vec<(usize, usize, usize, Vec<(usize, usize)>)> = cands.into_iter().map(|(gi, off, er)| {
                        let ung: Vec<(usize, usize)> = gates[gi].cells.iter().copied().filter(|&(c, o)| !(c == col && o == off) && !grounded_at(c, o, er)).collect();
                        (gi, off, er, ung)
                    }).collect();
                    let is_dbg = dbg == Some(col);
                    if is_dbg { eprintln!("    grounding col {col} row {row} sweep {sweep}: {} candidate gate(s)", cands.len()); }
                    if std::env::var("GROUNDING_VERBOSE").is_ok() && (pops <= 40 || cands.len() > 64 || rss_mb() > 8192) {
                        eprintln!("    [grounding] col {col} row {row} pop {pops}: {} candidate gate(s) (ung sizes {:?}; gate nodes {:?}), rss {} MB", cands.len(),
                            cands.iter().map(|c| c.3.len()).take(8).collect::<Vec<_>>(),
                            cands.iter().map(|c| { let mut seen = HashSet::new(); let mut set = BTreeSet::new(); cols(gates[c.0].e, &mut seen, &mut set); seen.len() }).take(8).collect::<Vec<_>>(), rss_mb());
                    }
                    if cands.is_empty() { continue; }
                    let mut bools: Vec<(usize, usize)> = Vec::new();
                    for (gi, off, er, ung) in &cands { for &(c, o) in &gates[*gi].cells { if c == col && o == *off { continue; } if ung.contains(&(c, o)) { continue; } if bool_cols.contains(&c) && !bools.contains(&(c, er + o)) { bools.push((c, er + o)); } } }
                    let nb = bools.len();
                    let masks: Vec<u64> = if nb <= 5 { (0..(1u64 << nb)).collect() } else { let mut v = Vec::new(); let mut x: u64 = 0x2545F4914F6CDD1D ^ (col as u64); for _ in 0..32 { x ^= x << 13; x ^= x >> 7; x ^= x << 17; v.push(x); } v.push(0); v.push(u64::MAX); v };
                    let mut pinned_all = true;
                    for mask in masks {
                        let assign = |c: usize, ar: usize| -> Option<F> {
                            if let Some(k) = bools.iter().position(|&b| b == (c, ar)) { return Some(if (mask >> (k % 64)) & 1 == 1 { F::one() } else { F::zero() }); }
                            Some(honest(c, ar))
                        };
                        let mut some = false;
                        for (gi, off, er, ung) in &cands {
                            let (gi, off, er) = (*gi, *off, *er);
                            let mut ok = true;
                            for sample in 0..2u64 {
                                let seedv = 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(sample + 1) ^ (col as u64).wrapping_mul(0x1234_5678_9ABC_DEF1);
                                let cell = |c: usize, o: usize| -> Option<F> {
                                    if (c, o) == (col, off) { Some(F::from_canonical_u32(2 + sample as u32)) }
                                    else if ung.contains(&(c, o)) { Some(F::from_canonical_u32((seedv.wrapping_mul(c as u64 * 31 + o as u64 + 3) >> 17) as u32 & 0x3FFF_FFFF)) }
                                    else { assign(c, er + o) }
                                };
                                for &(uc, uo) in ung { memo.clear(); let du = eval_assign(gates[gi].e, (uc, uo), F::one() + F::one(), &cell, pp, pis, pi_ok, er, &mut memo); if du.dv != F::zero() { ok = false; break; } }
                                if !ok { break; }
                                memo.clear();
                                let d = eval_assign(gates[gi].e, (col, off), F::one() + F::one(), &cell, pp, pis, pi_ok, er, &mut memo);
                                memo.clear();
                                let d3 = eval_assign(gates[gi].e, (col, off), F::one() + F::one() + F::one(), &cell, pp, pis, pi_ok, er, &mut memo);
                                if !(d.dv != F::zero() && !d.td && !d.tv && d3.dv == d.dv) { ok = false; break; }
                            }
                            if ok { if is_dbg { let t = fmt(gates[gi].e); eprintln!("      mask {mask:#b}: PINNED by off={off} row={er}: {}", &t[..t.len().min(140)]); } some = true; break; }
                        }
                        if !some { if is_dbg { eprintln!("      mask {mask:#b} over {bools:?}: NO gate pins"); } pinned_all = false; break; }
                    }
                    if pinned_all { cur.insert(col); if let Some(ds) = dependents.get(&col) { for &d in ds { if !cur.contains(&d) { work.insert(d); } } } }
                }
                for &base in perm_bases {
                    if cur.contains(&base) { continue; }
                    let ok = perm_in[&base].iter().all(|&(c, o)| { let rr = row + o; if rr == row { cur.contains(&c) } else if row > 0 && rr == row - 1 { known[row - real].contains(&c) } else { false } });
                    if ok { for c in base..base + PB2 { cur.insert(c); if let Some(ds) = dependents.get(&c) { for &d in ds { if !cur.contains(&d) { work.insert(d); } } } } }
                }
                {
                    let prev = &known[row - real];
                    for g in gates.iter().filter(|g| g.small) {
                        let applicable = match g.sel { RowSel::Every => true, RowSel::Last => row + 1 == t_rows, RowSel::Trans => false, RowSel::First => row == 0 };
                        if !applicable || mentions_public(g.e) { continue; }
                        if g.cells.iter().any(|&(_, o)| o != 0) { continue; }
                        let ung: Vec<usize> = g.cells.iter().map(|&(c, _)| c).filter(|c| !cur.contains(c)).collect();
                        if ung.is_empty() || ung.len() > 6 || !ung.iter().all(|c| bool_cols.contains(c)) { continue; }
                        let mut sat: Vec<u32> = Vec::new();
                        for mask in 0..(1u32 << ung.len()) {
                            let cell = |c: usize, o: usize| -> Option<F> { if o == 0 { if let Some(k) = ung.iter().position(|&u| u == c) { return Some(if (mask >> k) & 1 == 1 { F::one() } else { F::zero() }); } Some(honest(c, row)) } else { Some(honest(c, row + 1)) } };
                            memo.clear();
                            let d = eval_assign(g.e, (usize::MAX, 0), F::zero(), &cell, pp, pis, pi_ok, row, &mut memo);
                            if d.v == F::zero() { sat.push(mask); if sat.len() > 1 { break; } }
                        }
                        if sat.len() == 1 { for &c in &ung { cur.insert(c); if let Some(ds) = dependents.get(&c) { for &d in ds { if !cur.contains(&d) { work.insert(d); } } } } }
                    }
                    for g in gates.iter().filter(|g| g.small && g.sel == RowSel::Trans) {
                        if row == 0 || mentions_public(g.e) { continue; }
                        if g.cells.iter().any(|&(c, o)| o == 0 && !prev.contains(&c)) { continue; }
                        let ung: Vec<usize> = g.cells.iter().filter(|&&(_, o)| o == 1).map(|&(c, _)| c).filter(|c| !cur.contains(c)).collect();
                        if ung.is_empty() || ung.len() > 6 || !ung.iter().all(|c| bool_cols.contains(c)) { continue; }
                        let mut sat: Vec<u32> = Vec::new();
                        for mask in 0..(1u32 << ung.len()) {
                            let cell = |c: usize, o: usize| -> Option<F> { if o == 1 { if let Some(k) = ung.iter().position(|&u| u == c) { return Some(if (mask >> k) & 1 == 1 { F::one() } else { F::zero() }); } Some(honest(c, row)) } else { Some(honest(c, row - 1)) } };
                            memo.clear();
                            let d = eval_assign(g.e, (usize::MAX, 0), F::zero(), &cell, pp, pis, pi_ok, row - 1, &mut memo);
                            if d.v == F::zero() { sat.push(mask); if sat.len() > 1 { break; } }
                        }
                        if sat.len() == 1 { for &c in &ung { cur.insert(c); if let Some(ds) = dependents.get(&c) { for &d in ds { if !cur.contains(&d) { work.insert(d); } } } } }
                    }
                }
                if work.is_empty() { break; }
            }
            if std::env::var("GROUNDING_VERBOSE").is_ok() { eprintln!("  sweep {sweep} row {row}: {} grounded, {pops} worklist pops, {:.1}s", cur.len(), t0.elapsed().as_secs_f64()); }
            if cur.len() != before_len { changed = true; }
            known[row - real + 1] = cur;
        }
        if !changed { break; }
    }
    known
}

fn tail_grounding(cons: &[SE<F>], trace: &p3_matrix::dense::RowMajorMatrix<F>, pp: &p3_matrix::dense::RowMajorMatrix<F>, pis: &[F],
                  real: usize, width: usize, bool_cols: &BTreeSet<usize>, perm_bases: &[usize]) -> Vec<BTreeSet<usize>> {
    grounding_from(cons, trace, pp, pis, real, true, &|_| false, width, bool_cols, perm_bases, &|_, _| false)
}

#[test]
fn tail_grounding_scan_block_tx24() {
    use p3_field::AbstractField as _;
    use specie_prover::air::block_tx24::{self as block, Seg, WIDTH, PERM_BASES, STXEW_COL, SRELW_COL, ISACT_COL, HASNEXT_COL, SLO_SEG_COL, IDXLO_W_COL, INS_COL, BLOAD_COL};
    use specie_prover::hash::commitment_of_12;
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let w = |seed: u32| -> specie_prover::poseidon2_w24::Word12 { core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1))) };
    let c = Consts24::frozen();
    let depth: usize = std::env::var("TAIL_SCAN_DEPTH").ok().and_then(|v| v.parse().ok()).unwrap_or(14);
    let emission = 50u64; let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(0x74), salt: w(0x5A17_0002) },
    ];
    if std::env::var("TAIL_SCAN_FULL").is_ok() {
        segs.push(Seg { op: Op::InputDelete, amount: 2_000, owner: w(0x0DE2), salt: w(0x5A17_0003) });
        segs.push(Seg { op: Op::OutputInsert, amount: 2_000 - rfee, owner: w(0x75), salt: w(0x5A17_0004) });
    }
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pp = BaseAir::<F>::preprocessed_trace(&air).expect("preprocessed");
    let real = segs.len() * (depth + 2);
    assert_eq!(pp.height(), real.next_power_of_two()); assert!(real < pp.height(), "the scan needs a padding tail");
    let cons = get_symbolic_constraints::<F, _>(&air, pp.width(), 256);
    let bool_cols: BTreeSet<usize> = {
        let mut s = BTreeSet::new();
        for e in &cons {
            if row_sel(e) != RowSel::Every { continue; }
            let cs = local_cols(e);
            if cs.len() != 1 { continue; }
            let col = *cs.iter().next().unwrap();
            if let Some(false) = pin_strength(e, col, 0, false, &pp, real) { s.insert(col); }
        }
        s
    };
    let run = |cons: &[SE<F>]| -> (usize, BTreeMap<usize, Vec<String>>) {
        let known = tail_grounding(cons, &trace, &pp, &pis, real, WIDTH, &bool_cols, PERM_BASES);
        let last = pp.height() - 1;
        let klast = &known[last - (real - 1)];
        let mut live: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        let mut rng: u64 = 0x9E37_79B9_7F4A_7C15;
        for e in cons {
            let sel = row_sel(e);
            if !matches!(sel, RowSel::Every | RowSel::Last) { continue; }
            { let mut seen = HashSet::new(); let mut set = BTreeSet::new(); cols(e, &mut seen, &mut set); if seen.len() >= 120 { continue; } }
            let cells = main_cells(e);
            if !mentions_public(e) { continue; }
            for &(col, off) in &cells {
                if off != 0 || klast.contains(&col) { continue; }
                let mut is_live = false;
                for _ in 0..3 {
                    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                    let seed = rng;
                    let cell = |c: usize, o: usize| -> Option<F> {
                        let rr = (last + o) % pp.height();
                        if o == 0 && klast.contains(&c) { Some(trace.values[rr * WIDTH + c]) }
                        else if o == 0 { Some(F::from_canonical_u32(((seed.wrapping_mul(c as u64 + 7)) >> 11) as u32 & 0x7FFF_FFFF)) }
                        else { Some(trace.values[rr * WIDTH + c]) }
                    };
                    let d = eval_assign(e, (col, 0), F::one() + F::one(), &cell, &pp, &pis, &|_| true, last, &mut Default::default());
                    if d.dv != F::zero() { is_live = true; break; }
                }
                if is_live { let t = fmt(e); live.entry(col).or_default().push(t[..t.len().min(140)].to_string()); }
            }
        }
        (klast.len(), live)
    };
    let (n_grounded, live) = run(&cons);
    let name = |col: usize| -> &'static str {
        match col {
            x if x == STXEW_COL => "STXEW", x if x == SRELW_COL => "SRELW", x if x == ISACT_COL => "ISACT",
            x if x == HASNEXT_COL => "HASNEXT", x if x == SLO_SEG_COL => "SLO_SEG", x if x == IDXLO_W_COL => "IDXLO_W",
            x if x == IDXLO_W_COL + 1 => "IDXHI_W", x if x == SLKTX_COL => "SLKTX", x if x == SRGTX_COL => "SRGTX",
            x if x == INS_COL => "INS", x if x == DEL_COL => "DEL", x if x == BLOAD_COL => "BLOAD", _ => "?",
        }
    };
    eprintln!("=== tail grounding scan [padded shape: real {real} of {} rows]: {n_grounded} cols grounded on the last row; {} ungrounded LIVE-read ===",
        pp.height(), live.len());
    let mut allow: std::collections::HashMap<usize, &str> = [
        (BLOAD_COL, "VALUE-DETERMINED BY INEQUALITIES (out of the scan's rules): BLOAD = BL_GE·NINACC + (1−BL_GE)·BL_Q with BLOAD − NINACC and BLOAD − BL_Q both non-negative 13-bit differences ⇒ BLOAD = max(NINACC, ⌈SEGACC/8⌉) (8·BL_Q + BL_R = SEGACC + 7, BL_R < 8) — unique once SEGACC/NINACC are grounded (they are: smlast advances at real−1 + holds). Executable: op_sequence_shape_soundness::occupancy_bload_matches_state_machine"),
        (specie_prover::air::block_tx24::DIGIN_COL + 8, "DETERMINED BY A GROUNDED MUX (out of the scan's rules): the network-id rule put the \
authenticated network limbs in W_0, so limb 8's gate now MENTIONS PI_NETWORK and the scan reports it. The \
gate is `DIGIN[8] = grst·pis[PI_NETWORK] + (1 − grst)·DIGACC[8]` and BOTH right-hand inputs are grounded on \
the tail — MEASURED: grst is grounded and ZERO on the last row, DIGACC+8 is grounded, and DIGIN+8 holds the \
same value as DIGACC+8 there. So a free tail value cannot reach the PI: the PI appears only under the grst \
factor, which is zero on the tail."),
        (specie_prover::air::block_tx24::DIGIN_COL + 9, "DETERMINED BY A GROUNDED MUX — the twin of limb 8 for the network's HIGH \
limb: same gate shape, same grounded inputs, same measured equality with DIGACC+9 on the last row."),
        (FD_COL_LO, "DETERMINED BY ONE-HOT × DISTINCTNESS (out of the scan's rules): the pair selectors \
are boolean and sum to one on EVERY row, and pins Σ sel_i·network_id_i to the authenticated \
PI_NETWORK limbs. The production network_ids are PAIRWISE DISTINCT (signing_domain::tests::\
network_ids_are_the_owner_designations; table_is_well_formed refuses a duplicate), so a one-hot vector whose \
weighted sum equals PI_NETWORK is UNIQUE — and a PI_NETWORK matching no entry is UNSATISFIABLE rather than \
free, which is the fail-closed direction. The constraints are ungated, so this holds on the padding tail \
exactly as on a real row. When a schedule gains an activation, pin WHICH entry within the selected \
row and their height windows partition the height axis. Executable: air::fork_domain_model::tests::\
the_derivation_depends_on_the_authenticated_network — a cross-network selection is rejected by alone, \
even on today's identical schedules."),
        (FD_COL_LO + 1, "DETERMINED BY ONE-HOT × DISTINCTNESS — see FD_COL_LO; the argument pins every \
selector of the one-hot vector, not only the first."),
        (FD_COL_LO + 2, "DETERMINED BY ONE-HOT × DISTINCTNESS — see FD_COL_LO."),
    ].into_iter().collect();
    {
        use specie_prover::air::block_tx24::{ERA2_TERM_COL, ERATS_COL, ERATB_COL};
        const TERMINAL_ERA: &str = "TERMINAL-ERA BLOCK: determined-or-inert on every row — the era one-hot's gates are UNGATED and pin it to a function of the height PI; ERATS/ERATB are term-gated (determined by the 2-limb borrow when term=1, in no active constraint when term=0). Consumers are the term-gated borrow and the stxe/sfin-gated bps/emission derivations, so no tail value reaches the exit surface. Tested AT the terminal era: sec_fee_soundness::the_terminal_era_slot_and_its_padding_tail_slack (liveness either side of 27*HALVING_INTERVAL, the slot read off the trace, and BOTH halves as padding-tail mutation controls: rejected when term=1, inert when term=0).";
        allow.insert(ERA2_TERM_COL, TERMINAL_ERA);
        for k in 0..32 { allow.insert(ERATS_COL + k, TERMINAL_ERA); }
        for k in 0..2 { allow.insert(ERATB_COL + k, TERMINAL_ERA); }
    }
    let mut open = Vec::new();
    for (col, gates) in &live {
        let why = allow.get(col).copied().unwrap_or("*** UNREVIEWED — ungrounded on the padding tail and LIVE-read by a PI-mentioning last-row/every-row gate ***");
        eprintln!("  col {:>4} {:<8} {}", col, name(*col), why);
        for g in gates.iter().take(3) { eprintln!("        read by: {g}"); }
        if !allow.contains_key(col) { open.push(*col); }
    }
    let stale: Vec<_> = allow.keys().filter(|k| !live.contains_key(*k)).collect();
    assert!(stale.is_empty(), "tail grounding gate: allow entries no longer live (delete them): {stale:?}");
    assert!(open.is_empty(), "tail grounding gate: {} column(s) ungrounded on the padding tail and live-read on the exit surface: {:?}", open.len(), open);
    let without = |needle: &str| -> Vec<SE<F>> {
        let is_match = |e: &SE<F>| { let mut seen = HashSet::new(); let mut set = BTreeSet::new(); cols(e, &mut seen, &mut set); seen.len() < 40 && fmt(e).contains(needle) };
        let v: Vec<SE<F>> = cons.iter().filter(|e| !is_match(e)).cloned().collect();
        assert!(v.len() == cons.len() - 1, "control: expected to drop exactly one gate matching {needle:?}, dropped {}", cons.len() - v.len());
        v
    };
    let (_, live57) = run(&without("lp[8] * n[2953]"));
    assert!(live57.contains_key(&SRELW_COL), "NEGATIVE CONTROL: with the padding-tail ISACT pin dropped, SREL must surface as a live ungrounded read of the occupancy weld; got {:?}", live57.keys().collect::<Vec<_>>());
    let (_, live54) = run(&without("LAST * ((1 - lp[3]) * l[2963])"));
    assert!(live54.contains_key(&STXEW_COL), "NEGATIVE CONTROL: with the last-row STXE pin dropped, STXE must surface; got {:?}", live54.keys().collect::<Vec<_>>());
    eprintln!("  negative controls: pin dropped ⇒ SREL surfaces ({} live); pin dropped ⇒ STXE surfaces ({} live)", live57.len(), live54.len());
}


#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PiClass { Input, Commitment, ConsensusValue, Unconsumed }
fn pi_class(i: usize) -> PiClass {
    use specie_prover::air::block_tx24::{PI_FEE, PI_MATURED, PI_HEIGHT, PI_BRIDGE_OP_DIGEST, PI_CCB1, PI_HAS2, PI_MCB1, PI_HAS2MAT, PI_PAYLOAD_LEN, PI_BLOCK_LOAD, PI_PARENT_BF};
    let n2 = 12;
    if i < n2 { PiClass::Input }
    else if i < 2 * n2 { PiClass::Commitment }
    else if i < 2 * n2 + 2 { PiClass::ConsensusValue }
    else if i < 3 * n2 + 2 { PiClass::Unconsumed }
    else if i < 3 * n2 + 6 { PiClass::ConsensusValue }
    else if i < 4 * n2 + 6 { PiClass::Unconsumed }
    else if i < 5 * n2 + 6 { PiClass::Commitment }
    else if i < 6 * n2 + 6 { PiClass::Unconsumed }
    else if i < PI_FEE { PiClass::Commitment }
    else if i < PI_FEE + 4 { PiClass::Input }
    else if i < PI_MATURED { PiClass::Unconsumed }
    else if i < PI_HEIGHT { PiClass::Input }
    else if i < PI_BRIDGE_OP_DIGEST { PiClass::Input }
    else if i < PI_CCB1 { PiClass::Unconsumed }
    else if i < PI_HAS2 { PiClass::Unconsumed }
    else if i < PI_MCB1 { PiClass::ConsensusValue }
    else if i < PI_HAS2MAT { PiClass::Input }
    else if i < PI_PAYLOAD_LEN { PiClass::ConsensusValue }
    else if i < PI_BLOCK_LOAD { PiClass::ConsensusValue }
    else if i < PI_PARENT_BF { PiClass::ConsensusValue }
    else { PiClass::Input }
}
fn public_indices(e: &SE<F>) -> BTreeSet<usize> {
    fn walk(e: &SE<F>, seen: &mut HashSet<*const SE<F>>, set: &mut BTreeSet<usize>) {
        match e {
            SE::Variable(SymbolicVariable { entry: Entry::Public, index, .. }) => { set.insert(*index); }
            SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
                if seen.insert(Rc::as_ptr(x)) { walk(x, seen, set); }
                if seen.insert(Rc::as_ptr(y)) { walk(y, seen, set); }
            }
            SE::Neg { x, .. } => { if seen.insert(Rc::as_ptr(x)) { walk(x, seen, set); } }
            _ => {}
        }
    }
    let mut set = BTreeSet::new();
    walk(e, &mut HashSet::new(), &mut set);
    set
}

fn representative_rows(pp: &p3_matrix::dense::RowMajorMatrix<F>) -> Vec<usize> {
    use p3_matrix::Matrix as _;
    let mut seen: HashSet<Vec<u32>> = HashSet::new();
    let mut out = Vec::new();
    let h = pp.height();
    for r in 0..h {
        let mut key: Vec<u32> = pp.row_slice(r).iter().map(|x| p3_field::PrimeField32::as_canonical_u32(x)).collect();
        key.extend(pp.row_slice((r + 1) % h).iter().map(|x| p3_field::PrimeField32::as_canonical_u32(x)));
        key.push(if r + 1 == h { 1 } else { 0 });
        if seen.insert(key) { out.push(r); }
    }
    out
}
fn derived_cols<'a>(cons: &'a [SE<F>], pp: &p3_matrix::dense::RowMajorMatrix<F>, pis: &[F], bools: &BTreeSet<usize>) -> std::collections::HashMap<usize, &'a SE<F>> {
    use p3_field::AbstractField as _;
    let reps = representative_rows(pp);
    let mut out: std::collections::HashMap<usize, &'a SE<F>> = Default::default();
    let mut memo = std::collections::HashMap::new();
    loop {
        let before = out.len();
        for e in cons {
            if row_sel(e) != RowSel::Every { continue; }
            let cells = main_cells(e);
            if cells.iter().any(|&(_, o)| o != 0) || cells.len() > 7 || !public_indices(e).is_empty() { continue; }
            let free: Vec<usize> = cells.iter().map(|&(c, _)| c).filter(|c| !bools.contains(c) && !out.contains_key(c)).collect();
            if free.len() != 1 { continue; }
            let x = free[0];
            if out.contains_key(&x) { continue; }
            let mut ok = true; let mut live_rows = 0;
            for &r in &reps {
                let cell = |c: usize, _o: usize| -> Option<F> { if c == x { None } else { Some(F::zero()) } };
                memo.clear();
                let d0 = eval_assign(e, (x, 0), F::zero(), &cell, pp, pis, &|_| false, r, &mut memo);
                memo.clear();
                let d1 = eval_assign(e, (x, 0), F::one(), &cell, pp, pis, &|_| false, r, &mut memo);
                memo.clear();
                let d2 = eval_assign(e, (x, 0), F::one() + F::one(), &cell, pp, pis, &|_| false, r, &mut memo);
                let coef = d1.v - d0.v;
                if d0.td || d1.td { ok = false; break; }
                if coef == F::zero() { continue; }
                if coef != F::one() && coef != -F::one() { ok = false; break; }
                if d2.v - d1.v != coef { ok = false; break; }
                live_rows += 1;
            }
            if ok && live_rows > 0 { out.insert(x, e); }
        }
        if out.len() == before { break; }
    }
    out
}
fn inductive_bool_cols(cons: &[SE<F>], pp: &p3_matrix::dense::RowMajorMatrix<F>, pis: &[F], bools: &BTreeSet<usize>) -> BTreeSet<usize> {
    use p3_field::AbstractField as _;
    let mut out = bools.clone();
    let mut memo = std::collections::HashMap::new();
    let reps = representative_rows(pp);
    let cells_of: Vec<BTreeSet<(usize, usize)>> = cons.iter().map(|e| main_cells(e).into_iter().collect()).collect();
    let pi_free: Vec<bool> = cons.iter().map(|e| public_indices(e).is_empty()).collect();
    let first_pinned = |x: usize| -> bool {
        cons.iter().enumerate().any(|(gi, e)| {
            let cells = &cells_of[gi];
            if cells.len() != 1 || !cells.contains(&(x, 0)) { return false; }
            if !pi_free[gi] { return false; }
            let mut m2 = std::collections::HashMap::new();
            let d = eval_assign(e, (x, 0), F::one(), &|_, _| Some(F::zero()), pp, pis, &|_| false, 0, &mut m2);
            d.v != F::zero() && !d.tv
        })
    };
    let candidates: BTreeSet<usize> = cells_of.iter().flat_map(|cs| cs.iter().filter(|&&(_, o)| o == 1).map(|&(c, _)| c)).collect();
    loop {
        let before = out.len();
        'cands: for &x in &candidates {
            if out.contains(&x) || !first_pinned(x) { continue; }
            let readers: Vec<usize> = (0..cons.len()).filter(|&gi| cells_of[gi].contains(&(x, 1))).collect();
            if readers.is_empty() { continue; }
            for &gi in &readers {
                let e = &cons[gi];
                if !pi_free[gi] { continue 'cands; }
                let others: Vec<(usize, usize)> = cells_of[gi].iter().copied().filter(|&(c, o)| !(c == x && o == 1)).collect();
                if others.iter().any(|&(c, _)| !out.contains(&c) && c != x) || others.len() > 6 { continue 'cands; }
                for &r in reps.iter().filter(|&&r| r + 1 < pp.height()) {
                    for mask in 0..(1u32 << others.len()) {
                        let cell = |c: usize, o: usize| -> Option<F> { others.iter().position(|&b| b == (c, o)).map(|k| if (mask >> k) & 1 == 1 { F::one() } else { F::zero() }) };
                        memo.clear();
                        let d0 = eval_assign(e, (x, 1), F::zero(), &cell, pp, pis, &|_| false, r, &mut memo);
                        memo.clear();
                        let d1 = eval_assign(e, (x, 1), F::one(), &cell, pp, pis, &|_| false, r, &mut memo);
                        let coef = d1.v - d0.v;
                        if d0.tv || d0.td || d1.td { continue 'cands; }
                        if coef == F::zero() { if d0.v != F::zero() { continue 'cands; } continue; }
                        if coef != F::one() && coef != -F::one() { continue 'cands; }
                        let xv = -d0.v * coef;
                        if xv != F::zero() && xv != F::one() { continue 'cands; }
                    }
                }
            }
            out.insert(x);
        }
        if out.len() == before { break; }
    }
    out
}
fn derived_value(col: usize, row: usize, derived: &std::collections::HashMap<usize, &SE<F>>, bool_of: &dyn Fn(usize, usize) -> Option<F>,
                 pp: &p3_matrix::dense::RowMajorMatrix<F>, pis: &[F], depth: usize) -> Option<F> {
    use p3_field::AbstractField as _;
    if depth > 8 { return None; }
    let g = *derived.get(&col)?;
    let cell = |c: usize, o: usize| -> Option<F> {
        let rr = row + o;
        if c == col { return None; }
        if let Some(v) = bool_of(c, rr) { return Some(v); }
        if derived.contains_key(&c) { return derived_value(c, rr, derived, bool_of, pp, pis, depth + 1); }
        None
    };
    let mut memo = std::collections::HashMap::new();
    let d0 = eval_assign(g, (col, 0), F::zero(), &cell, pp, pis, &|_| false, row, &mut memo);
    memo.clear();
    let d1 = eval_assign(g, (col, 0), F::one(), &cell, pp, pis, &|_| false, row, &mut memo);
    let coef = d1.v - d0.v;
    if d0.tv || coef == F::zero() { return None; }
    Some(-d0.v * coef)
}

fn raw_witness_inventory(cons: &[SE<F>], trace: &p3_matrix::dense::RowMajorMatrix<F>, pp: &p3_matrix::dense::RowMajorMatrix<F>, pis: &[F],
                         width: usize, bool_cols: &BTreeSet<usize>, derived: &std::collections::HashMap<usize, &SE<F>>,
                         structure: &BTreeSet<usize>, real: usize) -> BTreeMap<(usize, usize), (u8, Vec<usize>)> {
    use p3_field::AbstractField as _;
    use specie_prover::poseidon2_w24::PB2;
    let t_rows = pp.height();
    let gates: Vec<GateInfo> = cons.iter().map(|e| {
        let mut seen = HashSet::new(); let mut set = BTreeSet::new(); cols(e, &mut seen, &mut set);
        GateInfo { e, sel: row_sel(e), cells: main_cells(e), small: seen.len() < 400 }
    }).collect();
    let pi_of: Vec<BTreeSet<usize>> = cons.iter().map(public_indices).collect();
    let decomp: Vec<Option<Vec<(usize, usize)>>> = {
        let mut memo = std::collections::HashMap::new();
        let reps = representative_rows(pp);
        gates.iter().enumerate().map(|(gi, g)| {
            if !g.small || !pi_of[gi].is_empty() { return None; }
            let bits: Vec<(usize, usize)> = g.cells.iter().copied().filter(|&(c, _)| bool_cols.contains(&c)).collect();
            let non: Vec<(usize, usize)> = g.cells.iter().copied().filter(|&(c, _)| !bool_cols.contains(&c)).collect();
            if bits.len() < 2 || non.is_empty() || non.len() > 2 { return None; }
            let zero = |_: usize, _: usize| -> Option<F> { Some(F::zero()) };
            for &r in &reps {
                let ok_sel = match g.sel { RowSel::Every => true, RowSel::Last => r + 1 == t_rows, RowSel::First => r == 0, RowSel::Trans => r + 1 < t_rows };
                if !ok_sel { continue; }
                let mut pows: BTreeSet<u32> = BTreeSet::new();
                let mut good = true;
                for &(c, o) in &bits {
                    memo.clear();
                    let d2 = eval_assign(g.e, (c, o), F::one() + F::one(), &zero, pp, pis, &|_| false, r, &mut memo);
                    memo.clear();
                    let d3 = eval_assign(g.e, (c, o), F::one() + F::one() + F::one(), &zero, pp, pis, &|_| false, r, &mut memo);
                    if d2.dv == F::zero() || d2.td || d3.dv != d2.dv { good = false; break; }
                    let v = p3_field::PrimeField32::as_canonical_u32(&d2.dv);
                    let v = if v.is_power_of_two() { v } else if (F::ORDER_U32 - v).is_power_of_two() { F::ORDER_U32 - v } else { good = false; break; };
                    if !pows.insert(v) { good = false; break; }
                }
                if good { return Some(non); }
            }
            None
        }).collect()
    };
    let mut by_next: std::collections::HashMap<usize, Vec<usize>> = Default::default();
    let mut by_local: std::collections::HashMap<usize, Vec<usize>> = Default::default();
    for (i, g) in gates.iter().enumerate() {
        if !g.small { continue; }
        for &(c, off) in &g.cells { if off == 1 { by_next.entry(c).or_default().push(i); } else { by_local.entry(c).or_default().push(i); } }
    }
    let honest = |col: usize, row: usize| -> F { trace.values[(row % t_rows) * width + col] };
    let mut memo: std::collections::HashMap<*const SE<F>, GDual> = std::collections::HashMap::with_capacity(4096);
    let pi_input = |i: usize| pi_class(i) == PiClass::Input;
    let perm_bases = specie_prover::air::block_tx24::PERM_BASES;
    let grounded = grounding_from(cons, trace, pp, pis, 0, false, &pi_input, width, bool_cols, perm_bases, &|c, r| r < real && structure.contains(&c));
    let is_grounded = |c: usize, r: usize| -> bool { grounded.get(r + 1).map(|k| k.contains(&c)).unwrap_or(false) || (r < real && structure.contains(&c)) };
    let perm_of = |c: usize| -> Option<usize> { perm_bases.iter().copied().find(|&b| c >= b && c < b + PB2) };
    let perm_in: std::collections::HashMap<usize, Vec<(usize, usize)>> = perm_bases.iter().map(|&b| (b, perm_inputs(cons, b))).collect();
    eprintln!("  [mem] inventory after grounding: {} MB", rss_mb());
    let mut raw: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut full_defs: std::collections::HashMap<(usize, usize), Vec<(usize, usize, usize, Vec<bool>, bool)>> = Default::default();
    let mut def_coefs: std::collections::HashMap<((usize, usize), usize, usize, usize), Vec<F>> = Default::default();
    let mut cell_regimes: std::collections::HashMap<(usize, usize), (Vec<(usize, usize)>, Vec<u64>)> = Default::default();
    let restrict: std::cell::RefCell<std::collections::HashMap<(usize, usize), (Vec<(usize, usize)>, Vec<u64>)>> = Default::default();
    let sym_pairs: std::cell::RefCell<Vec<Vec<(usize, usize)>>> = Default::default();
    let all_cols: BTreeSet<usize> = by_next.keys().chain(by_local.keys()).copied().collect();
    for r in 0..t_rows {
        for &col in &all_cols {
            if is_grounded(col, r) { continue; }
            raw.insert((col, r));
            if perm_of(col).is_some() { continue; }
            let mut cands: Vec<(usize, usize, usize)> = Vec::new();
            if r > 0 { if let Some(v) = by_next.get(&col) { for &gi in v { if matches!(gates[gi].sel, RowSel::Trans | RowSel::Every | RowSel::First) { cands.push((gi, 1, r - 1)); } } } }
            if let Some(v) = by_local.get(&col) { for &gi in v {
                let ok = match gates[gi].sel { RowSel::Every => true, RowSel::Last => r + 1 == t_rows, RowSel::First => r == 0, RowSel::Trans => r + 1 < t_rows };
                if ok { cands.push((gi, 0, r)); }
            } }
            let cands: Vec<(usize, usize, usize)> = cands.into_iter().filter(|&(gi, _, _)| pi_of[gi].iter().all(|&i| pi_input(i))).collect();
            let cands: Vec<(usize, usize, usize)> = cands.into_iter().filter(|&(gi, _, _)| !derived.iter().any(|(&x, &g)| x != col && std::ptr::eq(g, gates[gi].e))).collect();
            if cands.is_empty() { continue; }
            let mut bools: Vec<(usize, usize)> = Vec::new();
            for &(gi, off, er) in &cands { for &(c, o) in &gates[gi].cells {
                if c == col && o == off { continue; }
                let mut stack = vec![c]; let mut seen_d: BTreeSet<usize> = BTreeSet::new();
                while let Some(cc) = stack.pop() {
                    if bool_cols.contains(&cc) { if !is_grounded(cc, er + o) && !bools.contains(&(cc, er + o)) { bools.push((cc, er + o)); } }
                    else if let Some(g) = derived.get(&cc) { if seen_d.insert(cc) { for &(c2, _) in &main_cells(g) { if c2 != cc { stack.push(c2); } } } }
                }
            } }
            let nb = bools.len();
            let masks: Vec<u64> = if nb <= 5 { (0..(1u64 << nb)).collect() } else { let mut v = Vec::new(); let mut x: u64 = 0x2545F4914F6CDD1D ^ (col as u64 * 977 + r as u64); for _ in 0..24 { x ^= x << 13; x ^= x >> 7; x ^= x << 17; v.push(x); } v.push(0); v.push(u64::MAX); v };
            let mut per_gate: Vec<Vec<bool>> = vec![Vec::with_capacity(masks.len()); cands.len()];
            let mut coefs: Vec<Vec<F>> = vec![Vec::with_capacity(masks.len()); cands.len()];
            for mask in &masks {
                let mask = *mask;
                let bool_of = |c: usize, ar: usize| -> Option<F> {
                    if let Some(k) = bools.iter().position(|&b| b == (c, ar)) { return Some(if (mask >> (k % 64)) & 1 == 1 { F::one() } else { F::zero() }); }
                    if is_grounded(c, ar) { Some(honest(c, ar)) } else { None }
                };
                let assign = |c: usize, ar: usize| -> Option<F> {
                    if let Some(v) = bool_of(c, ar) { return Some(v); }
                    if derived.contains_key(&c) { return derived_value(c, ar, derived, &bool_of, pp, pis, 0); }
                    None
                };
                for (ci, &(gi, off, er)) in cands.iter().enumerate() {
                    let cell = |c: usize, o: usize| -> Option<F> { if (c, o) == (col, off) { Some(F::one() + F::one()) } else { assign(c, er + o) } };
                    memo.clear();
                    let d = eval_assign(gates[gi].e, (col, off), F::one() + F::one(), &cell, pp, pis, &pi_input, er, &mut memo);
                    memo.clear();
                    let d3 = eval_assign(gates[gi].e, (col, off), F::one() + F::one() + F::one(), &cell, pp, pis, &pi_input, er, &mut memo);
                    per_gate[ci].push(d.dv != F::zero() && !d.td && d3.dv == d.dv);
                    coefs[ci].push(d.dv);
                }
            }
            if std::env::var("INVENTORY_DEBUG_COL").ok().as_deref() == Some(&format!("{col}:{r}")) {
                for (ci, &(gi, off, er)) in cands.iter().enumerate() { eprintln!("    definer-test cell ({col},{r}) cand gate {gi} off {off} @row {er}: regimes {:?} bools {:?}", per_gate[ci], bools); }
            }
            for (ci, &(gi, off, er)) in cands.iter().enumerate() { if per_gate[ci].iter().any(|&b| b) {
                let total = per_gate[ci].iter().all(|&b| b) && coefs[ci].iter().all(|&v| v == coefs[ci][0]);
                full_defs.entry((col, r)).or_default().push((gi, off, er, per_gate[ci].clone(), total));
                def_coefs.insert(((col, r), gi, off, er), coefs[ci].clone());
            } }
            if full_defs.contains_key(&(col, r)) { cell_regimes.insert((col, r), (bools.clone(), masks.clone())); }
        }
    }
    let forced_of = |src: (usize, usize), sample: u64| -> Vec<((usize, usize), F)> {
        restrict.borrow().get(&src).filter(|(_, unc)| !unc.is_empty()).map(|(bools, unc)| { let m = unc[sample as usize % unc.len()]; bools.iter().enumerate().map(|(k, &b)| (b, if (m >> (k % 64)) & 1 == 1 { F::one() } else { F::zero() })).collect() }).unwrap_or_default()
    };
    let mut live_src = |gi: usize, er: usize, c: usize, o: usize, r: usize| -> bool {
        for sample in 0..12u64 {
            let seedv = 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(sample + 1) ^ (c as u64).wrapping_mul(0x1234_5678_9ABC_DEF1) ^ (r as u64);
            let forced = forced_of((c, er + o), sample);
            let bool_of = |cc: usize, rr: usize| -> Option<F> {
                if let Some((_, v)) = forced.iter().find(|(b, _)| *b == (cc, rr)) { return Some(*v); }
                if is_grounded(cc, rr) { Some(honest(cc, rr)) }
                else if bool_cols.contains(&cc) { Some(if (seedv >> (cc % 61)) & 1 == 1 { F::one() } else { F::zero() }) }
                else { None }
            };
            let src_bool = bool_cols.contains(&c) || derived.contains_key(&c);
            let cell = |cc: usize, oo: usize| -> Option<F> {
                let rr = er + oo;
                if let Some(v) = bool_of(cc, rr) { return Some(v); }
                if derived.contains_key(&cc) { if let Some(v) = derived_value(cc, rr, derived, &bool_of, pp, pis, 0) { return Some(v); } }
                if src_bool { return Some(honest(cc, rr)); }
                Some(F::from_canonical_u32((seedv.wrapping_mul(cc as u64 * 31 + oo as u64 + 3) >> 17) as u32 & 0x3FFF_FFFF))
            };
            memo.clear();
            let d = eval_assign(gates[gi].e, (c, o), F::one() + F::one(), &cell, pp, pis, &|_| true, er, &mut memo);
            if d.dv != F::zero() { return true; }
        }
        false
    };
    eprintln!("  [mem] inventory after definers: {} MB", rss_mb());
    let mut fwd: std::collections::HashMap<(usize, usize), Vec<(usize, usize)>> = Default::default();
    let mut placed: std::collections::HashSet<(usize, usize)> = Default::default();
    let mut free: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut chosen_gates: std::collections::HashSet<(usize, usize)> = Default::default();
    let ordered_cols: Vec<usize> = { let mut b: Vec<usize> = all_cols.iter().copied().filter(|c| bool_cols.contains(c)).collect(); let o: Vec<usize> = all_cols.iter().copied().filter(|c| !bool_cols.contains(c)).collect(); b.extend(o); b };
    let mut deps: std::collections::HashMap<(usize, usize), Vec<(usize, usize)>> = Default::default();
    for (&(col, r), defs) in &full_defs { for &(gi, off, er, _, _) in defs { for &(c, o) in &gates[gi].cells { if !(c == col && o == off) { deps.entry((c, er + o)).or_default().push((col, r)); } } } }
    for r in 0..t_rows { for &b in perm_bases { for &(ic, io) in &perm_in[&b] { let inp = (ic, r + io); for c in b..b + PB2 { deps.entry(inp).or_default().push((c, r)); } } } }
    {
        let row_cells: Vec<(usize, usize)> = (0..t_rows).flat_map(|r| ordered_cols.iter().map(move |&c| (c, r))).filter(|cell| raw.contains(cell)).collect();
        let mut unplaced: BTreeSet<usize> = (0..row_cells.len()).collect();
        let index_of: std::collections::HashMap<(usize, usize), usize> = row_cells.iter().enumerate().map(|(i, &c)| (c, i)).collect();
        let mut try_place = |cell: (usize, usize), partial: bool, placed: &std::collections::HashSet<(usize, usize)>, fwd: &mut std::collections::HashMap<(usize, usize), Vec<(usize, usize)>>, chosen_gates: &mut std::collections::HashSet<(usize, usize)>, free: &mut BTreeSet<(usize, usize)>| -> bool {
            let (col, rr) = cell;
            if let Some(b) = perm_of(col) {
                let inputs: Vec<(usize, usize)> = perm_in[&b].iter().map(|&(c, o)| (c, rr + o)).collect();
                if !inputs.iter().all(|&(c, r2)| is_grounded(c, r2) || placed.contains(&(c, r2))) { return false; }
                for &(c, r2) in &inputs { if !is_grounded(c, r2) { fwd.entry((c, r2)).or_default().push(cell); } }
                return true;
            }
            let is_bit_of = |gi: usize| -> bool { decomp[gi].is_some() && bool_cols.contains(&col) };
            let mut usable: Vec<(usize, usize, usize, Vec<bool>, bool)> = full_defs.get(&cell).map(|defs| defs.iter().filter(|&&(gi, off, er, _, _)| {
                if is_bit_of(gi) { decomp[gi].as_ref().unwrap().iter().all(|&(c, o)| is_grounded(c, er + o) || placed.contains(&(c, er + o))) }
                else { gates[gi].cells.iter().all(|&(c, o)| (c == col && o == off) || is_grounded(c, er + o) || placed.contains(&(c, er + o))) }
            }).cloned().collect()).unwrap_or_default();
            let n_masks = usable.first().map(|d| d.3.len()).unwrap_or(0);
            let sampled = cell_regimes.get(&cell).map(|(b, _)| b.len() > 5).unwrap_or(false);
            let covered_all = !usable.is_empty() && (0..n_masks).all(|k| usable.iter().any(|d| d.3.get(k).copied().unwrap_or(false)));
            let has_total = usable.iter().any(|d| d.4);
            let has_pair = !has_total && sampled && usable.iter().enumerate().any(|(a, da)| usable.iter().skip(a + 1).any(|db| {
                let (ca, cb) = (&def_coefs[&(cell, da.0, da.1, da.2)], &def_coefs[&(cell, db.0, db.1, db.2)]);
                ca.len() == cb.len() && !ca.is_empty() && { let s0 = ca[0] + cb[0]; s0 != F::zero() && ca.iter().zip(cb).all(|(&x, &y)| x + y == s0) }
            }));
            let determined = covered_all && (!sampled || has_total || has_pair);
            if !determined && !(partial && !usable.is_empty()) { return false; }
            let all_free_inputs = |gi: usize, off: usize, er: usize| -> bool {
                let ins: Vec<(usize, usize)> = gates[gi].cells.iter().filter(|&&(c, o)| !(c == col && o == off) && !is_grounded(c, er + o)).map(|&(c, o)| (c, er + o)).collect();
                !ins.is_empty() && ins.iter().all(|c| free.contains(c))
            };
            usable.sort_by_key(|&(gi, off, er, ref m, total)| (all_free_inputs(gi, off, er), !total, pi_of[gi].is_empty(), m.iter().filter(|&&b| !b).count(), gates[gi].cells.iter().filter(|&&(c, o)| !(c == col && o == off) && !is_grounded(c, er + o)).count()));
            let mut chosen: Vec<(usize, usize, usize)> = Vec::new();
            let mut covered = vec![false; n_masks];
            for d in usable { if covered.iter().all(|&b| b) { break; } let adds = d.3.iter().enumerate().any(|(k, &b)| b && !covered[k]); if adds { for (k, &b) in d.3.iter().enumerate() { if b { covered[k] = true; } } chosen.push((d.0, d.1, d.2)); } }
            if !determined {
                let (bools, masks) = cell_regimes[&cell].clone();
                let unc: Vec<u64> = masks.iter().enumerate().filter(|&(k, _)| !covered[k]).map(|(_, &m)| m).collect();
                restrict.borrow_mut().insert(cell, (bools, unc));
                free.insert(cell);
            }
            for (gi, off, er) in chosen {
                chosen_gates.insert((gi, er));
                let mut live_others: Vec<(usize, usize)> = Vec::new();
                let bit_def = is_bit_of(gi);
                for &(c, o) in &gates[gi].cells {
                    if (c == col && o == off) || is_grounded(c, er + o) { continue; }
                    if bit_def && bool_cols.contains(&c) { continue; }
                    if live_src(gi, er, c, o, rr) { fwd.entry((c, er + o)).or_default().push(cell); live_others.push((c, er + o)); }
                }
                let non_bool: Vec<(usize, usize)> = live_others.iter().copied().filter(|&(c, _)| !bool_cols.contains(&c) && !derived.contains_key(&c) && perm_of(c).is_none()).collect();
                if !non_bool.is_empty() && !bool_cols.contains(&col) && perm_of(col).is_none() { let mut g = non_bool; g.push(cell); sym_pairs.borrow_mut().push(g); }
            }
            true
        };
        let mut queue: std::collections::VecDeque<usize> = std::collections::VecDeque::new();
        for i in 0..row_cells.len() {
            let cell = row_cells[i];
            if !full_defs.contains_key(&cell) && perm_of(cell.0).is_none() { free.insert(cell); placed.insert(cell); unplaced.remove(&i); if let Some(ds) = deps.get(&cell) { for d in ds { if let Some(&j) = index_of.get(d) { queue.push_back(j); } } } }
        }
        for i in unplaced.iter().copied() { queue.push_back(i); }
        let has_usable = |cell: (usize, usize), placed: &std::collections::HashSet<(usize, usize)>| -> bool {
            let (col, rr) = cell;
            if let Some(b) = perm_of(col) { return perm_in[&b].iter().all(|&(c, o)| is_grounded(c, rr + o) || placed.contains(&(c, rr + o))); }
            full_defs.get(&cell).map(|defs| defs.iter().any(|&(gi, off, er, _, _)| {
                if decomp[gi].is_some() && bool_cols.contains(&col) { decomp[gi].as_ref().unwrap().iter().all(|&(c, o)| is_grounded(c, er + o) || placed.contains(&(c, er + o))) }
                else { gates[gi].cells.iter().all(|&(c, o)| (c == col && o == off) || is_grounded(c, er + o) || placed.contains(&(c, er + o))) }
            })).unwrap_or(false)
        };
        let has_total = |cell: &(usize, usize)| full_defs.get(cell).map(|d| d.iter().any(|x| x.4)).unwrap_or(false);
        let mut ready: BTreeSet<usize> = BTreeSet::new();
        loop {
            while let Some(i) = queue.pop_front() {
                if !unplaced.contains(&i) { continue; }
                let cell = row_cells[i];
                if try_place(cell, false, &placed, &mut fwd, &mut chosen_gates, &mut free) {
                    placed.insert(cell); unplaced.remove(&i); ready.remove(&i);
                    if let Some(ds) = deps.get(&cell) { for d in ds { if let Some(&j) = index_of.get(d) { if unplaced.contains(&j) { queue.push_back(j); } } } }
                } else if has_usable(cell, &placed) { ready.insert(i); }
            }
            if unplaced.is_empty() { break; }
            let pick = ready.iter().copied().find(|&i| !has_total(&row_cells[i]))
                .or_else(|| ready.iter().next().copied());
            let i = match pick {
                Some(i) => { let ok = try_place(row_cells[i], true, &placed, &mut fwd, &mut chosen_gates, &mut free); assert!(ok, "ready cell must place partially"); i }
                None => { let i = *unplaced.iter().next().unwrap(); free.insert(row_cells[i]); i }
            };
            let cell = row_cells[i];
            placed.insert(cell); unplaced.remove(&i); ready.remove(&i);
            if let Some(ds) = deps.get(&cell) { for d in ds { if let Some(&j) = index_of.get(d) { if unplaced.contains(&j) { queue.push_back(j); } } } }
        }
    }
    eprintln!("  [mem] inventory after free dims + DAG: {} MB", rss_mb());
    let mut cls: std::collections::HashMap<(usize, usize), BTreeSet<usize>> = Default::default();
    let bit = |k: PiClass| -> u8 { match k { PiClass::Input => 1, PiClass::Commitment => 2, PiClass::ConsensusValue => 4, PiClass::Unconsumed => 8 } };
    let mask_of = |set: &BTreeSet<usize>| -> u8 { set.iter().fold(0u8, |a, &i| a | bit(pi_class(i))) };
    let mut work: Vec<(usize, usize)> = Vec::new();
    for (gi, g) in gates.iter().enumerate() {
        if !g.small || pi_of[gi].is_empty() { continue; }
        for r in 0..t_rows {
            let ok = match g.sel { RowSel::Every => true, RowSel::Last => r + 1 == t_rows, RowSel::First => r == 0, RowSel::Trans => r + 1 < t_rows };
            if !ok { continue; }
            for &(c, o) in &g.cells {
                let mut live = false;
                for sample in 0..12u64 {
                    let seedv = 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(sample + 1) ^ (c as u64).wrapping_mul(0x1234_5678_9ABC_DEF1) ^ (r as u64);
                    let forced = forced_of((c, r + o), sample);
                    let bool_of = |cc: usize, rr: usize| -> Option<F> {
                        if let Some((_, v)) = forced.iter().find(|(b, _)| *b == (cc, rr)) { return Some(*v); }
                        if is_grounded(cc, rr) { Some(honest(cc, rr)) }
                        else if bool_cols.contains(&cc) { Some(if (seedv >> (cc % 61)) & 1 == 1 { F::one() } else { F::zero() }) }
                        else { None }
                    };
                    let src_bool = bool_cols.contains(&c) || derived.contains_key(&c);
                    let cell = |cc: usize, oo: usize| -> Option<F> {
                        let rr = r + oo;
                        if let Some(v) = bool_of(cc, rr) { return Some(v); }
                        if derived.contains_key(&cc) { if let Some(v) = derived_value(cc, rr, derived, &bool_of, pp, pis, 0) { return Some(v); } }
                        if src_bool { return Some(honest(cc, rr)); }
                        Some(F::from_canonical_u32((seedv.wrapping_mul(cc as u64 * 31 + oo as u64 + 3) >> 17) as u32 & 0x3FFF_FFFF))
                    };
                    memo.clear();
                    let d = eval_assign(g.e, (c, o), F::one() + F::one(), &cell, pp, pis, &|_| true, r, &mut memo);
                    if d.dv != F::zero() { live = true; break; }
                }
                if !live { continue; }
                let cell = (c, r + o); let e = cls.entry(cell).or_default(); let before = e.len(); e.extend(pi_of[gi].iter().copied()); if e.len() != before { work.push(cell); }
            }
        }
    }
    let mut back: std::collections::HashMap<(usize, usize), Vec<(usize, usize)>> = Default::default();
    for (src, dsts) in &fwd { for &d in dsts { back.entry(d).or_default().push(*src); } }
    let mut check_groups: Vec<Vec<(usize, usize)>> = Vec::new();
    {
        let mut pins_of_gate: std::collections::HashMap<(usize, usize), Vec<(usize, usize)>> = Default::default();
        for (&cell, defs) in &full_defs { for &(gi, _, er, _, _) in defs { if pi_of[gi].iter().all(|&i| pi_input(i)) && !chosen_gates.contains(&(gi, er)) { pins_of_gate.entry((gi, er)).or_default().push(cell); } } }
        for (_, cells) in pins_of_gate { if cells.len() >= 2 { check_groups.push(cells); } }
    }
    for g in sym_pairs.borrow().iter() { check_groups.push(g.clone()); }
    let mut cell_groups: std::collections::HashMap<(usize, usize), Vec<usize>> = Default::default();
    for (gidx, g) in check_groups.iter().enumerate() { for &c in g { cell_groups.entry(c).or_default().push(gidx); } }
    while let Some(cell) = work.pop() {
        let m = cls[&cell].clone();
        if let Some(srcs) = back.get(&cell) { for &s in srcs { let e = cls.entry(s).or_default(); let before = e.len(); e.extend(m.iter().copied()); if e.len() != before { work.push(s); } } }
        if let Some(gs) = cell_groups.get(&cell) { for &gidx in gs { for &other in &check_groups[gidx] { if other == cell { continue; } let e = cls.entry(other).or_default(); let before = e.len(); e.extend(m.iter().copied()); if e.len() != before { work.push(other); } } } }
    }
    if let Ok(spec) = std::env::var("INVENTORY_GATES") {
        for gi in spec.split(',').filter_map(|x| x.parse::<usize>().ok()) { let f = fmt(gates[gi].e); eprintln!("    gate {gi} [{:?}] small={} decomp={:?} cells={:?}: {}", gates[gi].sel, gates[gi].small, decomp[gi], gates[gi].cells, &f[..f.len().min(400)]); }
    }
    if let Ok(spec) = std::env::var("INVENTORY_COL_GATES") {
        let col: usize = spec.parse().unwrap();
        for (gi, g) in gates.iter().enumerate() {
            if !g.cells.iter().any(|&(c, _)| c == col) { continue; }
            let f = fmt(g.e);
            eprintln!("    col {col} gate {gi} [{:?}] small={} pis={:?} ncells={}: {}", g.sel, g.small, pi_of[gi], g.cells.len(), &f[..f.len().min(300)]);
        }
    }
    if let Ok(spec) = std::env::var("INVENTORY_DEBUG_PI") {
        let pi: usize = spec.parse().unwrap();
        for (gi, g) in gates.iter().enumerate() {
            if !g.small || !pi_of[gi].contains(&pi) { continue; }
            let f = fmt(g.e); eprintln!("    PI {pi} gate {gi} [{:?}] cells={:?}: {}", g.sel, g.cells, &f[..f.len().min(200)]);
            for r in 0..t_rows {
                let ok = match g.sel { RowSel::Every => true, RowSel::Last => r + 1 == t_rows, RowSel::First => r == 0, RowSel::Trans => r + 1 < t_rows };
                if !ok { continue; }
                for &(c, o) in &g.cells {
                    let cell = (c, r + o);
                    let seeded = cls.get(&cell).map(|s| s.contains(&pi)).unwrap_or(false);
                    let mut chain = vec![cell]; let mut cur = cell; let mut steps = 0;
                    while steps < 40 { steps += 1; match back.get(&cur).and_then(|v| v.first()) { Some(&p) => { chain.push(p); cur = p; } None => break } }
                    let end = *chain.last().unwrap();
                    eprintln!("      row {r} cell {cell:?} seeded={seeded} grounded={} free={} chain-end {end:?} (grounded={} free={} raw={} defs={}) len {}", is_grounded(cell.0, cell.1), free.contains(&cell), is_grounded(end.0, end.1), free.contains(&end), raw.contains(&end), full_defs.get(&end).map(|d| d.len()).unwrap_or(0), chain.len());
                }
            }
        }
    }
    if let Ok(spec) = std::env::var("INVENTORY_DEBUG_COL") {
        let parts: Vec<usize> = spec.split(':').filter_map(|x| x.parse().ok()).collect();
        if parts.len() == 2 {
            let start = (parts[0], parts[1]);
            eprintln!("    debug cell {start:?}: grounded={} free={} raw={} defs={:?}", is_grounded(start.0, start.1), free.contains(&start), raw.contains(&start),
                full_defs.get(&start).map(|d| d.iter().map(|(gi, off, er, m, t)| (*gi, *off, *er, m.iter().filter(|&&b| b).count(), m.len(), *t)).collect::<Vec<_>>()));
            if let Some(defs) = full_defs.get(&start) { for &(gi, off, er, _, _) in defs {
                let others: Vec<String> = gates[gi].cells.iter().filter(|&&(c, o)| !(c == start.0 && o == off)).map(|&(c, o)| format!("({c},{}){}", er + o, if is_grounded(c, er + o) { "G" } else if free.contains(&(c, er + o)) { "F" } else if placed.contains(&(c, er + o)) { "p" } else { "?" })).collect();
                eprintln!("      definer gate {gi} @row {er}: others {}", others.join(" "));
            } }
            if let Some(b) = perm_of(start.0) { let ins: Vec<String> = perm_in[&b].iter().map(|&(c, o)| format!("({c},{}){}", start.1 + o, if is_grounded(c, start.1 + o) { "G" } else if free.contains(&(c, start.1 + o)) { "F" } else if placed.contains(&(c, start.1 + o)) { "p" } else { "?" })).collect(); eprintln!("      perm block {b} inputs {}", ins.join(" ")); }
            let mut prev: std::collections::HashMap<(usize, usize), (usize, usize)> = Default::default();
            let mut q = std::collections::VecDeque::new(); q.push_back(start); prev.insert(start, start);
            let mut seeded_hits: Vec<(usize, usize)> = Vec::new();
            while let Some(c) = q.pop_front() {
                if let Some(ns) = fwd.get(&c) { for &n in ns { if !prev.contains_key(&n) { prev.insert(n, c); q.push_back(n); } } }
                if let Some(gs) = cell_groups.get(&c) { for &gidx in gs { for &o in &check_groups[gidx] { if !prev.contains_key(&o) { prev.insert(o, c); q.push_back(o); } } } }
            }
            let want_pi: Option<usize> = std::env::var("INVENTORY_DEBUG_TO_PI").ok().and_then(|v| v.parse().ok());
            for (gi, g) in gates.iter().enumerate() {
                if !g.small || pi_of[gi].is_empty() { continue; }
                if let Some(w) = want_pi { if !pi_of[gi].contains(&w) { continue; } }
                for r in 0..t_rows { for &(c, o) in &g.cells { let cell = (c, r + o); if prev.contains_key(&cell) && cls.get(&cell).map(|s| !s.is_empty()).unwrap_or(false) && !seeded_hits.contains(&cell) { seeded_hits.push(cell); } } }
            }
            eprintln!("      fwd[{start:?}] = {:?}; restrict = {:?}", fwd.get(&start).map(|v| v.len()), restrict.borrow().get(&start).map(|(b, u)| (b.clone(), u.len())));
            let dead: Vec<(usize, usize)> = prev.keys().filter(|c| !fwd.contains_key(c) && !cell_groups.contains_key(c)).copied().take(16).collect();
            eprintln!("      forward cone: {} cells; dead ends (no definition edge out, no check group): {:?}", prev.len(), dead);
            let all_pis: BTreeSet<usize> = seeded_hits.iter().flat_map(|h| cls[h].iter().copied()).collect();
            eprintln!("      reaches {} seeds; PIs {:?}", seeded_hits.len(), all_pis);
            let mut shown = 0;
            for hit in seeded_hits.iter().filter(|h| cls[h].iter().any(|&i| pi_class(i) == PiClass::Commitment)).chain(seeded_hits.iter().filter(|h| cls[h].iter().any(|&i| pi_class(i) == PiClass::ConsensusValue))).chain(seeded_hits.iter()) {
                shown += 1; if shown > 12 { break; }
                let mut path = vec![*hit]; let mut c = *hit; while prev[&c] != c { c = prev[&c]; path.push(c); } path.reverse();
                eprintln!("      → seed {hit:?} classes={:?} via {:?}", cls.get(hit).map(|s| s.iter().copied().collect::<Vec<_>>()), path);
            }
        }
    }
    if let Ok(spec) = std::env::var("INVENTORY_DEBUG_RANGE") {
        let parts: Vec<usize> = spec.split(':').filter_map(|x| x.parse().ok()).collect();
        if parts.len() == 3 {
            let mut line = String::new();
            for c in parts[0]..parts[1] { let m = cls.get(&(c, parts[2])).map(|s| mask_of(s)).unwrap_or(0); let tag = if is_grounded(c, parts[2]) { 'G' } else if free.contains(&(c, parts[2])) { 'F' } else if raw.contains(&(c, parts[2])) { 'd' } else { '.' }; line.push_str(&format!("{c}:{tag}{m:x} ")); }
            eprintln!("    range row {}: {line}", parts[2]);
        }
    }
    let mut out = BTreeMap::new();
    for &(c, r) in &free { let set = cls.get(&(c, r)).cloned().unwrap_or_default(); let m = mask_of(&set); out.insert((c, r), (m, set.into_iter().collect())); }
    out
}


const PI_FREEDOM_JUSTIFIED: &[(usize, usize, &str, &str)] = &[
];

#[test]
fn pi_absent_branch_freedom_scan_block_tx24() {
    use p3_field::AbstractField as _;
    use p3_matrix::dense::RowMajorMatrix;
    use specie_prover::air::block_tx24::{
        self as block, Seg, NUM_PIS, PI_BLOCK_LOAD, PI_FEE, PI_HAS2, PI_PARENT_BF, PI_PAYLOAD_LEN,
    };
    use specie_prover::poseidon2_w24::N2;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};

    let w = |seed: u32| -> specie_prover::poseidon2_w24::Word12 {
        core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1)))
    };
    let c = Consts24::frozen();
    let depth = 14usize;
    struct Shape { name: &'static str, air: BlockAir, trace: RowMajorMatrix<F>, pis: Vec<F>, consensus: bool }
    let build = |name: &'static str, mut segs: Vec<Seg>, active: Vec<bool>, ops: Vec<Op>, em: u64,
                 derive: bool, econ: bool, consensus: bool| -> Shape {
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        let (trace, r_old, r_new) = block::build_trace_msgs_min_active(&c, depth, em, &segs, &[], 0, &active);
        let pis = block::public_inputs_msgs_active(&c, &r_old, &r_new, em, &segs, &[], &active);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: econ, derive_emission: derive, height: 0 };
        Shape { name, air, trace, pis, consensus }
    };
    let ops_of = |segs: &[Seg]| -> Vec<Op> { segs.iter().map(|s| s.op).collect() };
    let cb = Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: w(1), salt: block::standalone_cb_salt(&c, 0) };
    let a_in = 500_000u64;
    let a_out = a_in - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));

    let mut shapes: Vec<Shape> = Vec::new();
    { let g = vec![cb.clone()]; let o = ops_of(&g); shapes.push(build("cb_only", g, vec![true], o, EMISSION_INITIAL, true, true, true)); }
    { let g = vec![cb.clone(),
        Seg { op: Op::InputDelete, amount: a_in, owner: w(0x12), salt: w(0x13) },
        Seg { op: Op::OutputInsert, amount: a_out, owner: w(0x14), salt: w(0x15) }];
      let o = ops_of(&g); shapes.push(build("cb_spend", g, vec![true, true, true], o, EMISSION_INITIAL, true, true, true)); }
    { let g = vec![cb.clone(),
        Seg { op: Op::InputDelete, amount: 0, owner: w(0x7), salt: w(0x8) },
        Seg { op: Op::OutputInsert, amount: 0, owner: w(0x9), salt: w(0xA) }];
      let o = ops_of(&g); shapes.push(build("cb_inactive_del", g, vec![true, false, false], o, EMISSION_INITIAL, true, true, true)); }
    { let g = vec![
        Seg { op: Op::CoinbaseInsert, amount: 40_000_000, owner: w(0x21), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::CoinbaseInsert, amount: 10_000_000, owner: w(0x22), salt: block::standalone_cb_salt(&c, 1) }];
      let o: Vec<Op> = g.iter().enumerate()
        .map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op }).collect();
      shapes.push(build("two_output_cb", g, vec![true, true], o, EMISSION_INITIAL, true, true, true)); }
    { let g = vec![cb.clone(), Seg { op: Op::MaturedCoinbaseInsert, amount: 7_000, owner: w(0x31), salt: w(0x32) }];
      let o = ops_of(&g); shapes.push(build("one_matured", g, vec![true, true], o, EMISSION_INITIAL, true, true, true)); }
    { let g = vec![cb.clone(),
        Seg { op: Op::MaturedCoinbaseInsert, amount: 7_000, owner: w(0x31), salt: w(0x32) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 8_000, owner: w(0x41), salt: w(0x42) }];
      let o = ops_of(&g); shapes.push(build("two_matured", g, vec![true, true, true], o, EMISSION_INITIAL, true, true, true)); }
    { let g = vec![cb.clone()]; let o = ops_of(&g); shapes.push(build("cb_only_NOECON", g, vec![true], o, EMISSION_INITIAL, false, false, false)); }

    let holds = |sh: &Shape, pis: &Vec<F>, ctx: &str| -> bool {
        match common::constraint_outcome(&sh.air, &sh.trace, pis) {
            common::Outcome::Proves => true,
            common::Outcome::ConstraintRejected(_) => false,
            other => panic!(
                "shape `{}` PI census ({ctx}): {} — not a constraint verdict: {other:?}",
                sh.name, other.tag()
            ),
        }
    };
    for sh in &shapes {
        assert!(holds(sh, &sh.pis, "honest public inputs"), "shape `{}`: the honest public inputs must be accepted, else its verdict is vacuous", sh.name);
    }

    let mut free: Vec<(usize, &'static str)> = Vec::new();
    for sh in &shapes {
        for i in 0..NUM_PIS {
            let mut p = sh.pis.clone();
            p[i] += F::one();
            if holds(sh, &p, &format!("pi[{i}] + 1")) { free.push((i, sh.name)); }
        }
    }

    let undeclared: Vec<_> = free.iter()
        .filter(|(i, name)| shapes.iter().any(|s| s.name == *name && s.consensus)
            && !PI_FREEDOM_JUSTIFIED.iter().any(|(st, n, sh, _)| sh == name && *i >= *st && *i < st + n))
        .collect();
    assert!(undeclared.is_empty(),
        "UNDECLARED PI FREEDOM on a consensus shape — some admissible trace accepts two values for these PIs: \
         {undeclared:?}. Pin the absent branch (the `(1 − selector)·PI = 0` shape), or add a \
         PI_FREEDOM_JUSTIFIED row naming the consumers and why the freedom is harmless. `PiClass::Unconsumed` \
         is NOT an exemption.");
    for (st, n, shname, why) in PI_FREEDOM_JUSTIFIED {
        let still = (*st..st + n).any(|i| free.iter().any(|(j, s)| *j == i && s == shname));
        assert!(still, "STALE PI_FREEDOM_JUSTIFIED row: pi[{st}..{}] on `{shname}` is no longer free — delete it ({why})", st + n);
    }

    let mut expect: Vec<usize> = vec![2 * N2, 2 * N2 + 1];
    expect.extend(PI_FEE..PI_FEE + 4 + N2);
    expect.push(PI_HAS2);
    expect.extend([PI_PAYLOAD_LEN, PI_BLOCK_LOAD]);
    expect.extend(PI_PARENT_BF..PI_NETWORK);
    let mut got: Vec<usize> = free.iter().filter(|(_, n)| *n == "cb_only_NOECON").map(|(i, _)| *i).collect();
    got.sort_unstable(); expect.sort_unstable();
    assert_eq!(got, expect,
        "CONTROL BROKEN: with economics off the economics PI block must read as free. If this set shrank, this \
         gate can no longer detect a freedom and its clean verdict on the consensus shapes means nothing.");

    let n_consensus = shapes.iter().filter(|s| s.consensus).count();
    println!("PI freedom scan: {NUM_PIS} PIs x {n_consensus} consensus shapes — 0 undeclared freedoms; \
              control exposed {} economics PIs (sampled analysis: pinned HERE, not proven pinned everywhere)", got.len());
}

fn rss_mb() -> u64 {
    std::fs::read_to_string("/proc/self/status").ok()
        .and_then(|st| st.lines().find(|l| l.starts_with("VmRSS:")).and_then(|l| l.split_whitespace().nth(1).and_then(|k| k.parse::<u64>().ok())))
        .map(|kb| kb / 1024).unwrap_or(0)
}
#[derive(Clone, Copy, Debug)]
enum InventoryCase { Honest, PaddingPin, LastRowBackstop, LastRowPair, Diagnostic }

#[test]
fn raw_witness_influence_inventory_block_tx24() {
    if std::env::var("INVENTORY_A54_CONTROL_ONLY").is_ok() {
        run_inventory_case(InventoryCase::Diagnostic);
        return;
    }
    std::thread::scope(|scope| {
        for case in [InventoryCase::Honest, InventoryCase::PaddingPin,
                     InventoryCase::LastRowBackstop, InventoryCase::LastRowPair] {
            scope.spawn(move || {
                let started = std::time::Instant::now();
                run_inventory_case(case);
                eprintln!("inventory {case:?} passed in {:.2}s", started.elapsed().as_secs_f64());
            });
        }
    });
}

fn run_inventory_case(case: InventoryCase) {
    use specie_prover::air::block_tx24::{self as block, Seg, WIDTH, STXEW_COL, SRELW_COL, ISACT_COL, HASNEXT_COL, DEL_COL, INS_COL, MAT_COL, SLOCKW_COL, SREGW_COL, SCB2_COL, STXLOCKW_COL, SLKTX_COL, SRGTX_COL, NIN_COL, NOUT_COL, KC_COL, FEE_DERIV_COL_LO, FEE_DERIV_COL_HI, BL_WIT_LO, ARLO_COL, REL_WIT_LO, REL_WIT_HI};
    use specie_prover::hash::commitment_of_12;
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let w = |seed: u32| -> specie_prover::poseidon2_w24::Word12 { core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1))) };
    let c = Consts24::frozen();
    let depth: usize = std::env::var("INVENTORY_DEPTH").ok().and_then(|v| v.parse().ok()).unwrap_or(30);
    let emission = 50u64; let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(0x74), salt: w(0x5A17_0002) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pp = BaseAir::<F>::preprocessed_trace(&air).expect("preprocessed");
    let real = segs.len() * (depth + 2);
    let cons = get_symbolic_constraints::<F, _>(&air, pp.width(), 256);
    eprintln!("  [mem] after symbolic constraints ({} gates, {} rows): {} MB", cons.len(), pp.height(), rss_mb());
    let bool_cols: BTreeSet<usize> = {
        let mut s = BTreeSet::new();
        for e in &cons {
            if row_sel(e) != RowSel::Every { continue; }
            let cs = local_cols(e);
            if cs.len() != 1 { continue; }
            let col = *cs.iter().next().unwrap();
            if (0..pp.height()).any(|r| matches!(pin_strength(e, col, 0, false, &pp, r), Some(false))) { s.insert(col); }
        }
        s
    };
    let name = |col: usize| -> &'static str {
        match col {
            x if x == STXEW_COL => "STXEW", x if x == SRELW_COL => "SRELW", x if x == ISACT_COL => "ISACT", x if x == HASNEXT_COL => "HASNEXT",
            x if x == DEL_COL => "DEL", x if x == INS_COL => "INS", x if x == MAT_COL => "MAT", x if x == SLOCKW_COL => "SLOCKW", x if x == SREGW_COL => "SREGW",
            x if x == SCB2_COL => "SCB2", x if x == STXLOCKW_COL => "STXLOCKW", x if x == SLKTX_COL => "SLKTX", x if x == SRGTX_COL => "SRGTX",
            x if x == NIN_COL => "NIN", x if x == NOUT_COL => "NOUT", _ => "?",
        }
    };
    let n_pinned = bool_cols.len();
    let bool_cols = inductive_bool_cols(&cons, &pp, &pis, &bool_cols);
    let derived = derived_cols(&cons, &pp, &pis, &bool_cols);
    eprintln!("  [mem] after inductive bools + derived cols: {} MB", rss_mb());
    let structure: BTreeSet<usize> = [ISACT_COL, DEL_COL, INS_COL, MAT_COL, SLOCKW_COL, SREGW_COL, SRELW_COL, SCB2_COL].into_iter().collect();
    eprintln!("  regime variables: {} boolean columns ({} pinned + {} inductive), {} derived columns", bool_cols.len(), n_pinned, bool_cols.len() - n_pinned, derived.len());
    let run_with = |cons: &[SE<F>], structure: &BTreeSet<usize>| -> BTreeMap<usize, (u8, Vec<usize>, BTreeSet<usize>)> {
        let inv = raw_witness_inventory(cons, &trace, &pp, &pis, WIDTH, &bool_cols, &derived, structure, real);
        eprintln!("  [mem] after an inventory run: {} MB", rss_mb());
        let mut per_col: BTreeMap<usize, (u8, Vec<usize>, BTreeSet<usize>)> = BTreeMap::new();
        for (&(col, r), (m, pis_hit)) in &inv {
            let e = per_col.entry(col).or_insert((0, Vec::new(), BTreeSet::new()));
            e.0 |= m;
            if m & 4 != 0 && m & 2 == 0 { e.1.push(r); e.2.extend(pis_hit.iter().copied()); }
        }
        per_col
    };
    let run = |cons: &[SE<F>]| run_with(cons, &structure);
    if matches!(case, InventoryCase::Diagnostic) {
        let without2 = |a: &str, b: &str| -> Vec<SE<F>> {
            let is_match = |e: &SE<F>| { let mut seen = HashSet::new(); let mut set = BTreeSet::new(); cols(e, &mut seen, &mut set); seen.len() < 40 && { let f = fmt(e); f.contains(a) || f.contains(b) } };
            cons.iter().filter(|e| !is_match(e)).cloned().collect()
        };
        let inv54 = run(&without2("LAST * ((1 - lp[3]) * l[2963])", "l[2963] * ((1 - l[2959]) - l[2954])"));
        eprintln!("two-gate control alone: STXEW flagged rows = {:?}", inv54.get(&STXEW_COL).map(|v| v.1.clone()));
        return;
    }
    if matches!(case, InventoryCase::Honest) {
        let inv = run(&cons);
        let flagged: Vec<(usize, &(u8, Vec<usize>, BTreeSet<usize>))> = inv.iter().filter(|(_, (_, rows, _))| !rows.is_empty()).map(|(c, v)| (*c, v)).collect();
        eprintln!("=== raw-witness influence inventory [padded shape: real {real} of {} rows]: {} free column(s); {} flagged (a free cell influencing a consensus-value PI and no consumed commitment) ===", pp.height(), inv.len(), flagged.len());
        let h = depth + 2;
        let named = |n: &str| -> usize {
            specie_prover::air::block_tx24::COLUMNS.iter().find(|(k, _)| *k == n).map(|(_, v)| *v)
                .unwrap_or_else(|| panic!("block_tx24 COLUMNS has no {n}"))
        };
        let allow_range: Vec<(std::ops::Range<usize>, std::ops::Range<usize>, &str)> = vec![
            (named("RELR")..named("RELNC"), 0..usize::MAX, "release-fee division witnesses (a release segment's commit row): RELR, RELRD and RELC are the remainder, its complement and the carry of fee = ⌊rbps·gross / 10^4⌋. RELR + RELRD = 9999 with both 14-bit bounds the remainder to [0, 9999]; the two limb identities rbps·g_lo − 10^4·f_lo = r + 2^16·c and rbps·g_hi − 10^4·f_hi = −c do not wrap the field and sum to rbps·gross − 10^4·fee = r, so fee and remainder are the unique Euclidean pair for the bound gross, the carry follows from the high identity, and each is bit-decomposed. Nothing here is free once gross is fixed"),
            (FEE_DERIV_COL_LO..FEE_DERIV_COL_HI, 0..usize::MAX, "fee-derivation witnesses (tx-end rows): the remainder / borrow / carry decompositions of FEE = ⌊baseFee·vsize / VSIZE_REF⌋ are fixed by division uniqueness given PI_FEE and the derived vsize — Lean Extracted.FeeDeriv.fee_derived_protocol; mutation-proven (ci/mutants_block_tx24.py base-fee division rows)"),
            (ARLO_COL..ARLO_COL + 32, 0..usize::MAX, "amount range bits (a segment's commit row): the 16+16-bit decomposition of the amount limbs, unique given the limbs; the coinbase's limbs are bound by the emission weld (ACB == PI emission, fold-welded to the height-derived schedule) and every other segment's by conservation (AIN/AOUT) and the leaf commitment. A bit that disagrees with its limb is unsatisfiable, not a free dimension"),
            (STXLOCKW_COL..STXLOCKW_COL + 1, 0..usize::MAX, "STXLOCKW on a NON-OUTPUT segment's smlast row (a spurious v2 lock end, the index-field shape): the LKD fold advances by h2(LKD ‖ LKA) on every stxlock row and the last row welds LKD == LK2D, where LK2D folds only the lock segments' lock words. Chain argument, out of the affine rules: LKD(0) = LK2D(0) = 0, so the tx-side chain matches the lock-side chain only if each stxlock row is paired with a lock segment folding the same word — no lock segment (this block) ⇒ every stxlock = 0; a lock segment ⇒ the lock-word pin's predecessor + converse + broadcast pins bind it to a v2 signature. Executable: pq_w24_bridge_selector_pins::stxlock_on_v1_tx_is_unprovable (mutation row 'STXLOCK interior: LKD==LK2D weld only')"),
            (STXEW_COL..STXEW_COL + 1, 0..usize::MAX, "STXEW on a non-output smlast row = stxlock·(1−out) (the tx-end derivation): the STXLOCKW entry's chain argument"),
            (SLKTX_COL..SLKTX_COL + 1, 0..h, "SLKTX on the leading coinbase segment (no tx): read only by the vsize weld on the segment's smlast row under STXE = stxlock·(1−out) — reachable through the STXLOCKW entry's phantom lock end only (the chain argument above); an honest coinbase has no tx-end"),
            (SRGTX_COL..SRGTX_COL + 1, 0..h, "SRGTX on the leading coinbase segment: as SLKTX"),
            (specie_prover::air::block_tx24::CBK2_COL..specie_prover::air::block_tx24::CBK2_COL + 12, 0..usize::MAX, "coinbase carry CBK2 (sfin row), the WIDENED successor of the 5-bit carry above: the identity is a two-limb PAIR, `ΣACB_lo − em_lo − Σsec_lo − F_FEE·rel_lo == kc·2^16` and `ΣACB_hi − em_hi − Σsec_hi − F_FEE·rel_hi + kc == 0`, so the HI half DETERMINES kc = (em+Σsec+relfee)_hi − ΣACB_hi and the LO half then pins the values. The 12 bits cannot MOVE the reward, only fail one of the two halves. The RANGE is load-bearing, not decoration: the shifted encoding caps |kc| ≤ 2048, so |kc·2^16| ≤ 1.3e8 and every term stays far under p ⇒ the pair is integer-exact and ΣACB == emission + Σsec + F_FEE·release_count over Z, not merely mod p. Σsec's low limb is what sets the width — one SEC_LO per TRANSACTION, bounded by TOP_SIG_CLASS = 1024, so kc reaches about −1024 and 2048 is double the reachable range. Tested: sec_fee_soundness::{the_coinbase_takes_the_reward_once_however_it_is_split, many_transaction_block_has_a_representable_coinbase_carry, release_fee_is_paid_to_the_producer_and_cannot_be_overclaimed}"),
            (BL_WIT_LO..BL_WIT_LO + 4, 0..usize::MAX, "block-load witnesses (last row; the tail scan's BLOAD class): BL_R (3 bits) is the remainder of the Euclidean division seg_total + 7 = 8·Q + R, unique given the grounded SEGACC (R < 8 by its bits); BL_GE (the max-arm selector) is forced by the two non-negative 13-bit differences BLOAD − NINACC ≥ 0 and BLOAD − ⌈SEGACC/8⌉ ≥ 0 (a wrong arm ⇒ a negative difference ⇒ unrepresentable). Inequality-determined, out of the affine rules; executable: coinbase_maturation occupancy negatives + the wire-length cross-language KAT"),
            (REL_WIT_LO..REL_WIT_HI, 0..usize::MAX, "op-4 release range / cap / division / net-sum witnesses (a release segment's rows): every bit is booleanity-gated, and the block is uniquely determined on BOTH branches — forced to 0 off `sc0·srel`, and on-gate fixed by division uniqueness. `RELG` is bound before them (0 off `srel`, constant in segment, canonical 16-bit, gross ≤ MAX_RELEASE_AMOUNT) and its limbs are committed as the op-4 leaf's limbs 4-5, so `gross` is not free; `2·bps·gross == rel_fee·10^4 + R` with `R + RD == 9999` then forces `R ∈ [0,9999]`, the signed carry `c` and `rel_fee` exactly, the stated LHS ranges keeping both limb equalities integer-exact rather than merely mod p, and `RELNC` closes `net + rel_fee == gross`. A witness disagreeing with its division is unsatisfiable, not a free dimension. Executable: phase3a_bridge_k_scaling_air::{q2_release_rounding_pair_caps_and_off_gate_determinacy, q2_lock_minimum_boundary} — the rounding pair 21,249/21,250 shares a net and is separated only because limbs 4-5 commit the gross"),
        ];
        let allow = |col: usize, rows: &[usize]| -> Option<&'static str> { allow_range.iter().find(|(cr, rr, _)| cr.contains(&col) && rows.iter().all(|r| rr.contains(r))).map(|(_, _, w)| *w) };
        let mut open = Vec::new();
        for (col, (m, rows, pis_hit)) in &flagged {
            let why = allow(*col, rows).unwrap_or("*** UNREVIEWED ***");
            let cls_s = format!("{}{}{}{}", if m & 1 != 0 { "I" } else { "-" }, if m & 2 != 0 { "C" } else { "-" }, if m & 4 != 0 { "V" } else { "-" }, if m & 8 != 0 { "U" } else { "-" });
            let rows_s = if rows.len() > 6 { format!("{:?}… ({} rows)", &rows[..6], rows.len()) } else { format!("{rows:?}") };
            let vpis: Vec<usize> = pis_hit.iter().copied().filter(|&i| pi_class(i) == PiClass::ConsensusValue).collect();
            eprintln!("  col {:>4} {:<9} classes={cls_s} rows={rows_s} value-PIs={vpis:?} {}", col, name(*col), &why[..why.len().min(80)]);
            if allow(*col, rows).is_none() { open.push(*col); }
        }
        assert!(open.is_empty(), "raw-witness inventory: {} column(s) with a free cell influencing a consensus-value PI and no consumed commitment: {:?}", open.len(), open);
        return;
    }
    let without = |needle: &str| -> Vec<SE<F>> {
        let is_match = |e: &SE<F>| { let mut seen = HashSet::new(); let mut set = BTreeSet::new(); cols(e, &mut seen, &mut set); seen.len() < 40 && fmt(e).contains(needle) };
        let v: Vec<SE<F>> = cons.iter().filter(|e| !is_match(e)).cloned().collect();
        assert!(v.len() == cons.len() - 1, "control: expected to drop exactly one gate matching {needle:?}, dropped {}", cons.len() - v.len());
        v
    };
    let without2 = |a: &str, b: &str| -> Vec<SE<F>> {
            let is_match = |e: &SE<F>| { let mut seen = HashSet::new(); let mut set = BTreeSet::new(); cols(e, &mut seen, &mut set); seen.len() < 40 && { let f = fmt(e); f.contains(a) || f.contains(b) } };
        let v: Vec<SE<F>> = cons.iter().filter(|e| !is_match(e)).cloned().collect();
        assert!(v.len() == cons.len() - 2, "control: expected to drop exactly two gates matching {a:?} / {b:?}, dropped {}", cons.len() - v.len());
        v
    };
    match case {
        InventoryCase::PaddingPin => {
            let inv57 = run(&without("lp[8] * n[2953]"));
            let tail_sel: Vec<usize> = [ISACT_COL, INS_COL, DEL_COL, MAT_COL, SLOCKW_COL, SREGW_COL, SRELW_COL].into_iter().filter(|c| inv57.get(c).map(|v| v.1.iter().any(|&r| r >= real)).unwrap_or(false)).collect();
            assert!(!tail_sel.is_empty(), "NEGATIVE CONTROL: with the padding-tail ISACT pin dropped, the tail's op-class one-hot must be flagged on a padding row; flagged: {:?}", inv57.iter().filter(|(_, v)| !v.1.is_empty()).map(|(c, v)| (*c, v.1.clone())).collect::<Vec<_>>());
        }
        InventoryCase::LastRowBackstop => {
            let inv54_only = run(&without("LAST * ((1 - lp[3]) * l[2963])"));
            assert!(inv54_only.get(&STXEW_COL).map(|v| v.1.is_empty()).unwrap_or(true), "the class pin backstops dropping the last-row STXE pin alone must NOT re-expose STXE; got {:?}", inv54_only.get(&STXEW_COL).map(|v| (v.0, v.1.clone())));
        }
        InventoryCase::LastRowPair => {
            let inv54 = run(&without2("LAST * ((1 - lp[3]) * l[2963])", "l[2963] * ((1 - l[2959]) - l[2954])"));
            assert!(inv54.get(&STXEW_COL).map(|v| !v.1.is_empty()).unwrap_or(false), "NEGATIVE CONTROL : with the last-row STXE pin AND the tx-end class pin dropped, STXE must be flagged on the last row; got {:?}", inv54.get(&STXEW_COL).map(|v| (v.0, v.1.clone())));
        }
        InventoryCase::Honest | InventoryCase::Diagnostic => unreachable!(),
    }
}

#[test]
fn determinacy_scan_component_airs() {
    let c = Consts24::frozen();
    struct AirScan { name: &'static str, cands: Vec<usize>, allow: std::collections::HashMap<usize, &'static str>, waiver: Option<&'static str> }
    let mut scans = Vec::new();

    {
        let air = Ring24Air::new(c.clone());
        let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
        let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
        let allow = [(0usize, "SAFE-BY-WELD: ring merkle path bit — wrong bit ⇒ wrong ring root ⇒ fails")].into_iter().collect();
        scans.push(AirScan { name: "ring24", cands: free_selector_candidates(&cons), allow, waiver: None });
    }
    {
        let air = Membership24Air { c: c.clone() };
        let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
        let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
        let allow = [(0usize, "SAFE-BY-WELD: membership merkle path bit — wrong bit ⇒ wrong root ⇒ fails")].into_iter().collect();
        scans.push(AirScan { name: "membership24", cands: free_selector_candidates(&cons), allow, waiver: None });
    }
    {
        let air = MintCommitment24Air { c: c.clone() };
        let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
        let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
        scans.push(AirScan { name: "mint_commitment24", cands: free_selector_candidates(&cons), allow: Default::default(), waiver: None });
    }
    {
        let air = RegistryTransition24Air { c: c.clone() };
        let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
        let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
        let allow = [
            (0usize, "SAFE-BY-WELD: registry-transition ACTIVE row gate — the old_root→new_root weld pins the real rows"),
            (2usize, "SAFE-BY-WELD: registry splice/append merkle path bit — wrong bit ⇒ wrong new_root ⇒ fails"),
            (specie_prover::air::registry_transition24::POW_COL, "DETERMINED-BY-RECURRENCE: index accumulator 2^level — first-row POW==1 + next.POW==POW·(1+ACTIVE)"),
        ].into_iter().collect();
        scans.push(AirScan { name: "registry_transition24", cands: free_selector_candidates(&cons), allow, waiver: None });
    }
    {
        let air = MultiWotsBatchAir { c: c.clone(), n: 1 };
        let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
        let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
        let allow = [
            (657usize, "SAFE-BY-WELD: WOTS batch selector — the block weld owner_digest==ends_set pins it (src:50)"),
            (658usize, "SAFE-BY-WELD: WOTS batch selector — owner_digest==ends_set weld (src:50)"),
            (1802usize, "SAFE-BY-WELD: WOTS batch selector — owner_digest==ends_set weld (src:50)"),
        ].into_iter().collect();
        scans.push(AirScan { name: "multi_wots_batch24", cands: free_selector_candidates(&cons), allow, waiver: None });
    }
    {
        use specie_prover::air::chain_id_fold24::ChainIdFold24Air;
        let air = ChainIdFold24Air { c: c.clone() };
        let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
        let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
        scans.push(AirScan { name: "chain_id_fold24", cands: free_selector_candidates(&cons), allow: Default::default(), waiver: None });
    }
    {
        use specie_prover::air::nonmem_order24::NonmemOrder24Air;
        let air = NonmemOrder24Air { c: c.clone() };
        let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
        let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
        scans.push(AirScan { name: "nonmem_order24", cands: free_selector_candidates(&cons), allow: Default::default(),
            waiver: Some("word_cmp24 comparison bits — reconstruction-welded (Σ bits == welded leaf value); SAFE-BY-WELD class") });
    }
    {
        use specie_prover::air::balance_weld24::BalanceWeld24Air;
        let air = BalanceWeld24Air;
        let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
        let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
        scans.push(AirScan { name: "balance_weld24", cands: free_selector_candidates(&cons), allow: Default::default(), waiver: None });
    }
    {
        let air = specie_prover::bridge_verify::BurnAttestAir { c: c.clone() };
        let pw = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
        let cons = get_symbolic_constraints::<F, _>(&air, pw, 256);
        scans.push(AirScan { name: "burn_attest", cands: free_selector_candidates(&cons), allow: Default::default(), waiver: None });
    }

    let mut findings = Vec::new();
    for s in &scans {
        eprintln!("=== {}: {} free-selector candidate(s){} ===", s.name, s.cands.len(),
            s.waiver.map(|w| format!(" [CLASS-WAIVED: {w}]")).unwrap_or_default());
        if s.waiver.is_some() { continue; }
        for &col in &s.cands {
            let ok = s.allow.contains_key(&col);
            eprintln!("  col {:>4} {}", col, if ok { s.allow[&col] } else { "*** UNJUSTIFIED — review (determinacy proof / weld / recurrence, or a finding) ***" });
            if !ok { findings.push((s.name, col)); }
        }
    }
    assert!(
        findings.is_empty(),
        "determinacy gate (component AIRs): {} unreviewed free gating selector(s): {:?}",
        findings.len(), findings,
    );
}

#[test]
fn emit_poseidon2_lean_constants() {
    use p3_field::PrimeField32;
    let c = Consts24::frozen();
    let diag = specie_prover::poseidon2_w24::internal_diag_u32();
    let row = |v: &[F]| v.iter().map(|x| x.as_canonical_u32().to_string()).collect::<Vec<_>>().join(", ");
    let mut o = String::new();
    o.push_str("-- AUTO-GENERATED by prover/validity/tests/pq_w24_constraint_extract.rs::emit_poseidon2_lean_constants — DO NOT EDIT.\n");
    o.push_str("-- The frozen width-24 Poseidon2 round constants and internal diagonal of `prover/src/poseidon2_w24.rs`\n");
    o.push_str("-- (`Consts24::frozen`, `INTERNAL_SUM_COEFF24`, `INTERNAL_DIAG24`), as the Lean spec reads them.\n");
    o.push_str("-- Regenerate: EXTRACT_WRITE=1.\n");
    o.push_str("namespace Specie.Gen.Poseidon2Consts\n\n");
    o.push_str("/-- the four BEGINNING full-round constant rows (24 each) -/\ndef beg : List (List Nat) :=\n");
    for (k, r) in c.beg.iter().enumerate() {
        o.push_str(&format!("  {} [{}]{}\n", if k == 0 { "[" } else { "," }, row(r), if k + 1 == c.beg.len() { " ]" } else { "" }));
    }
    o.push_str("\n/-- the 23 PARTIAL round constants -/\ndef part : List Nat := [");
    o.push_str(&row(&c.part)); o.push_str("]\n");
    o.push_str("\n/-- the four ENDING full-round constant rows (24 each) -/\ndef «end» : List (List Nat) :=\n");
    for (k, r) in c.end.iter().enumerate() {
        o.push_str(&format!("  {} [{}]{}\n", if k == 0 { "[" } else { "," }, row(r), if k + 1 == c.end.len() { " ]" } else { "" }));
    }
    o.push_str("\n/-- the internal linear layer's coefficient on the full state sum (canonical) -/\ndef sumCoeff : Nat := ");
    o.push_str(&specie_prover::poseidon2_w24::INTERNAL_SUM_COEFF24.to_string()); o.push_str("\n");
    o.push_str("\n/-- the internal linear layer's diagonal (canonical) -/\ndef diag : List Nat := [");
    o.push_str(&diag.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")); o.push_str("]\n");
    o.push_str("\nend Specie.Gen.Poseidon2Consts\n");
    write_or_check(concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/Poseidon2Consts.lean"), &o, "poseidon2 lean constants");
}

#[test]
fn extract_bad_signature_owner_weld() {
    use specie_prover::air::block_wots24::{BlockWotsAir, A_RSDL_ABS};
    let c = Consts24::frozen();
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    let air = BlockWotsAir {
        inner: BlockAir { c, depth: 2, segs: ops.len(), ops, economics: true, derive_emission: false, height: 0 },
        n_tx: 1,
    };
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width()).unwrap_or(0);
    let cons = extract_of(&air, prep_w, 256);

    {
        let mut all_child_nodes: HashSet<*const SE<F>> = HashSet::new();
        for e in &cons.cons {
            let mut set = BTreeSet::new();
            cols(e, &mut all_child_nodes, &mut set);
        }
        let fp = format!(
            "block_wots24 composed AIR (n_tx=1, inner economics=true derive_emission=false, depth=2, prep_w={prep_w}): constraints={} distinct_child_nodes={} content={}\n",
            cons.cons.len(),
            all_child_nodes.len(),
            content_digest(&cons.cons)
        );
        write_or_check(
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_wots24_full_fingerprint.txt"),
            &fp, "block_wots24 full-constraint fingerprint",
        );
    }

    emit_region_n(&cons, &Region {
        name: "bad_signature",
        namespace: "Specie.Extracted.Sig",
        anchors: (A_RSDL_ABS..A_RSDL_ABS + 12).collect(),
        txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_wots24_owner_weld_constraints.txt"),
        lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedSig.lean"),
        aliases: vec![],
        identities: Some("formal/extracted/block_wots24_owner_weld_gate_identities.tsv"),
    }, 30);
    {
        use specie_prover::air::block_wots24::{
            W_D0_ABS, W_D1_ABS, W_E_ABS, W_LEFT_ABS, W_KPW_ABS, W_WACC_ABS, W_WORD_ABS, W_TACC_ABS, W_MACC_ABS,
            W_BPERM_ABS, W_MSP_ABS, W_PRE_BASE};
        emit_region_n(&cons, &Region {
            name: "wots", namespace: "Specie.Extracted.Wots",
            anchors: {
                let mut a = vec![W_D0_ABS, W_D1_ABS, W_WACC_ABS, W_WORD_ABS, W_TACC_ABS];
                a.extend(W_E_ABS..W_E_ABS + WN2);
                a.extend(W_LEFT_ABS..W_LEFT_ABS + WN2);
                a.extend(W_KPW_ABS..W_KPW_ABS + 5);
                a.extend(W_MACC_ABS..W_MACC_ABS + WN2);
                a
            },
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_wots24_wots_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedWots.lean"),
            aliases: {
                let mut a: Vec<(String, String, String)> = vec![
                    ("wotsChecksumTotal".into(), "- 384".into(),
                     "The WOTS checksum invariant `sc_last·(TACC + Σmsg_digits − 384)`: the message digits (weight 1) and the 5 checksum digits (weights 4^j) sum to 384, extracted from eval.".into()),
                    ("wotsD0Bool".into(), format!("(l[{}] * (l[{}] - 1))", W_D0_ABS, W_D0_ABS),
                     "The low digit bit is boolean.".into()),
                    ("wotsD1Bool".into(), format!("(l[{}] * (l[{}] - 1))", W_D1_ABS, W_D1_ABS),
                     "The high digit bit is boolean; `digit = d0 + 2·d1 ∈ {0,1,2,3}` (Winternitz w = 4).".into()),
                    ("wotsTaccReset".into(), format!("(lp[{}] * l[{}])", W_PRE_BASE + 1, W_TACC_ABS),
                     "The checksum accumulator is ZERO on a signature's first row (`PSFIRST · TACC`).".into()),
                    ("wotsTaccAdvance".into(), format!("(n[{}] - l[{}])", W_TACC_ABS, W_TACC_ABS),
                     "The checksum accumulator advances by `digit · PTCOEF` on every non-last chain row: weight 1 for each of the 128 message digits, 4^j for the j-th of the 5 checksum digits.".into()),
                    ("wotsWaccReset".into(), format!("(lp[{}] * l[{}])", W_PRE_BASE + 5, W_WACC_ABS),
                     "The per-word packing accumulator is ZERO on a word's first row (`PWSTART · WACC`), every 8 digits.".into()),
                    ("wotsWaccAdvance".into(), format!("(n[{}] - l[{}])", W_WACC_ABS, W_WACC_ABS),
                     "The packing accumulator advances by `digit · PWCOEF = digit · 4^(local%8)` on the 7 non-final rows of each word.".into()),
                    ("wotsWordPack".into(), format!("(lp[{}] * ((l[{}] - l[{}])", W_PRE_BASE + 9, W_WORD_ABS, W_WACC_ABS),
                     "The packed WORD at a word's last row: `WORD = WACC + digit · 4^7`, i.e. the base-4 packing of that word's 8 digits — a 16-bit value, which is what must match an expansion output's LOW 16 bits.".into()),
                ];
                for k in 0..5usize {
                    a.push((format!("wotsKpwHold{k}"), format!("(n[{}] - l[{}])", W_KPW_ABS + k, W_KPW_ABS + k),
                            format!("Key-pair seed limb {k}, HOLD: KPW is constant across a signature's chain rows (`(PSFIRST + PSADV) · (next.KPW − KPW)`). This is what makes the chain tweak ADDRESSED by one seed for the whole group — a per-chain seed would let a forger re-address chains independently.")));
                }
                for k in 0..WN2 {
                    a.push((format!("wotsMaccReset{k}"), format!("(lp[{}] * l[{}])", W_PRE_BASE + 1, W_MACC_ABS + k),
                            format!("Message sponge limb {k}, RESET: the sponge state is ZERO at a group's first row (`PSFIRST · MACC`).")));
                    a.push((format!("wotsMaccHold{k}"), format!("(lp[{}] * (n[{}] - l[{}]))", W_PRE_BASE + 6, W_MACC_ABS + k, W_MACC_ABS + k),
                            format!("Message sponge limb {k}, HOLD: the sponge does not move on a word's first 7 rows (`PWADV · (next.MACC − MACC)`) — only word ends absorb.")));
                    a.push((format!("wotsMaccAbsorb{k}"), format!("(lp[{}] * (n[{}] - l[{}]))", W_PRE_BASE + 9, W_MACC_ABS + k, W_MSP_ABS + 191 + k),
                            format!("Message sponge limb {k}, ABSORB: at a word's last row the sponge takes `h2(MACC, [WORD, 0^11])` (`PWEND · (next.MACC − MSP_out)`) — one absorption per 16-bit word, in word order.")));
                }
                for k in 0..WN2 {
                    a.push((format!("wotsLeftSeed{k}"), format!("(lp[{}] * (n[{}] - l[{}]))", W_PRE_BASE + 1, W_LEFT_ABS + k, W_E_ABS + k),
                            format!("Ends-fold limb {k}, SEED: at a group's first row the running fold is the row's own endpoint (`PSFIRST · (next.LEFT − E)`).")));
                    a.push((format!("wotsLeftAdv{k}"),
                            format!("(lp[{}] * (n[{}] - l[{}]))", W_PRE_BASE + 2, W_LEFT_ABS + k, W_BPERM_ABS + 191 + k),
                            format!("Ends-fold limb {k}, ADVANCE: on locals 1..131 the running fold becomes `h2(LEFT, E)` of THAT row (`PSADV · (next.LEFT − BPERM_out)`) — which is what makes the reconstruction ORDERED by chain index.")));
                }
                for k in 0..WN2 {
                    a.push((format!("wotsESel{k}"), format!("(l[{}] - ", W_E_ABS + k),
                            format!("Endpoint limb {k}: the four-way MUX on the digit bits selecting the ADDRESSED chain output that the endpoint takes — digit 0 → step-2 output, 1 → step-1, 2 → step-0, 3 → the signature element. The AIR computes all three chain steps every row; only one is selected.")));
                }
                a
            },
            identities: None,
        }, 80);
        {
            use specie_prover::air::block_wots24::{
                W_D0_ABS, W_D1_ABS, W_E_ABS, W_LEFT_ABS, W_KPW_ABS, W_WACC_ABS, W_WORD_ABS, W_TACC_ABS,
                W_MACC_ABS, W_BPERM_ABS, W_MSP_ABS, W_PRE_BASE};
            let txt = std::fs::read_to_string(concat!(
                env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_wots24_wots_constraints.txt")).unwrap();
            let mut want: Vec<usize> = vec![W_D0_ABS, W_D1_ABS, W_WACC_ABS, W_WORD_ABS, W_TACC_ABS];
            want.extend(W_E_ABS..W_E_ABS + WN2);
            want.extend(W_LEFT_ABS..W_LEFT_ABS + WN2);
            want.extend(W_KPW_ABS..W_KPW_ABS + 5);
            want.extend(W_MACC_ABS..W_MACC_ABS + WN2);
            let missing: Vec<usize> = want.into_iter()
                .filter(|c| !txt.contains(&format!("l[{c}]")) && !txt.contains(&format!("n[{c}]")))
                .collect();
            assert!(missing.is_empty(), "the wots region does not constrain anchored columns {missing:?} — \
                                         a limb of LEFT / KPW / MACC / E is missing from the extraction");
            let out = |base: usize, k: usize| base + 191 + k;
            let mut gaps: Vec<String> = Vec::new();
            let mut need = |label: String, pat: String| {
                if !txt.contains(&pat) { gaps.push(format!("{label}  [{pat}]")); }
            };
            for k in 0..WN2 {
                need(format!("E select limb {k}"), format!("(l[{}] - ", W_E_ABS + k));
                need(format!("LEFT init limb {k}"),
                     format!("(lp[{}] * (n[{}] - l[{}]))", W_PRE_BASE + 1, W_LEFT_ABS + k, W_E_ABS + k));
                need(format!("LEFT advance limb {k}"),
                     format!("(lp[{}] * (n[{}] - l[{}]))", W_PRE_BASE + 2, W_LEFT_ABS + k, out(W_BPERM_ABS, k)));
                need(format!("MACC reset limb {k}"), format!("(lp[{}] * l[{}])", W_PRE_BASE + 1, W_MACC_ABS + k));
                need(format!("MACC hold limb {k}"),
                     format!("(lp[{}] * (n[{}] - l[{}]))", W_PRE_BASE + 6, W_MACC_ABS + k, W_MACC_ABS + k));
                need(format!("MACC advance limb {k}"),
                     format!("(lp[{}] * (n[{}] - l[{}]))", W_PRE_BASE + 9, W_MACC_ABS + k, out(W_MSP_ABS, k)));
            }
            for k in 0..5 {
                need(format!("KPW hold limb {k}"),
                     format!("(n[{}] - l[{}])", W_KPW_ABS + k, W_KPW_ABS + k));
            }
            assert!(gaps.is_empty(), "the wots region is missing these EQUATION ROLES:\n  {}", gaps.join("\n  "));
            {
                let victim = format!("(lp[{}] * (n[{}] - l[{}]))", W_PRE_BASE + 2, W_LEFT_ABS + 5, out(W_BPERM_ABS, 5));
                let doctored = txt.replace(&victim, "(lp[2] * (n[0] - l[0]))");
                assert_ne!(doctored, txt, "the role control did not perturb the extraction");
                let still_has_cols = (W_LEFT_ABS..W_LEFT_ABS + WN2)
                    .all(|c| doctored.contains(&format!("l[{c}]")) || doctored.contains(&format!("n[{c}]")));
                assert!(still_has_cols, "the role control removed a COLUMN, so it does not isolate role coverage");
                assert!(!doctored.contains(&victim), "the role control is not discriminating");
            }
        }
    }
    {
        use specie_prover::air::block_wots24::{MSDL_ABS, IS_REAL_ABS};
        emit_region_n(&cons, &Region {
            name: "batch_msg_set",
            namespace: "Specie.Extracted.BatchMsg",
            anchors: (MSDL_ABS..MSDL_ABS + 12).chain(std::iter::once(IS_REAL_ABS)).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_wots24_batch_msg_set_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedBatchMsg.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_wots24_batch_msg_set_gate_identities.tsv"),
        }, 30);
    }
    {
        use specie_prover::air::block_wots24::{A_NODE_ABS, A_BIT_ABS, A_GIDX_ABS, A_PIDX_ABS, A_KPX_ABS, A_IN_ABS};
        emit_region_n(&cons, &Region {
            name: "auth_path",
            namespace: "Specie.Extracted.AuthPath",
            anchors: (A_NODE_ABS..A_NODE_ABS + 12).chain([A_BIT_ABS, A_GIDX_ABS, A_PIDX_ABS]).chain(A_KPX_ABS..A_KPX_ABS + 4).chain(A_IN_ABS..A_IN_ABS + 24).collect(),
            txt_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/block_wots24_auth_path_constraints.txt"),
            lean_path: concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/Specie/Gen/ExtractedAuthPath.lean"),
            aliases: vec![],
            identities: Some("formal/extracted/block_tx24_auth_path_gate_identities.tsv"),
        }, 30);
    }

    assert_identities_resolved();
}



#[test]
#[ignore]
fn dump_perm_inputs() {
    let c = Consts24::frozen();
    let air = BlockAir { c: c.clone(), depth: 2, segs: 3, ops: vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert], economics: true, derive_emission: false, height: 0 };
    let pp = BaseAir::<F>::preprocessed_trace(&air).expect("preprocessed");
    let cons = get_symbolic_constraints::<F, _>(&air, pp.width(), 256);
    for &b in specie_prover::air::block_tx24::PERM_BASES { let ins = perm_inputs(&cons, b); eprintln!("perm {b}: {} inputs: {:?}", ins.len(), &ins[..ins.len().min(40)]); }
}


fn stale_allow_entries(keys: impl Iterator<Item = usize>, candidates: &std::collections::BTreeSet<usize>) -> Vec<usize> {
    let mut v: Vec<usize> = keys.filter(|c| !candidates.contains(c)).collect();
    v.sort_unstable();
    v.dedup();
    v
}

fn mv(col: usize) -> SE<F> {
    SE::Variable(SymbolicVariable::new(Entry::Main { offset: 0 }, col))
}
fn k(n: u32) -> SE<F> { SE::Constant(F::new(n)) }
fn decomp(base: usize, n: usize, val: usize) -> SE<F> {
    let mut acc = k(0);
    for i in 0..n { acc = acc + mv(base + i) * k(1 << i); }
    mv(val) - acc
}
fn gated_bool(g: usize, col: usize) -> SE<F> { mv(g) * mv(col) * (mv(col) - k(1)) }

#[test]
fn detector_an_unrelated_decomposition_cannot_hide_a_selector() {
    let sel = 900usize;
    let gate = mv(sel) * (mv(10) - mv(11) - mv(12));
    let host = decomp(100, 12, 13) + mv(sel) * mv(951);
    assert!(is_decomposition(&host), "setup: the host must look like a decomposition");
    assert!(!value_pinned(sel, &host), "setup: the host must NOT determine sel");
    let cons = vec![gated_bool(5, sel), gate, host];
    assert!(free_selector_candidates(&cons).contains(&sel),
            "a selector that ALSO appears beside an unrelated bit expansion must stay visible — this is \
             exactly the coverage lost");
}

#[test]
fn detector_handles_genuine_decomposition_bits() {
    let (base, n, val) = (100usize, 12usize, 13usize);
    let mut ungated: Vec<SE<F>> = (0..n).map(|i| gated_bool(5, base + i)).collect();
    ungated.push(decomp(base, n, val));
    let mut gated = ungated.clone();
    let last = gated.len() - 1;
    gated[last] = mv(7) * decomp(base, n, val);
    for (label, cons) in [("ungated", ungated), ("gated", gated)] {
        let found = free_selector_candidates(&cons);
        for i in 0..n {
            assert!(!found.contains(&(base + i)),
                    "{label}: bit {} of a genuine decomposition must not be reported as a free gating \
                     selector", base + i);
        }
    }
}

#[test]
fn detector_keeps_a_column_serving_both_roles_visible() {
    let dual = 101usize;
    let host = mv(7) * decomp(100, 12, 13);
    assert!(is_decomposition(&host) && !value_pinned(dual, &host),
            "setup: a gated decomposition that does not determine its own bit");
    let cons = vec![gated_bool(5, dual), host, mv(dual) * (mv(20) - mv(21) - mv(22))];
    assert!(free_selector_candidates(&cons).contains(&dual),
            "a column serving both roles must remain visible");
}

#[test]
fn detector_a_columns_own_booleanity_is_not_evidence_that_it_gates() {
    let only_bool = 902usize;
    let cons = vec![gated_bool(5, only_bool)];
    assert!(!free_selector_candidates(&cons).contains(&only_bool),
            "a column with nothing but its own gated booleanity gates NOTHING");
}

#[test]
fn detector_discovery_does_not_depend_on_the_allow_lists() {
    let sel = 903usize;
    let cons = vec![
        gated_bool(5, sel),
        mv(sel) * (mv(30) - mv(31) - mv(32)),
        decomp(200, 12, 213) + mv(sel) * mv(952),
    ];
    assert!(free_selector_candidates(&cons).contains(&sel),
            "a NEVER-classified selector must be discovered on the constraints alone");
}

#[test]
fn detector_a_stale_exemption_is_reported() {
    let candidates: std::collections::BTreeSet<usize> = [10usize, 11, 12].into_iter().collect();
    assert_eq!(stale_allow_entries([10usize, 11].into_iter(), &candidates), Vec::<usize>::new(),
               "entries for live candidates are not stale");
    assert_eq!(stale_allow_entries([10usize, 99, 11, 98].into_iter(), &candidates), vec![98, 99],
               "an entry whose column is no longer a candidate must be reported, sorted");
    assert_eq!(stale_allow_entries([99usize, 99].into_iter(), &candidates), vec![99],
               "the same dead column reported once, however many lists it appears in");
}

#[test]
fn detector_a_decompositions_enabling_selector_is_not_a_bit() {
    let s = 910usize;
    let (b, v) = (920usize, 930usize);
    let mut sum = mv(v);
    for i in 0..5 { sum = sum - mv(b + i) * k(1 << i); }
    let gated_range = mv(s) * sum;
    assert!(is_decomposition(&gated_range), "setup: the equation is a decomposition");
    let mut cons = vec![gated_bool(5, s), gated_range];
    for i in 0..5 { cons.push(gated_bool(5, b + i)); }
    let found = free_selector_candidates(&cons);
    assert!(found.contains(&s),
            "the decomposition's ENABLING factor must be reported: zeroing it disables the range check");
    for i in 0..5 {
        assert!(!found.contains(&(b + i)),
                "the weighted bit b{i} must NOT be reported — its misuse is a range-check concern");
    }
}
