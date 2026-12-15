//! Checks that every compression block of the block_tx24 AIR is the production emit_perm at its base.
//!
//! A separate test exports one block and checks it against a direct emit_perm call; the Lean
//! equations are generated from that export. This test lets those equations cover the remaining
//! blocks: for each base in PERM_BASES it matches the block AIR's constraints against emit_perm's
//! at the same base, node for node, with the twenty-four input lanes as wildcards.
//! A match means a block differs from the exported one only in what feeds its inputs, which the
//! wiring model test checks separately per block.
//! Run with --release; no proving.
use p3_air::{Air, AirBuilder, BaseAir};
use p3_matrix::Matrix;
use p3_uni_stark::{get_symbolic_constraints, Entry, SymbolicExpression as SE};
use specie_prover::air::block_tx24::{BlockAir, Op, PERM_BASES, WIDTH as BLOCK_WIDTH};
use specie_prover::air::block_wots24::{BlockWotsAir, XMSS_PERM_BASES};
use specie_prover::air::bridge_lock_pair24::BridgeLockPair24Air;
use specie_prover::air::multi_wots_batch24::{MultiWotsBatchAir, PERM_BASES as BATCH_PERM_BASES};
use specie_prover::air::mint_commitment24::{MintCommitment24Air, P2_COL};
use p3_field::{AbstractField, PrimeField32};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{emit_perm, Consts24, PB2, W2};
use std::collections::{BTreeMap, HashMap, HashSet};

struct PermAt {
    c: Consts24,
    base: usize,
    inb: usize,
}
impl BaseAir<F> for PermAt {
    fn width(&self) -> usize { (self.base + PB2).max(self.inb + W2) }
}
impl<AB: AirBuilder<F = F>> Air<AB> for PermAt {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let state: [AB::Expr; W2] = core::array::from_fn(|i| l(self.inb + i));
        let _ = emit_perm(b, &self.c, state, self.base, &l);
    }
}

fn asserted(e: &SE<F>, base: usize) -> Option<(usize, &SE<F>)> {
    let (lhs, rhs) = match e {
        SE::Sub { x, y, .. } => (x, y),
        _ => return None,
    };
    match &**rhs {
        SE::Variable(v) => match v.entry {
            Entry::Main { offset: 0 } if (base..base + PB2).contains(&v.index) => Some((v.index - base, lhs)),
            _ => None,
        },
        _ => None,
    }
}

fn same<'a>(a: &'a SE<F>, b: &'a SE<F>, seen: &mut HashSet<(*const SE<F>, *const SE<F>)>) -> bool {
    same_under_map(a, b, &|c| c, seen)
}

fn same_under_map(
    a: &SE<F>, b: &SE<F>, column: &impl Fn(usize) -> usize,
    seen: &mut HashSet<(*const SE<F>, *const SE<F>)>,
) -> bool {
    if !seen.insert((a as *const SE<F>, b as *const SE<F>)) { return true; }
    match (a, b) {
        (SE::Variable(x), SE::Variable(y)) => x.entry == y.entry && y.index == match x.entry {
            Entry::Main { .. } => column(x.index),
            _ => x.index,
        },
        (SE::Constant(x), SE::Constant(y)) => x == y,
        (SE::Add { x: p, y: q, .. }, SE::Add { x: r, y: s, .. })
        | (SE::Sub { x: p, y: q, .. }, SE::Sub { x: r, y: s, .. })
        | (SE::Mul { x: p, y: q, .. }, SE::Mul { x: r, y: s, .. }) => same_under_map(p, r, column, seen) && same_under_map(q, s, column, seen),
        (SE::Neg { x: p, .. }, SE::Neg { x: r, .. }) => same_under_map(p, r, column, seen),
        (SE::IsFirstRow, SE::IsFirstRow) | (SE::IsLastRow, SE::IsLastRow) | (SE::IsTransition, SE::IsTransition) =>
            true,
        _ => false,
    }
}

fn matches<'a>(
    w: &SE<F>, r: &'a SE<F>, inb: usize,
    sub: &mut HashMap<usize, &'a SE<F>>,
    seen: &mut HashSet<(*const SE<F>, *const SE<F>)>,
) -> bool {
    if let SE::Variable(v) = w {
        if v.entry == (Entry::Main { offset: 0 }) && (inb..inb + W2).contains(&v.index) {
            let mut eq = HashSet::new();
            return match sub.get(&(v.index - inb)) {
                Some(prev) => same(prev, r, &mut eq),
                None => { sub.insert(v.index - inb, r); true }
            };
        }
    }
    if !seen.insert((w as *const SE<F>, r as *const SE<F>)) { return true; }
    match (w, r) {
        (SE::Variable(a), SE::Variable(b)) => a.entry == b.entry && a.index == b.index,
        (SE::Constant(a), SE::Constant(b)) => a == b,
        (SE::Add { x: a, y: b, .. }, SE::Add { x: c, y: d, .. })
        | (SE::Sub { x: a, y: b, .. }, SE::Sub { x: c, y: d, .. })
        | (SE::Mul { x: a, y: b, .. }, SE::Mul { x: c, y: d, .. }) =>
            matches(a, c, inb, sub, seen) && matches(b, d, inb, sub, seen),
        (SE::Neg { x: a, .. }, SE::Neg { x: c, .. }) => matches(a, c, inb, sub, seen),
        _ => false,
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Var { Cell(usize), Pp(usize), Pub(usize) }

const P: u64 = 2130706433;

fn linear(e: &SE<F>, memo: &mut HashMap<*const SE<F>, (u64, BTreeMap<Var, u64>)>) -> (u64, BTreeMap<Var, u64>) {
    if let Some(v) = memo.get(&(e as *const SE<F>)) { return v.clone(); }
    let comb = |a: (u64, BTreeMap<Var, u64>), b: (u64, BTreeMap<Var, u64>), s: u64| {
        let mut t = a.1;
        for (v, k) in b.1 { let e = t.entry(v).or_insert(0); *e = (*e + s * k) % P; }
        t.retain(|_, k| *k != 0);
        ((a.0 + s * b.0) % P, t)
    };
    let scale = |c: u64, a: (u64, BTreeMap<Var, u64>)| {
        (c * a.0 % P, a.1.into_iter().map(|(v, k)| (v, c * k % P)).filter(|(_, k)| *k != 0).collect())
    };
    let r = match e {
        SE::Variable(v) => {
            let var = match v.entry {
                Entry::Main { offset: 0 } => Var::Cell(v.index),
                Entry::Preprocessed { offset: 0 } => Var::Pp(v.index),
                Entry::Public => Var::Pub(v.index),
                _ => panic!("a wired input lane reads {:?}, which a linear form cannot hold", v.entry),
            };
            (0, BTreeMap::from([(var, 1u64)]))
        }
        SE::Constant(k) => (u64::from(k.as_canonical_u32()), BTreeMap::new()),
        SE::Add { x, y, .. } => { let a = linear(x, memo); let b = linear(y, memo); comb(a, b, 1) }
        SE::Sub { x, y, .. } => { let a = linear(x, memo); let b = linear(y, memo); comb(a, b, P - 1) }
        SE::Neg { x, .. } => { let a = linear(x, memo); scale(P - 1, a) }
        SE::Mul { x, y, .. } => {
            let a = linear(x, memo);
            let b = linear(y, memo);
            if b.1.is_empty() { scale(b.0, a) }
            else if a.1.is_empty() { scale(a.0, b) }
            else { panic!("a wired input lane is not linear") }
        }
        _ => panic!("a wired input lane is row-selected"),
    };
    memo.insert(e as *const SE<F>, r.clone());
    r
}

fn text(f: &(u64, BTreeMap<Var, u64>)) -> String {
    let mut parts: Vec<String> = f.1.iter().map(|(v, k)| match v {
        Var::Cell(c) => format!("{k}*c{c}"),
        Var::Pp(c) => format!("{k}*p{c}"),
        Var::Pub(i) => format!("{k}*P{i}"),
    }).collect();
    if f.0 != 0 || parts.is_empty() { parts.push(format!("{}", f.0)); }
    parts.join("+")
}

fn lean_operand(constant: u64, terms: &BTreeMap<Var, u64>) -> String {
    let mut summands = Vec::new();
    for (var, &k) in terms {
        let term = match var {
            Var::Cell(c) => format!("r {c}"),
            Var::Pp(c) => format!("pp {c}"),
            Var::Pub(c) => format!("pi {c}"),
        };
        summands.push(if k == 1 { term } else { format!("{k} * {term}") });
    }
    if constant != 0 || summands.is_empty() {
        summands.push(constant.to_string());
    }
    summands.join(" + ")
}

fn block_of<'a>(cons: &'a [SE<F>], base: usize, what: &str) -> HashMap<usize, &'a SE<F>> {
    let mut m: HashMap<usize, &SE<F>> = HashMap::new();
    for e in cons {
        if let Some((cell, lhs)) = asserted(e, base) {
            assert!(m.insert(cell, lhs).is_none(), "{what} at {base}: cell {cell} asserted twice");
        }
    }
    m
}

fn check_sites(label: &str, cons: &[SE<F>], width: usize, bases: &[usize]) -> BTreeMap<(usize, usize), String> {
    let mut wiring = BTreeMap::new();
    for &base in bases {
        let inb = width;
        let refc = get_symbolic_constraints::<F, _>(&PermAt { c: Consts24::frozen(), base, inb }, 0, 0);

        let mine = block_of(cons, base, label);
        let theirs = block_of(&refc, base, "the reference");
        assert_eq!(theirs.len(), PB2, "the reference at {base} did not assert all {PB2} cells");
        assert_eq!(mine.len(), PB2, "{label}'s block at {base} asserts {} cells, not {PB2}", mine.len());

        let mut sub: HashMap<usize, &SE<F>> = HashMap::new();
        let mut seen: HashSet<(*const SE<F>, *const SE<F>)> = HashSet::new();
        for cell in 0..PB2 {
            assert!(
                matches(theirs[&cell], mine[&cell], inb, &mut sub, &mut seen),
                "{label}'s block at base {base} does not match `emit_perm` at cell {cell}"
            );
        }
        assert_eq!(sub.len(), W2, "{label} {base}: only {} of the 24 input lanes were reached", sub.len());
        let mut memo = HashMap::new();
        for (lane, e) in &sub {
            wiring.insert((base, *lane), text(&linear(e, &mut memo)));
        }
    }
    eprintln!("{label}: all {} compression blocks match `emit_perm` at their base", bases.len());
    wiring
}

fn compare_wiring(golden: &str, wiring: &BTreeMap<(&str, usize, usize), String>) -> usize {
    let covered: HashSet<&str> = ["block_tx24", "mint_commitment24", "bridge_lock_pair24"].into_iter().collect();
    let mut seen: HashSet<(&str, usize, usize)> = HashSet::new();
    let mut blocks: HashSet<(&str, usize)> = HashSet::new();
    let mut rows = 0usize;
    for line in golden.lines() {
        if line.starts_with('#') || line.trim().is_empty() { continue; }
        let t: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(t.len(), 5, "malformed wiring row: {line}");
        let Some(&air) = covered.get(t[0]) else { continue };
        let base: usize = t[1].parse().unwrap_or_else(|_| panic!("row has a non-numeric base: {line}"));
        let lane: usize = t[3].parse().unwrap_or_else(|_| panic!("row has a non-numeric lane: {line}"));
        let idx = match t[2] {
            "lo" => lane,
            "hi" => lane + 12,
            h => panic!("row has an unknown half `{h}`: {line}"),
        };
        assert!(lane < 12, "row has a lane outside 0..11: {line}");
        assert!(seen.insert((air, base, idx)), "the wiring table repeats {air} base {base} lane {idx}");
        blocks.insert((air, base));
        let got = wiring.get(&(air, base, idx)).unwrap_or_else(|| {
            panic!("the wiring table names {air} base {base} lane {idx}, which no matched block supplies")
        });
        assert_eq!(got, t[4], "{air} base {base} {} {lane}: the AIR wires `{got}`, the table says `{}`", t[2], t[4]);
        rows += 1;
    }
    for &(air, base) in &blocks {
        for idx in 0..W2 {
            assert!(seen.contains(&(air, base, idx)),
                    "the wiring table is missing {air} base {base} lane {idx}");
        }
    }
    rows
}

#[test]
fn every_compression_block_is_emit_perm() {
    let c = Consts24::frozen();
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    let air = BlockAir { c, depth: 2, segs: ops.len(), ops, economics: true, derive_emission: true, height: 0 };
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width).unwrap_or(0);
    let cons = get_symbolic_constraints::<F, _>(&air, prep_w, 256);
    let width = BaseAir::<F>::width(&air);
    let mut wiring: BTreeMap<(&str, usize, usize), String> = BTreeMap::new();
    for ((b, l), f) in check_sites("block_tx24", &cons, width, PERM_BASES) {
        wiring.insert(("block_tx24", b, l), f);
    }

    let mair = MintCommitment24Air { c: Consts24::frozen() };
    let mprep = BaseAir::<F>::preprocessed_trace(&mair).map(|m| m.width).unwrap_or(0);
    let mcons = get_symbolic_constraints::<F, _>(&mair, mprep, 64);
    let mwidth = BaseAir::<F>::width(&mair);
    for ((b, l), f) in check_sites("mint_commitment24", &mcons, mwidth, &[P2_COL - 2 * PB2, P2_COL - PB2, P2_COL]) {
        wiring.insert(("mint_commitment24", b, l), f);
    }

    let bair = BridgeLockPair24Air { c: Consts24::frozen() };
    let bprep = BaseAir::<F>::preprocessed_trace(&bair).map(|m| m.width).unwrap_or(0);
    let bcons = get_symbolic_constraints::<F, _>(&bair, bprep, 64);
    let bwidth = BaseAir::<F>::width(&bair);
    for ((b, l), f) in check_sites("bridge_lock_pair24", &bcons, bwidth, &[0]) {
        wiring.insert(("bridge_lock_pair24", b, l), f);
    }

    let sair = MultiWotsBatchAir { c: Consts24::frozen(), n: 2 };
    let sprep = BaseAir::<F>::preprocessed_trace(&sair).map(|m| m.width).unwrap_or(0);
    let scons = get_symbolic_constraints::<F, _>(&sair, sprep, 64);
    let swidth = BaseAir::<F>::width(&sair);
    for ((b, l), f) in check_sites("multi_wots_batch24", &scons, swidth, BATCH_PERM_BASES) {
        wiring.insert(("multi_wots_batch24", b, l), f);
    }

    let ops2 = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    let wair = BlockWotsAir {
        inner: BlockAir { c: Consts24::frozen(), depth: 2, segs: ops2.len(), ops: ops2,
                          economics: true, derive_emission: true, height: 0 },
        n_tx: 1,
    };
    let wprep = BaseAir::<F>::preprocessed_trace(&wair).map(|m| m.width).unwrap_or(0);
    let wcons = get_symbolic_constraints::<F, _>(&wair, wprep, 256);
    let wwidth = BaseAir::<F>::width(&wair);
    let composed: Vec<usize> = PERM_BASES.iter().copied()
        .chain(BATCH_PERM_BASES.iter().map(|b| BLOCK_WIDTH + b))
        .chain(XMSS_PERM_BASES.iter().copied())
        .collect();
    for ((b, l), f) in check_sites("block_wots24", &wcons, wwidth, &composed) {
        wiring.insert(("block_wots24", b, l), f);
    }

    let mut out = String::from(
        "# air base half lane expr — the wired input lanes RECOVERED from the production AIRs by\n\
         # prover/validity/tests/pq_w24_perm_sites.rs, which matches every compression block against `emit_perm` at its base\n\
         # with the 24 input lanes as wildcards. `c<n>` = main cell, `p<n>` = preprocessed cell, `P<n>` = public\n\
         # input; each lane is a linear form `k*var+…+const` in canonical coefficients. Regenerate: EXTRACT_WRITE=1.\n");
    for ((air, base, idx), f) in &wiring {
        let (half, lane) = if *idx < 12 { ("lo", *idx) } else { ("hi", *idx - 12) };
        out.push_str(&format!("{air} {base} {half} {lane} {f}\n"));
    }
    let ipath = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/perm_block_inputs.txt");
    if std::env::var("EXTRACT_WRITE").is_ok() {
        std::fs::write(ipath, &out).unwrap();
        eprintln!("wrote {} recovered wiring rows", wiring.len());
    } else {
        let g = std::fs::read_to_string(ipath).expect("the recovered wiring golden is missing — EXTRACT_WRITE=1");
        assert_eq!(out, g, "the AIRs' wired input lanes drifted from the recovered golden");
    }

    let golden = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/perm_block_wirings.txt"
    )).expect("the perm wiring table is missing");
    let rows = compare_wiring(&golden, &wiring);
    assert_eq!(rows, 21 * W2, "expected {} wiring rows for the covered AIRs, compared {rows}", 21 * W2);
    eprintln!("{rows} wired input lanes match the AIR's own expressions exactly");

    let rejects = |what: &str, mutated: String| {
        assert_ne!(mutated, golden, "the `{what}` control did not perturb the table");
        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| compare_wiring(&mutated, &wiring)));
        assert!(caught.is_err(), "`{what}` still compared clean — the wiring check is not discriminating");
    };
    rejects("changed expression", golden.replacen("block_tx24 72 lo 0 1*c0", "block_tx24 72 lo 0 1*c1", 1));
    rejects("duplicate for missing lane",
            golden.replacen("block_tx24 72 lo 1 1*c1", "block_tx24 72 lo 0 1*c0", 1));
    rejects("dropped row", golden.replacen("block_tx24 72 lo 1 1*c1\n", "", 1));
    rejects("unknown half", golden.replacen("block_tx24 72 lo 0 1*c0", "block_tx24 72 xx 0 1*c0", 1));
    rejects("lane out of range", golden.replacen("block_tx24 72 lo 0 1*c0", "block_tx24 72 lo 12 1*c0", 1));

    let base = PERM_BASES[0];
    let inb = width;
    let mut bad = Consts24::frozen();
    bad.beg[1][11] += F::one();
    let refc = get_symbolic_constraints::<F, _>(&PermAt { c: bad, base, inb }, 0, 0);
    let theirs = block_of(&refc, base, "the perturbed reference");
    let mine = block_of(&cons, base, "block_tx24");
    let mut sub: HashMap<usize, &SE<F>> = HashMap::new();
    let mut seen: HashSet<(*const SE<F>, *const SE<F>)> = HashSet::new();
    let ok = (0..PB2).all(|cell| matches(theirs[&cell], mine[&cell], inb, &mut sub, &mut seen));
    assert!(!ok, "a reference with a changed round constant still matched — the site check is not discriminating");
}

use p3_uni_stark::SymbolicVariable;

fn col(i: usize) -> SE<F> {
    SE::Variable(SymbolicVariable::new(Entry::Main { offset: 0 }, i))
}
fn lean(e: &SE<F>) -> String {
    lean_with_word(e, None)
}

fn lean_with_word(e: &SE<F>, word: Option<usize>) -> String {
    let child = |x: &SE<F>| lean_with_word(x, word);
    match e {
        SE::Variable(v) if v.entry == (Entry::Main { offset: 0 }) && Some(v.index) == word => "word".into(),
        SE::Variable(v) if v.entry == Entry::Public => format!("pi {}", v.index),
        SE::IsLastRow => "last".into(),
        SE::Variable(v) if v.entry == (Entry::Main { offset: 0 }) => format!("r {}", v.index),
        SE::Variable(v) if v.entry == (Entry::Main { offset: 1 }) => format!("n {}", v.index),
        SE::Variable(v) if v.entry == (Entry::Preprocessed { offset: 0 }) => {
            format!("pp {}", v.index)
        }
        SE::Variable(v) if v.entry == (Entry::Preprocessed { offset: 1 }) => {
            format!("pn {}", v.index)
        }
        SE::Add { x, y, .. } => format!("({} + {})", child(x), child(y)),
        SE::IsTransition => "transition".into(),
        SE::Constant(k) => k.as_canonical_u32().to_string(),
        SE::Mul { x, y, .. } => format!("({} * {})", child(x), child(y)),
        SE::Sub { x, y, .. } => format!("({} - {})", child(x), child(y)),
        _ => panic!("unexpected expression in the compact AIR projection"),
    }
}

fn compact_test_block() -> BlockAir {
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    BlockAir {
        c: Consts24::frozen(),
        depth: 2,
        segs: ops.len(),
        ops,
        economics: true,
        derive_emission: true,
        height: 0,
    }
}

fn check_rcfold_projection(label: &str, cons: &[SE<F>], width: usize) {
    use specie_prover::air::block_tx24::RCFOLD_COL;

    let base = RCFOLD_COL;
    assert_eq!((base, PB2, W2), (2228, 215, 24));
    let wiring = check_sites(label, cons, width, &[base]);
    for j in 0..W2 {
        let expected = match j {
            0..12 => format!("1*c{}", 263 + j),
            12 => specie_prover::hash::DOM_BRIDGE_COIN.to_string(),
            _ => "0".into(),
        };
        assert_eq!(wiring[&(base, j)], expected);
    }
    let mut visited = HashSet::new();
    let mut definitions = 0;
    for (index, constraint) in cons.iter().enumerate() {
        if asserted(constraint, base).is_some() {
            definitions += 1;
            continue;
        }
        let mut stack = vec![constraint];
        while let Some(expr) = stack.pop() {
            if !visited.insert(std::ptr::from_ref(expr)) {
                continue;
            }
            match expr {
                SE::Variable(v) => assert!(
                    !(matches!(v.entry, Entry::Main { .. }) && (base..base + PB2).contains(&v.index)),
                    "{label} assertion {index} consumes RCFOLD at {:?} column {}", v.entry, v.index
                ),
                SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
                    stack.extend([x.as_ref(), y.as_ref()]);
                }
                SE::Neg { x, .. } => stack.push(x),
                SE::Constant(_) | SE::IsFirstRow | SE::IsLastRow | SE::IsTransition => {}
            }
        }
    }
    assert_eq!(definitions, PB2);
    eprintln!("{label}: {definitions} RCFOLD definitions, {} independent assertions", cons.len() - definitions);
}

#[test]
fn omitted_rcfold_has_no_consumers() {
    for (economics, derive_emission) in [(false, false), (true, false), (true, true)] {
        let mut block = compact_test_block();
        block.depth = 30;
        block.economics = economics;
        block.derive_emission = derive_emission;
        let prep = block.preprocessed_trace().unwrap().width;
        let wide = get_symbolic_constraints::<F, _>(&block, prep, 256);
        check_rcfold_projection("block", &wide, block.width());

        let composed = BlockWotsAir { inner: block, n_tx: 1 };
        let prep = composed.preprocessed_trace().unwrap().width;
        let signed = get_symbolic_constraints::<F, _>(&composed, prep, 256);
        check_rcfold_projection("composed block", &signed, composed.width());
    }
}

fn consumer_limb(expr: &SE<F>) -> (usize, usize) {
    let mut reads = HashSet::new();
    let mut stack = vec![expr];
    let mut visited = HashSet::new();
    while let Some(node) = stack.pop() {
        if !visited.insert(std::ptr::from_ref(node)) { continue; }
        match node {
            SE::Variable(v) if matches!(v.entry, Entry::Main { .. }) => {
                for (site, &base) in PERM_BASES.iter().enumerate().skip(3) {
                    if (base..base + PB2).contains(&v.index) {
                        assert_eq!(v.entry, Entry::Main { offset: 0 }, "shared output read on another row");
                        assert!(v.index >= base + 191, "consumer reads an intermediate permutation cell");
                        reads.insert((site, v.index - base - 191));
                    }
                }
            }
            SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } =>
                stack.extend([x.as_ref(), y.as_ref()]),
            SE::Neg { x, .. } => stack.push(x),
            SE::Variable(_) | SE::Constant(_) | SE::IsFirstRow | SE::IsLastRow | SE::IsTransition => {}
        }
    }
    assert_eq!(reads.len(), 1, "expected exactly one logical shared output per consumer");
    reads.into_iter().next().unwrap()
}

fn check_consumer(site: usize, limb: usize, equation: &str, economics: bool) -> &'static str {
    let (family, producer) = match site {
        3 => ("salt0", ".lane3 .salt0"),
        4 => ("salt1", ".lane3 .salt1"),
        6 => ("release", ".lane6 .release"),
        8 => ("executionFold", ".lane4 .digest"),
        9 => ("bridgeFold", ".lane5 .bridge"),
        10 => ("lockFold", ".lane3 .extra"),
        11 => ("keyFold", ".lane6 .key"),
        12 if equation.starts_with("(last *") => ("feeFinal", ".lane3 .fee"),
        12 => ("feeAdvance", ".lane3 .fee"),
        13 => ("owner", ".lane3 .owner"),
        14 => ("message", ".lane4 .message"),
        15 => ("spendDigest", ".lane5 .digest"),
        17 => ("change", ".change"),
        18 => ("expand", ".lane3 .expand"),
        19 => ("messageFold", ".lane4 .wordFold"),
        _ => panic!("unexpected direct consumer of wide site {site}"),
    };
    assert!(economics || !matches!(family, "salt0" | "salt1" | "feeFinal"));
    assert!(limb < if site == 18 { 16 } else { 12 });

    let source = include_str!("../../../formal/Specie/Block/CompactConsumers.lean");
    let clause = |decl| {
        let cases = source.split_once(decl).unwrap().1.split_once("\n\n").unwrap().0;
        let prefix = format!("  | .{family} => ");
        cases.lines().find_map(|line| line.strip_prefix(&prefix)).unwrap()
    };
    assert_eq!(clause("def producer : Family → Producer"), producer);
    let mut expected = clause("def eval (").to_owned();
    while let Some(end) = expected.find(" + i)") {
        let start = expected[..end].rfind('(').unwrap();
        let base: usize = expected[start + 1..end].parse().unwrap();
        expected.replace_range(start..end + " + i)".len(), &(base + limb).to_string());
    }
    assert_eq!(equation, expected, "{family} limb {limb}");
    family
}

#[derive(Default)]
struct RetainedProgram {
    ids: HashMap<String, usize>,
    lines: String,
}

impl RetainedProgram {
    fn node(&mut self, instruction: String) -> usize {
        use std::fmt::Write;
        let next = self.ids.len();
        *self.ids.entry(instruction.clone()).or_insert_with(|| {
            writeln!(self.lines, "{instruction}").unwrap();
            next
        })
    }

    fn expression(&mut self, e: &SE<F>, memo: &mut HashMap<*const SE<F>, usize>) -> usize {
        if let Some(&id) = memo.get(&std::ptr::from_ref(e)) { return id; }
        let instruction = match e {
            SE::Constant(k) => format!("c {}", k.as_canonical_u32()),
            SE::Variable(v) => match v.entry {
                Entry::Main { offset } => {
                    assert!(offset < 2 && (v.index < 2548 || v.index >= 3759));
                    format!("m {offset} {}", v.index)
                }
                Entry::Preprocessed { offset } => {
                    assert!(offset < 2);
                    format!("p {offset} {}", v.index)
                }
                Entry::Public => format!("u {}", v.index),
                _ => panic!("unsupported symbolic variable {:?}", v.entry),
            },
            SE::IsFirstRow => "first".into(),
            SE::IsLastRow => "last".into(),
            SE::IsTransition => "transition".into(),
            SE::Neg { x, .. } => format!("neg {}", self.expression(x, memo)),
            SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
                let op = match e { SE::Add { .. } => "+", SE::Sub { .. } => "-", _ => "*" };
                let a = self.expression(x, memo);
                let b = self.expression(y, memo);
                format!("{op} {a} {b}")
            }
        };
        let id = self.node(instruction);
        memo.insert(std::ptr::from_ref(e), id);
        id
    }

    fn assert_node(&mut self, id: usize) {
        use std::fmt::Write;
        writeln!(self.lines, "= {id}").unwrap();
    }
}

fn check_schedule_bits(compact: &[SE<F>]) {
    const FIRST_FLAG: usize = 3743;
    const FLAGS: usize = 16;
    let boolean = |x: SE<F>| x.clone() * (x - SE::one());
    let first = compact.iter().position(|expr| same(expr, &boolean(col(FIRST_FLAG)), &mut HashSet::new()))
        .expect("first compact request booleanity");
    for i in 0..FLAGS {
        let expected = boolean(col(FIRST_FLAG + i));
        assert!(same(&compact[first + 2 * i], &expected, &mut HashSet::new()), "request bit {i}");
    }

    let source = include_str!("../../../formal/Specie/Block/CompactScheduleComplete.lean");
    let table = source.split_once("def laneFlags : Fin 5 → List Nat\n").unwrap().1
        .split_once("\n\n").unwrap().0;
    let mut flags = Vec::new();
    assert_eq!(table.lines().count(), 5);
    for (lane, line) in table.lines().enumerate() {
        let prefix = format!("  | {lane} => [");
        let entries = line.strip_prefix(&prefix).unwrap().strip_suffix(']').unwrap();
        let columns: Vec<usize> = entries.split(',').map(|s| s.trim().parse().unwrap()).collect();
        let count = columns.iter().fold(SE::zero(), |sum, &j| sum + col(j));
        let index = first + 2 * FLAGS - 1 + lane * (1 + PB2);
        assert!(same(&compact[index], &boolean(count), &mut HashSet::new()), "lane {} count", lane + 3);
        flags.extend(columns);
    }
    flags.sort_unstable();
    assert_eq!(flags, (FIRST_FLAG..FIRST_FLAG + FLAGS).collect::<Vec<_>>());
}

#[test]
fn compact_transports_retained_assertions() {
    use specie_prover::air::block_tx24::compact::{CompactBlockAir, WIDTH_COMPACT};
    use specie_prover::air::block_wots24::CompactBlockWotsAir;

    let plain = BLOCK_WIDTH - PERM_BASES.len() * PB2;
    let physical: Vec<_> = (0..8).map(|lane| plain + lane * PB2).collect();
    let input_start = plain + physical.len() * PB2;
    assert_eq!((plain, physical[3], WIDTH_COMPACT, BLOCK_WIDTH), (1903, 2548, 3759, 6203));
    let lanes = [0, 1, 2, 3, 3, usize::MAX, 6, 3, 4, 5, 3, 6, 3, 3, 4, 5, 6, 7, 3, 4];
    let mut next_scalar = 0;
    let map: Vec<_> = (0..BLOCK_WIDTH).map(|c| {
        if let Some((site, &base)) = PERM_BASES.iter().enumerate().find(|&(_, &b)| (b..b + PB2).contains(&c)) {
            (site != 5).then(|| physical[lanes[site]] + (c - base))
        } else {
            next_scalar += 1;
            Some(next_scalar - 1)
        }
    }).collect();
    assert_eq!(next_scalar, plain);
    let column = |c: usize| {
        if c < BLOCK_WIDTH { map[c].expect("retained assertion reads omitted RCFOLD") }
        else { WIDTH_COMPACT + (c - BLOCK_WIDTH) }
    };
    let compare = |label: &str, economics: bool, record: bool, wide: &[SE<F>], compact: &[SE<F>]| {
        let definitions = |expr: &SE<F>, bases: &[usize]| bases.iter().any(|&b| asserted(expr, b).is_some());
        let old: Vec<_> = wide.iter().enumerate().filter(|(_, e)| !definitions(e, PERM_BASES)).collect();
        assert_eq!(wide.len() - old.len(), PERM_BASES.len() * PB2);
        let mut schedule = 0;
        let mut new = Vec::new();
        let mut counts = [0; 5];
        let mut cross_row = 0;
        for (index, expr) in compact.iter().enumerate() {
            if definitions(expr, &physical) { continue; }
            let mut group = 0;
            let mut next = false;
            let mut auxiliary = false;
            let mut shared = false;
            let mut seen = HashSet::new();
            let mut stack = vec![expr];
            while let Some(node) = stack.pop() {
                if !seen.insert(std::ptr::from_ref(node)) { continue; }
                match node {
                    SE::Variable(v) => match v.entry {
                        Entry::Main { offset } => {
                            next |= offset != 0;
                            auxiliary |= (input_start..WIDTH_COMPACT).contains(&v.index);
                            shared |= (physical[3]..input_start).contains(&v.index);
                            let kind = if v.index >= WIDTH_COMPACT { 4 }
                                else if v.index >= physical[3] { 3 }
                                else if v.index >= plain { 2 }
                                else if v.index >= 1753 { 1 }
                                else { 0 };
                            group = group.max(kind);
                        }
                        Entry::Preprocessed { offset } => next |= offset != 0,
                        _ => {}
                    },
                    SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } =>
                        stack.extend([x.as_ref(), y.as_ref()]),
                    SE::Neg { x, .. } => stack.push(x),
                    SE::Constant(_) | SE::IsFirstRow | SE::IsLastRow | SE::IsTransition => {}
                }
            }
            if auxiliary {
                schedule += 1;
            } else {
                new.push((index, expr, shared));
                counts[group] += 1;
                cross_row += usize::from(next);
            }
        }
        assert_eq!(schedule, 16 * (2 + W2) + 5);
        assert_eq!(compact.len() - schedule - new.len(), physical.len() * PB2);
        assert_eq!(old.len(), new.len(), "{label} retained assertion count");
        let mut consumers = HashSet::new();
        let mut program = RetainedProgram::default();
        let mut memo = HashMap::new();
        for ((i, lhs), (j, rhs, shared)) in old.iter().zip(new) {
            assert!(same_under_map(lhs, rhs, &column, &mut HashSet::new()),
                "{label} wide assertion {i} differs from compact assertion {j}");
            if shared {
                let (site, limb) = consumer_limb(lhs);
                let word = column(PERM_BASES[site] + 191 + limb);
                let family = check_consumer(site, limb, &lean_with_word(rhs, Some(word)), economics);
                assert!(consumers.insert((family, limb)), "duplicate {family} limb {limb}");
                if record {
                    let id = program.node(format!("consumer {family} {limb}"));
                    program.assert_node(id);
                }
            } else if record {
                let id = program.expression(rhs, &mut memo);
                program.assert_node(id);
            }
        }
        if record {
            assert_eq!(old.len(), 5278);
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../formal/extracted/compact_k32_retained.dag");
            if let Some(out) = std::env::var_os("SPECIE_EXPORT_COMPACT_RETAINED") {
                std::fs::write(out, &program.lines).unwrap();
            }
            assert!(std::fs::read_to_string(path).is_ok_and(|recorded| recorded == program.lines),
                "regenerate the Lean retained AIR with SPECIE_EXPORT_COMPACT_RETAINED");
        }
        assert_eq!(consumers.len(), if economics { 184 } else { 148 });
        eprintln!("{label}: {} retained, {counts:?} by region, {cross_row} with successor reads", old.len());
    };

    for (economics, derive_emission) in [(false, false), (true, false), (true, true)] {
        let mut block = compact_test_block();
        block.depth = 30;
        block.economics = economics;
        block.derive_emission = derive_emission;
        let pre = block.preprocessed_trace().unwrap().width;
        compare("block", economics, false, &get_symbolic_constraints::<F, _>(&block, pre, 256),
            &get_symbolic_constraints::<F, _>(&CompactBlockAir(&block), pre, 256));
        let mut signed = BlockWotsAir { inner: block, n_tx: 1 };
        let pre = signed.preprocessed_trace().unwrap().width;
        let wide = get_symbolic_constraints::<F, _>(&signed, pre, 166);
        let compact = get_symbolic_constraints::<F, _>(&CompactBlockWotsAir(&signed), pre, 166);
        let record = economics && derive_emission;
        compare("composed", economics, record, &wide, &compact);
        if record {
            check_schedule_bits(&compact);
            for class in [128, 256, 512] {
                signed.n_tx = class;
                for (expected, actual) in [
                    (&wide, get_symbolic_constraints::<F, _>(&signed, pre, 166)),
                    (&compact, get_symbolic_constraints::<F, _>(&CompactBlockWotsAir(&signed), pre, 166)),
                ] {
                    assert_eq!(expected.len(), actual.len());
                    let mut seen = HashSet::new();
                    for (i, (lhs, rhs)) in expected.iter().zip(&actual).enumerate() {
                        assert!(same(lhs, rhs, &mut seen), "class {class} differs at assertion {i}");
                    }
                }
            }
        }
    }
}

#[test]
fn compact_change_word_matches_lean() {
    use std::fmt::Write;

    let air = compact_test_block();
    let air = specie_prover::air::block_tx24::compact::CompactBlockAir(&air);
    let prep = BaseAir::<F>::preprocessed_trace(&air).unwrap().width;
    let constraints = get_symbolic_constraints::<F, _>(&air, prep, 256);
    let wide = get_symbolic_constraints::<F, _>(air.0, prep, 256);
    let change_base = PERM_BASES[17];
    let change_inputs = check_sites("wide change word", &wide, air.0.width(), &[change_base]);
    for j in 0..W2 {
        let input = if j < 12 { PERM_BASES[16] + 191 + j } else { j };
        assert_eq!(change_inputs[&(change_base, j)], format!("1*c{input}"));
    }
    let change_bool = col(3756) * (col(3756) - SE::one());
    assert!(constraints.iter().any(|e| same(e, &change_bool, &mut HashSet::new())));
    let bases = [3193, 3408];
    let inputs = [3695, 3719];
    let wiring = check_sites(
        "compact change word",
        &constraints,
        BaseAir::<F>::width(&air),
        &bases,
    );
    let mut fields = String::new();
    for ((name, base), input) in ["tagBlock", "changeBlock"]
        .into_iter()
        .zip(bases)
        .zip(inputs)
    {
        for j in 0..W2 {
            assert_eq!(wiring[&(base, j)], format!("1*c{}", input + j));
        }
        writeln!(
            fields,
            "  {name} : RawPermBlock r {base} (fun j => r ({input} + j))"
        )
        .unwrap();
    }
    let pin = |fields: &mut String, name: String, expected: SE<F>| {
        let actual = constraints
            .iter()
            .find(|e| same(e, &expected, &mut HashSet::new()))
            .unwrap_or_else(|| panic!("missing {name}: {}", lean(&expected)));
        writeln!(fields, "  {name} : {} = 0", lean(actual)).unwrap();
    };
    let active = (col(433) - col(724)) * col(435);
    pin(&mut fields, "tagRequest".into(), col(3755) - active.clone());
    pin(
        &mut fields,
        "changeRequest".into(),
        col(3756) - active.clone(),
    );
    for i in 0..W2 {
        let tag_limb = match i {
            0 => SE::from(F::from_canonical_u32(
                specie_prover::digest_w24::DOM_LAST_OUTPUT,
            )),
            1..=11 => SE::zero(),
            _ => col(436 + i - 12),
        };
        pin(
            &mut fields,
            format!("tag{i}"),
            col(3755) * (col(inputs[0] + i) - tag_limb),
        );
    }
    for i in 0..W2 {
        let operand = if i < 12 {
            col(bases[0] + 191 + i)
        } else {
            col(i)
        };
        pin(
            &mut fields,
            format!("change{i}"),
            col(3756) * (col(inputs[1] + i) - operand),
        );
    }
    for i in 0..12 {
        pin(
            &mut fields,
            format!("digest{i}"),
            active.clone() * (col(421 + i) - col(bases[1] + 191 + i)),
        );
    }
    let pilot = include_str!("../../../formal/Specie/Block/CompactChangeWord.lean");
    let start = "structure RowGates (r : Nat → K) : Prop where\n";
    let recorded = pilot
        .split_once(start)
        .unwrap()
        .1
        .split_once("\n\n")
        .unwrap()
        .0;
    assert_eq!(fields.trim_end(), recorded);
    let schedule = include_str!("../../../formal/Specie/Block/CompactSchedule.lean");
    let mut dependencies = String::new();
    pin(&mut dependencies, "change".into(), col(3756) - active);
    for (name, index) in [("digestBool", 3747), ("bridgeBool", 3748)] {
        let f = col(index);
        pin(&mut dependencies, name.into(), f.clone() * (f - SE::one()));
    }
    assert!(schedule.contains(&dependencies), "compact request dependencies differ from Lean");

    let mut bridge_fields = String::new();
    let pre = |offset, index| SE::Variable(SymbolicVariable::new(Entry::Preprocessed { offset }, index));
    let bridge_key = col(719) * (pre(0, 0) + pre(0, 1) + pre(1, 3)) + col(721) * pre(0, 0);
    pin(&mut bridge_fields, "releaseRequest".into(), col(3745) - col(720));
    pin(&mut bridge_fields, "keyRequest".into(), col(3750) - bridge_key);
    let start = "structure Lane6Routing (r pp pn : Nat → K) : Prop where\n";
    assert_eq!(bridge_fields.trim_end(), pilot.split_once(start).unwrap().1.split_once("\n\n").unwrap().0);
    let sc0 = SE::Variable(SymbolicVariable::new(Entry::Preprocessed { offset: 0 }, 0));
    let mut transition_fields = String::new();
    for i in 0..12 {
        let next_owner = SE::Variable(SymbolicVariable::new(Entry::Main { offset: 1 }, 436 + i));
        pin(
            &mut transition_fields,
            format!("owner{i}"),
            SE::IsTransition * ((SE::one() * sc0.clone()) * (next_owner - col(12 + i))),
        );
    }
    let start =
        "structure OwnerTransition (r n : Nat → K) (pp : Nat → K) (transition : K) : Prop where\n";
    assert_eq!(
        transition_fields.trim_end(),
        pilot
            .split_once(start)
            .unwrap()
            .1
            .split_once("\n\n")
            .unwrap()
            .0
    );
}

fn check_routed_inputs(
    constraints: &[SE<F>], expected: &BTreeMap<(usize, usize), String>,
    sites: &[(&str, usize, usize)], input: usize, signature: &str, operands: &str,
    wide_column: impl Fn(usize, usize) -> usize,
) {
    use std::fmt::Write;
    let mut site_bases = String::from("def wideBase : Site → Nat\n");
    let mut operand_def = format!("{signature}\n");
    for &(name, site, flag) in sites {
        writeln!(site_bases, "  | .{name} => {}", PERM_BASES[site]).unwrap();
        let mut inputs = BTreeMap::new();
        for e in constraints {
            let SE::Mul { x, y, .. } = e else { continue };
            if !same(x, &col(flag), &mut HashSet::new()) { continue; }
            let SE::Sub { x: lhs, y: rhs, .. } = &**y else { continue };
            let SE::Variable(v) = &**lhs else { continue };
            if v.entry != (Entry::Main { offset: 0 }) || !(input..input+W2).contains(&v.index) { continue; }
            let (constant, terms) = linear(rhs, &mut HashMap::new());
            let compact_expr = lean_operand(constant, &terms);
            let terms = terms.into_iter().map(|(var, coefficient)| {
                let key = match var { Var::Cell(c) => Var::Cell(wide_column(site, c)), other => other };
                (key, coefficient)
            }).collect();
            assert!(inputs.insert(v.index-input, (compact_expr, text(&(constant, terms)))).is_none());
        }
        assert_eq!(inputs.len(), W2, "input count for logical site {site}");
        for j in 0..W2 {
            let (compact_expr, wide_expr) = &inputs[&j];
            assert_eq!(wide_expr, &expected[&(PERM_BASES[site], j)], "site {site} input {j}");
            if compact_expr != "0" {
                writeln!(operand_def, "  | .{name}, {j} => {compact_expr}").unwrap();
            }
        }
    }
    operand_def.push_str("  | _, _ => 0");
    for (header, expected_def) in [("def operand ", operand_def.as_str()), ("def wideBase ", site_bases.trim_end())] {
        let definition = operands.lines().skip_while(|line| !line.starts_with(header))
            .take_while(|line| !line.is_empty()).collect::<Vec<_>>().join("\n");
        assert_eq!(expected_def, definition, "{header} differs from AIR");
    }
}

#[test]
fn compact_lane3_matches_wide_and_lean() {
    use std::fmt::Write;
    let wide_air = compact_test_block();
    let air = specie_prover::air::block_tx24::compact::CompactBlockAir(&wide_air);
    let prep = air.preprocessed_trace().unwrap().width;
    let constraints = get_symbolic_constraints::<F, _>(&air, prep, 256);
    let lane3 = check_sites("multiplexed lane 3", &constraints, air.width(), &[2548]);
    for j in 0..W2 {
        assert_eq!(lane3[&(2548, j)], format!("1*c{}", 3623 + j));
    }
    let sites = [
        ("salt0", 3, 3743), ("salt1", 4, 3744), ("leaf", 7, 3746),
        ("extra", 10, 3749), ("fee", 12, 3751), ("owner", 13, 3752), ("expand", 18, 3757),
    ];
    let count = sites.iter().fold(SE::zero(), |sum, &(_, _, flag)| sum + col(flag));
    let count_gate = count.clone() * (count - SE::one());
    assert!(constraints.iter().any(|e| same(e, &count_gate, &mut HashSet::new())),
        "missing lane-3 request-count constraint");
    let wide = get_symbolic_constraints::<F, _>(air.0, prep, 256);
    let bases: Vec<_> = sites.iter().map(|&(_, site, _)| PERM_BASES[site]).collect();
    let expected = check_sites("lane 3 logical sites", &wide, air.0.width(), &bases);
    let plain: Vec<_> = (0..air.0.width()).filter(|&j|
        !PERM_BASES.iter().any(|&b| (b..b + PB2).contains(&j))).collect();
    let adapter = include_str!("../../../formal/Specie/Block/CompactLane3Witness.lean");
    let (_, declaration) = adapter.split_once("def wideBases : List Nat :=").expect("Lean wideBases");
    let (_, entries) = declaration.split_once('[').expect("start of wideBases");
    let (entries, _) = entries.split_once(']').expect("end of wideBases");
    let wide_bases: Vec<usize> = entries.split(',').map(|b| b.trim().parse().unwrap()).collect();
    let mut sorted = PERM_BASES.to_vec();
    sorted.sort_unstable();
    assert_eq!(wide_bases, sorted);
    assert_eq!((air.0.width(), PB2, plain.len()), (6203, 215, 1903));
    assert_eq!(plain[1753], 6053, "first K=32 extension column");
    use specie_prover::air::block_tx24::{RELG_HI_COL, RELG_LO_COL};
    assert_eq!((plain[1756], plain[1757]), (RELG_LO_COL, RELG_HI_COL));
    check_routed_inputs(&constraints, &expected, &sites, 3623,
        "def operand (r pp pi : Nat → K) : Site → St",
        include_str!("../../../formal/Specie/Block/CompactLane3Operands.lean"), |_, c| {
            assert!(c < 1753 || c == 1756 || c == 1757, "unsupported block scalar {c}");
            plain[c]
        });

    let mut lane3_fields = String::new();
    for (name, flag) in [("salt0",3743), ("salt1",3744), ("leaf",3746), ("normalFold",3747),
        ("bridgeFold",3748), ("extra",3749), ("fee",3751), ("owner",3752), ("expand",3757)] {
        let mut matches = constraints.iter().filter(|e| matches!(e, SE::Sub { x, .. }
            if same(x, &col(flag), &mut HashSet::new())));
        let gate = matches.next().expect("missing request gate");
        assert!(matches.next().is_none(), "ambiguous request gate at {flag}");
        writeln!(lane3_fields, "  {name} : {} = 0", lean(gate)).unwrap();
    }
    let start = "structure RequestGates (r pp : Nat → K) : Prop where\n";
    let source = include_str!("../../../formal/Specie/Block/CompactLane3.lean");
    let recorded = source.split_once(start).unwrap().1.split_once("\n\n").unwrap().0;
    assert_eq!(lane3_fields.trim_end(), recorded);
}

#[test]
fn compact_downstream_lanes_match_wide_and_lean() {
    use std::fmt::Write;
    let wide_air = compact_test_block();
    let air = specie_prover::air::block_tx24::compact::CompactBlockAir(&wide_air);
    let prep = air.preprocessed_trace().unwrap().width;
    let constraints = get_symbolic_constraints::<F, _>(&air, prep, 256);
    let wide = get_symbolic_constraints::<F, _>(&wide_air, prep, 256);
    let lane4 = [("digest", 8, 3747), ("message", 14, 3753), ("wordFold", 19, 3758)];
    let lane5 = [("bridge", 9, 3748), ("digest", 15, 3754)];
    let lane6 = [("release", 6, 3745), ("key", 11, 3750), ("tag", 16, 3755)];
    let plain: Vec<_> = (0..wide_air.width()).filter(|&j|
        !PERM_BASES.iter().any(|&b| (b..b+PB2).contains(&j))).collect();
    for (sites, base, input, upstream_site, upstream_base, wide_upstream, source) in [
        (&lane4[..], 2763, 3647, 8, 2548, PERM_BASES[7], include_str!("../../../formal/Specie/Block/CompactLane4.lean")),
        (&lane5[..], 2978, 3671, 9, 2548, PERM_BASES[7], include_str!("../../../formal/Specie/Block/CompactLane5.lean")),
        (&lane6[..], 3193, 3695, 6, 1903, PERM_BASES[0], include_str!("../../../formal/Specie/Block/CompactLane6.lean")),
    ] {
        let bases: Vec<_> = sites.iter().map(|&(_, site, _)| PERM_BASES[site]).collect();
        let expected = check_sites("wide logical sites", &wide, wide_air.width(), &bases);
        let physical = check_sites("compact physical lane", &constraints, air.width(), &[base]);
        for j in 0..W2 {
            assert_eq!(physical[&(base,j)], format!("1*c{}", input+j));
        }
        check_routed_inputs(&constraints, &expected, sites, input, "def operand (r : Nat → K) : Site → St",
            source, |site, c| {
                if c < plain.len() { return plain[c]; }
                assert!(site == upstream_site && (upstream_base+191..upstream_base+203).contains(&c), "unexpected upstream cell {c} at site {site}");
                wide_upstream + (c - upstream_base)
            });
        let count = sites.iter().fold(SE::zero(), |sum, &(_, _, flag)| sum + col(flag));
        let count_gate = count.clone() * (count - SE::one());
        assert!(constraints.iter().any(|e| same(e, &count_gate, &mut HashSet::new())));
        let mut fields = String::new();
        for &(name, _, flag) in sites {
            let f = col(flag);
            let boolean = f.clone() * (f - SE::one());
            assert!(constraints.iter().any(|e| same(e, &boolean, &mut HashSet::new())));
            let mut definitions = constraints.iter().filter(|e| matches!(e, SE::Sub { x, .. }
                if same(x, &col(flag), &mut HashSet::new())));
            let gate = definitions.next().expect("missing shared-lane request");
            assert!(definitions.next().is_none());
            writeln!(fields, "  {name} : {} = 0", lean(gate)).unwrap();
        }
        let header = if base == 3193 { "structure RequestGates (r pp pn : Nat → K) : Prop where\n" }
            else { "structure RequestGates (r pp : Nat → K) : Prop where\n" };
        assert_eq!(fields.trim_end(), source.split_once(header).unwrap().1.split_once("\n\n").unwrap().0);
    }
}

#[test]
fn compact_dedicated_layout_and_release_routes_match_lean() {
    use std::fmt::Write;
    let wide_air = compact_test_block();
    let air = specie_prover::air::block_tx24::compact::CompactBlockAir(&wide_air);
    let prep = air.preprocessed_trace().unwrap().width;
    let compact = get_symbolic_constraints::<F, _>(&air, prep, 256);
    let wide = get_symbolic_constraints::<F, _>(&wide_air, prep, 256);
    let compact_bases = [1903, 2118, 2333];
    let actual = check_sites("dedicated compact blocks", &compact, air.width(), &compact_bases);
    let expected = check_sites("wide blocks feeding releases", &wide, wide_air.width(),
        &[PERM_BASES[0], PERM_BASES[1], PERM_BASES[2], PERM_BASES[6]]);
    let lean = include_str!("../../../formal/Specie/Block/CompactDedicated.lean");
    let mut placement = String::new();
    for (i, (name, wide_input, compact_input)) in [
        ("oldNode", 0, 0), ("newNode", 24, 24), ("previousRoot", 1054, 194),
    ].into_iter().enumerate() {
        let base = compact_bases[i];
        let wide_base = PERM_BASES[i];
        for j in 0..W2 {
            assert_eq!(actual[&(base,j)], format!("1*c{}", compact_input+j));
            assert_eq!(expected[&(wide_base,j)], format!("1*c{}", wide_input+j));
        }
        writeln!(placement, "  | .{name} => ⟨{wide_base}, {base}, {wide_input}, {compact_input}⟩").unwrap();
    }
    let table = lean.split_once("def placement : Site → Placement\n").unwrap().1.split_once("\n\n").unwrap().0;
    assert_eq!(placement.trim_end(), table);

    let po_out = compact_bases[0] + 191;
    let wide_po_out = PERM_BASES[0] + 191;
    let nf = 281;
    let wide_nf = 2216;
    let flag = 3745;
    let input = 3695;
    assert!(lean.contains(&format!("def releaseInput (r : Nat → K) (j : Nat) : K :=\n  if j < 12 then r ({po_out}+j) else r ({nf}+(j-12))\n")));
    assert!(lean.contains(&format!("def ReleaseRoutes (r : Nat → K) : Prop :=\n  ∀ j, j < 24 → r {flag} * (r ({input}+j) - releaseInput r j) = 0\n")));
    for j in 0..W2 {
        let (source, wide_source) = if j < 12 { (po_out+j, wide_po_out+j) } else { (nf+j-12, wide_nf+j-12) };
        let route = col(flag) * (col(input+j) - col(source));
        assert!(compact.iter().any(|e| same(e, &route, &mut HashSet::new())), "release input {j}");
        assert_eq!(expected[&(PERM_BASES[6],j)], format!("1*c{wide_source}"));
    }
}
