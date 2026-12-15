//! Exports the symbolic constraints of one production Poseidon2 compression block. The Lean
//! equations are generated from this export (ci/lean/perm_gen.py into the generated Lean perm file).
//! The constraints are taken from the real block_tx24 AIR (p3 get_symbolic_constraints), filtered
//! to the 215 constraints of the state rail's old fold permutation whose 24 input lanes are
//! independent cells. They are checked against poseidon2_w24::emit_perm, so the export is its output.
//! The output is the constraint DAG in topological order with block-relative cell and input ids;
//! shared nodes are emitted once. Run with --release; no proving. Set EXTRACT_WRITE=1 to regenerate
//! the golden; otherwise drift fails the test.
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::PrimeField32;
use p3_matrix::Matrix;
use p3_uni_stark::{get_symbolic_constraints, Entry, SymbolicExpression as SE};
use specie_prover::air::block_tx24::{BlockAir, Op};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{emit_perm, Consts24, N2, PB2, W2};
use std::collections::HashMap;

const PO: usize = 72;
const INO: usize = 0;
const NEQ: usize = 215;
const OUTMARK: usize = PO + PB2;

/// Wrapper AIR that runs emit_perm and pins its return value to marker columns.
struct PermOnly {
    c: Consts24,
}
impl BaseAir<F> for PermOnly {
    fn width(&self) -> usize { OUTMARK + N2 }
}
impl<AB: AirBuilder<F = F>> Air<AB> for PermOnly {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let state: [AB::Expr; W2] = core::array::from_fn(|i| l(INO + i));
        let out = emit_perm(b, &self.c, state, PO, &l);
        for (i, o) in out.iter().enumerate() {
            b.assert_eq(o.clone(), l(OUTMARK + i));
        }
    }
}

fn abstract_col(c: usize) -> Option<String> {
    if (INO..INO + W2).contains(&c) { Some(format!("in {}", c - INO)) }
    else if (PO..PO + PB2).contains(&c) { Some(format!("cell {}", c - PO)) }
    else { None }
}

fn emit(e: &SE<F>, out: &mut Vec<String>, seen: &mut HashMap<*const SE<F>, usize>) -> usize {
    let key = e as *const SE<F>;
    if let Some(id) = seen.get(&key) { return *id; }
    let line = match e {
        SE::Variable(v) => match v.entry {
            Entry::Main { offset: 0 } => match abstract_col(v.index) {
                Some(a) => a,
                None => panic!("the exported block touches column {} outside its own cells / inputs", v.index),
            },
            _ => panic!("unexpected variable entry {:?} in a perm-block constraint", v.entry),
        },
        SE::Constant(k) => format!("const {}", k.as_canonical_u32()),
        SE::Add { x, y, .. } => { let (a, b) = (emit(x, out, seen), emit(y, out, seen)); format!("add {a} {b}") }
        SE::Sub { x, y, .. } => { let (a, b) = (emit(x, out, seen), emit(y, out, seen)); format!("sub {a} {b}") }
        SE::Mul { x, y, .. } => { let (a, b) = (emit(x, out, seen), emit(y, out, seen)); format!("mul {a} {b}") }
        SE::Neg { x, .. } => { let a = emit(x, out, seen); format!("neg {a}") }
        SE::IsFirstRow | SE::IsLastRow | SE::IsTransition =>
            panic!("a perm-block constraint is row-selected — the export assumes it holds on every row"),
    };
    let id = out.len();
    out.push(format!("n{id} = {line}"));
    seen.insert(key, id);
    id
}

fn cols(e: &SE<F>, acc: &mut std::collections::BTreeSet<usize>, seen: &mut std::collections::HashSet<*const SE<F>>,
        other: &mut bool) {
    if !seen.insert(e as *const SE<F>) { return; }
    match e {
        SE::Variable(v) => match v.entry {
            Entry::Main { offset: 0 } => { acc.insert(v.index); }
            _ => *other = true,
        },
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => { cols(x, acc, seen, other); cols(y, acc, seen, other) }
        SE::Neg { x, .. } => cols(x, acc, seen, other),
        SE::IsFirstRow | SE::IsLastRow | SE::IsTransition => *other = true,
        SE::Constant(_) => {}
    }
}

#[test]
fn export_poseidon2_perm_equations() {
    let c = Consts24::frozen();
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    let air = BlockAir { c, depth: 2, segs: ops.len(), ops, economics: true, derive_emission: true, height: 0 };
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width).unwrap_or(0);
    let cons = get_symbolic_constraints::<F, _>(&air, prep_w, 256);

    let mut mine: Vec<&SE<F>> = Vec::new();
    for e in &cons {
        let (mut cs, mut seen, mut other) = (Default::default(), Default::default(), false);
        cols(e, &mut cs, &mut seen, &mut other);
        if other || cs.is_empty() { continue; }
        if cs.iter().all(|c| abstract_col(*c).is_some()) && cs.iter().any(|c| (PO..PO + PB2).contains(c)) {
            mine.push(e);
        }
    }
    assert_eq!(mine.len(), NEQ, "expected {NEQ} constraints for the perm block at {PO}, found {}", mine.len());

    let body = |set: &[&SE<F>]| -> String {
        let mut out: Vec<String> = Vec::new();
        let mut seen: HashMap<*const SE<F>, usize> = HashMap::new();
        let mut eqs: Vec<(usize, usize)> = Vec::new();
        for e in set {
            let (lhs, rhs) = match e {
                SE::Sub { x, y, .. } => (x, y),
                _ => panic!("a perm-block constraint is not of the form `value − cell`"),
            };
            let cell = match &**rhs {
                SE::Variable(v) => match (v.entry, abstract_col(v.index)) {
                    (Entry::Main { offset: 0 }, Some(a)) if a.starts_with("cell ") => a[5..].parse::<usize>().unwrap(),
                    _ => panic!("the subtracted term of a perm constraint is not one of the block's cells"),
                },
                _ => panic!("the subtracted term of a perm constraint is not a cell"),
            };
            let id = emit(lhs, &mut out, &mut seen);
            eqs.push((cell, id));
        }
        eqs.sort();
        let cells: Vec<usize> = eqs.iter().map(|(c, _)| *c).collect();
        assert_eq!(cells.len(), NEQ);
        for w in cells.windows(2) { assert!(w[0] < w[1], "two constraints assert the same cell"); }
        let mut t = format!("# nodes {} equations {}\n", out.len(), eqs.len());
        for l in &out { t.push_str(l); t.push('\n'); }
        for (cell, id) in &eqs { t.push_str(&format!("eq {cell} n{id}\n")); }
        t
    };
    let text = body(&mine);

    let direct = get_symbolic_constraints::<F, _>(&PermOnly { c: Consts24::frozen() }, 0, 0);
    let mut dmine: Vec<&SE<F>> = Vec::new();
    let mut dout: Vec<(usize, usize)> = Vec::new();
    for e in &direct {
        let (mut cs, mut seen, mut other) = (Default::default(), Default::default(), false);
        cols(e, &mut cs, &mut seen, &mut other);
        assert!(!other, "the wrapper's constraints must be row-local");
        if cs.iter().any(|c| (OUTMARK..OUTMARK + N2).contains(c)) {
            let (lhs, rhs) = match e {
                SE::Sub { x, y, .. } => (x, y),
                _ => panic!("the return pin is not a difference"),
            };
            let col = |v: &SE<F>| match v {
                SE::Variable(v) => match v.entry {
                    Entry::Main { offset: 0 } => v.index,
                    _ => panic!("the return pin reads a non-main variable"),
                },
                _ => panic!("`emit_perm` returned an expression that is not a single column read"),
            };
            let (a, b) = (col(lhs), col(rhs));
            assert!((PO..PO + PB2).contains(&a), "a returned column is outside the block");
            dout.push((b - OUTMARK, a - PO));
        } else {
            dmine.push(e);
        }
    }
    assert_eq!(dout.len(), N2, "the wrapper did not pin all {N2} returned lanes");
    dout.sort();
    assert_eq!(dmine.len(), NEQ, "the direct `emit_perm` call emitted {} equations, not {NEQ}", dmine.len());

    assert_eq!(text, body(&dmine),
               "block_tx24's compression block is not what `emit_perm` emits at the same base and inputs");

    let mut o = String::from(
        "# AUTO-EXPORTED from block_tx24's symbolic constraints by prover/validity/tests/pq_w24_perm_export.rs — DO NOT EDIT.\n\
         # ONE Poseidon2 compression block (base PO, inputs INO) as p3 gives it: the DAG of every asserted equation,\n\
         # in topological order, with the block's cells made block-relative (`cell k`) and its input lanes abstracted\n\
         # (`in k`). `eq <cell> <node>` means the AIR asserts `node = cell`; `out <i> <cell>` is the block-relative\n\
         # column `emit_perm` RETURNS for output lane `i` (a projection change touches no round equation, so it is\n\
         # exported separately, from the function's return value). The two sets are checked identical to a direct\n\
         # `emit_perm` call at the same base and inputs. Regenerate: EXTRACT_WRITE=1.\n");
    o.push_str(&text);
    for (i, cell) in &dout { o.push_str(&format!("out {i} {cell}\n")); }

    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/poseidon2_perm_equations.txt");
    if std::env::var("EXTRACT_WRITE").is_ok() {
        std::fs::write(path, &o).unwrap();
        eprintln!("wrote perm equations + {} output lanes", dout.len());
    } else {
        let golden = std::fs::read_to_string(path).expect("perm equation export missing — run with EXTRACT_WRITE=1");
        assert_eq!(o, golden, "the exported perm equations drifted — regenerate and re-run ci/lean/perm_gen.py");
    }
}
