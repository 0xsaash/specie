//! Mechanized check that every state field of each committed-leaf component AIR is welded in.
//! Every declared field column must be referenced by at least one evaluated constraint, i.e. bound
//! into the leaf hash. A field referenced by no constraint is free and forgeable: a prover could set
//! it to anything without moving the committed leaf, so a field that escapes the hash escapes the
//! changed/unchanged welds too. Transition components (registry transition, balance weld, mint
//! commitment) get the same rule for their witness columns.
//! Runs the symbolic builder only (no proving), so it is a fast per-commit gate. The resulting census
//! is diffed against the golden `formal/extracted/component_field_coverage.txt`; regenerate an
//! intended change with `EXTRACT_WRITE=1`.

use p3_air::BaseAir;
use p3_matrix::Matrix as _;
use p3_uni_stark::{get_symbolic_constraints, Entry, SymbolicExpression as SE, SymbolicVariable};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Consts24;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::ops::Range;
use std::rc::Rc;

fn cols(e: &SE<F>, seen: &mut HashSet<*const SE<F>>, set: &mut BTreeSet<usize>) {
    match e {
        SE::Variable(SymbolicVariable { entry: Entry::Main { .. }, index, .. }) => { set.insert(*index); }
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => { visit(x, seen, set); visit(y, seen, set); }
        SE::Neg { x, .. } => visit(x, seen, set),
        _ => {}
    }
}
fn visit(x: &Rc<SE<F>>, seen: &mut HashSet<*const SE<F>>, set: &mut BTreeSet<usize>) {
    if seen.insert(Rc::as_ptr(x)) { cols(x, seen, set); }
}
fn per_col_refcount(cons: &[SE<F>]) -> BTreeMap<usize, usize> {
    let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
    for e in cons {
        let mut set = BTreeSet::new();
        let mut seen = HashSet::new();
        cols(e, &mut seen, &mut set);
        for col in set { *counts.entry(col).or_default() += 1; }
    }
    counts
}

fn census(name: &str, cons: &[SE<F>], leaf: Range<usize>, fields: &[(&str, Range<usize>)]) -> String {
    let counts = per_col_refcount(cons);
    let mut out = format!("== {name} ({} constraints) ==\n", cons.len());
    for (fname, range) in fields {
        let mut mn = usize::MAX;
        for col in range.clone() {
            let n = counts.get(&col).copied().unwrap_or(0);
            assert!(n > 0, "{name}: FIELD `{fname}` column {col} is UNCONSTRAINED (referenced by 0 constraints) \
                — a free, forgeable leaf field. It must be bound into the leaf hash.");
            mn = mn.min(n);
        }
        out += &format!("  {fname:<12} cols {:>2}..{:<2}  min-refs {mn}\n", range.start, range.end);
    }
    for col in leaf.clone() {
        assert!(counts.get(&col).copied().unwrap_or(0) > 0, "{name}: leaf hash output column {col} is UNCONSTRAINED");
    }
    out += &format!("  leaf(output)  cols {:>2}..{:<2}  bound\n", leaf.start, leaf.end);
    out
}

fn census_fields(name: &str, cons: &[SE<F>], fields: &[(&str, Range<usize>)]) -> String {
    let counts = per_col_refcount(cons);
    let mut out = format!("== {name} ({} constraints) ==\n", cons.len());
    for (fname, range) in fields {
        let mut mn = usize::MAX;
        for col in range.clone() {
            let n = counts.get(&col).copied().unwrap_or(0);
            assert!(n > 0, "{name}: FIELD `{fname}` column {col} is UNCONSTRAINED (referenced by 0 constraints) \
                — a free, forgeable transition field. It must be bound into the transition relation.");
            mn = mn.min(n);
        }
        out += &format!("  {fname:<12} cols {:>3}..{:<3}  min-refs {mn}\n", range.start, range.end);
    }
    out
}

fn cons_of<A>(air: &A) -> Vec<SE<F>>
where A: p3_air::Air<p3_uni_stark::SymbolicAirBuilder<F>> + BaseAir<F> {
    let prep_w = BaseAir::<F>::preprocessed_trace(air).map(|m| m.width()).unwrap_or(0);
    get_symbolic_constraints::<F, _>(air, prep_w, 256)
}

#[test]
fn component_leaf_field_census() {
    use specie_prover::air::registry_leaf24::RegistryLeaf24Air;
    use specie_prover::air::nullifier_leaf_hash24::NullifierLeafHash24Air;
    let c = Consts24::frozen();

    let mut report = String::from("# Component leaf-field census (SOUNDNESS-ASSURANCE-PLAN 1.2)\n\
        # Every committed leaf FIELD column must be referenced by >= 1 constraint (bound into the leaf hash).\n\
        # A field with 0 refs = a free, forgeable field. Regenerate with EXTRACT_WRITE=1.\n\n");

    let rl = RegistryLeaf24Air { c: c.clone() };
    report += &census("registry_leaf24", &cons_of(&rl), 43..55, &[
        ("chain_id", 0..12), ("anchor", 12..24), ("mono", 24..26), ("balance", 26..30),
        ("next_value", 30..42), ("next_index", 42..43),
    ]);
    report += "\n";

    let nl = NullifierLeafHash24Air { c: c.clone() };
    report += &census("nullifier_leaf_hash24", &cons_of(&nl), 25..37, &[
        ("v", 0..12), ("next_value", 12..24), ("next_index", 24..25),
    ]);
    report += "\n";

    use specie_prover::air::registry_transition24::RegistryTransition24Air;
    use specie_prover::air::balance_weld24::BalanceWeld24Air;

    let rt = RegistryTransition24Air { c: c.clone() };
    report += &census_fields("registry_transition24", &cons_of(&rt), &[
        ("active", 0..1), ("cnt", 1..2), ("bit", 2..3),
        ("old_node", 3..15), ("new_node", 15..27), ("sibling", 27..39),
    ]);
    report += "\n";

    let bw = BalanceWeld24Air;
    report += &census_fields("balance_weld24", &cons_of(&bw), &[
        ("bal_old_bits", 0..64), ("bal_new_bits", 64..128), ("amount_bits", 128..160), ("carry", 160..164),
    ]);
    report += "\n";

    use specie_prover::air::mint_commitment24::MintCommitment24Air;
    let mc = MintCommitment24Air { c: c.clone() };
    report += &census_fields("mint_commitment24", &cons_of(&mc), &[
        ("chain_id", 0..12), ("mint_selector", 12..13), ("dest", 13..25), ("nonce", 25..37),
    ]);

    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/component_field_coverage.txt");
    if std::env::var("EXTRACT_WRITE").is_ok() {
        std::fs::write(path, &report).expect("write census golden");
        eprintln!("wrote {path}");
    } else {
        let golden = std::fs::read_to_string(path).unwrap_or_default();
        assert_eq!(report, golden, "component field census DRIFTED from the golden — regenerate with EXTRACT_WRITE=1 \
            after confirming the change is intended (a dropped field-binding is a forgeable-field bug)");
        eprintln!("component field census: matches golden ✓");
    }
    eprint!("{report}");
}
