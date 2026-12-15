//! Shared harness for the block-AIR differential and interaction tests.
//! Stages a block through trace construction, the native constraint check, and FRI prove+verify,
//! and reports which stage rejected it as one of five distinct outcomes.
//! Only `ConstraintRejected` is soundness evidence and only `Proves` is liveness evidence;
//! refusals by the generator, proof failures and unexpected panics are harness faults.
//! Also provides rejection attribution (row and residual), kill-evidence assertion macros, and a
//! numeric evaluator for symbolic constraints with column-dependency helpers.
#![allow(dead_code)]
use p3_field::AbstractField as _;
use p3_matrix::Matrix as _;
use p3_uni_stark::{check_constraints, prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use specie_prover::air::block_tx24::{self as block, BlockAir};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use p3_uni_stark::{Entry, SymbolicExpression as SE};
use std::collections::HashMap;

/// The distinct result of staging a block: refused, rejected, proof-rejected, panic or proves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    ConstructionRefused(String),
    ConstraintRejected(String),
    ProofRejected,
    UnexpectedPanic(String),
    Proves,
}
impl Outcome {
    pub fn tag(&self) -> &'static str {
        match self {
            Outcome::ConstructionRefused(_) => "construction-refused",
            Outcome::ConstraintRejected(_) => "constraint-rejected",
            Outcome::ProofRejected => "proof-rejected",
            Outcome::UnexpectedPanic(_) => "UNEXPECTED-PANIC",
            Outcome::Proves => "proves",
        }
    }
}

pub fn panic_msg(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<&str>() { return s.to_string(); }
    if let Some(s) = e.downcast_ref::<String>() { return s.clone(); }
    "<non-string panic payload>".to_string()
}

/// Messages the trace generator itself asserts when it refuses to build a block.
pub const KNOWN_REFUSALS: &[&str] = &["n_in must be ≤ MAX_INPUTS", "n_out must be ≤ MAX_OUTPUTS", "n_out must be ≤ 1"];
/// The two constraint-builder assertion shapes that count as a constraint rejection.
pub const CONSTRAINT_ASSERTS: &[&str] = &["constraints had nonzero value on row", "values didn't match on row"];

pub fn classify_construction(e: Box<dyn std::any::Any + Send>) -> Outcome {
    let m = panic_msg(e);
    if KNOWN_REFUSALS.iter().any(|k| m.contains(k)) { Outcome::ConstructionRefused(m) } else { Outcome::UnexpectedPanic(m) }
}
pub fn classify_constraints(e: Box<dyn std::any::Any + Send>) -> Outcome {
    let m = panic_msg(e);
    if CONSTRAINT_ASSERTS.iter().any(|k| m.contains(k)) { Outcome::ConstraintRejected(m) } else { Outcome::UnexpectedPanic(m) }
}
/// Checks a trace natively against any AIR and returns Proves, ConstraintRejected or UnexpectedPanic.
pub fn constraint_outcome<A>(air: &A, trace: &p3_matrix::dense::RowMajorMatrix<F>, pis: &Vec<F>) -> Outcome
where
    A: for<'a> p3_air::Air<p3_uni_stark::DebugConstraintBuilder<'a, F>> + p3_air::BaseAir<F>,
{
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check_constraints(air, trace, pis))) {
        Ok(()) => Outcome::Proves,
        Err(e) => classify_constraints(e),
    }
}
/// True iff the constraints reject the trace; any other panic fails the calling test.
pub fn constraint_rejects<A>(air: &A, trace: &p3_matrix::dense::RowMajorMatrix<F>, pis: &Vec<F>) -> bool
where
    A: for<'a> p3_air::Air<p3_uni_stark::DebugConstraintBuilder<'a, F>> + p3_air::BaseAir<F>,
{
    match constraint_outcome(air, trace, pis) {
        Outcome::ConstraintRejected(_) => true,
        Outcome::Proves => false,
        other => panic!("constraint evaluation: {} — harness fault, not a verdict: {other:?}", other.tag()),
    }
}

/// Runs construction, native check and optional FRI prove+verify; `forge` skips shape asserts.
pub fn stage(air: &BlockAir, build: impl FnOnce() -> (p3_matrix::dense::RowMajorMatrix<F>, Vec<F>) + std::panic::UnwindSafe, forge: bool, prove: bool) -> Outcome {
    let prev = block::set_forge_ignore_caps_for_test(forge);
    let built = std::panic::catch_unwind(build);
    block::set_forge_ignore_caps_for_test(prev);
    let (trace, pis) = match built { Ok(x) => x, Err(e) => return classify_construction(e) };
    if let Err(e) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check_constraints(air, &trace, &pis))) {
        return classify_constraints(e);
    }
    if !prove { return Outcome::Proves; }
    let cfg = make_config();
    let db = trace.height().trailing_zeros() as usize;
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, air, db).unwrap();
        let proof = prove_with_preprocessed(&cfg, air, trace, &pis, Some(&pd));
        verify_with_preprocessed(&cfg, air, &proof, &pis, Some(&vk)).is_ok()
    }));
    match r { Ok(true) => Outcome::Proves, Ok(false) => Outcome::ProofRejected, Err(e) => Outcome::UnexpectedPanic(panic_msg(e)) }
}

/// Fails unless a valid block reached Proves, naming the stage that rejected it.
pub fn assert_proves(label: &str, o: Outcome) {
    assert!(o == Outcome::Proves, "{label} must PROVE — a valid block the AIR rejects is a liveness hole; outcome: {} {:?}", o.tag(), o);
}
/// Fails unless the constraints rejected the block with a witness present.
pub fn assert_constraint_rejected(label: &str, o: Outcome) {
    match &o {
        Outcome::ConstraintRejected(_) => {}
        Outcome::Proves => panic!("{KILL_EVIDENCE}: the forged input was ACCEPTED — {label}: PROVED — soundness hole"),
        Outcome::ConstructionRefused(m) => panic!("{label}: only the honest generator refuses it ({m}) — no constraint-level evidence; supply an adversarial witness"),
        Outcome::ProofRejected => panic!("{label}: constraints held natively but the proof failed to verify — harness fault"),
        Outcome::UnexpectedPanic(m) => panic!("{label}: unexpected panic — harness fault, not a verdict: {m}"),
    }
}

/// Parses a constraint rejection into the (row, residual) where the gate fired.
pub fn rejection_site(o: &Outcome) -> Option<(usize, u64)> {
    let m = match o { Outcome::ConstraintRejected(m) => m, _ => return None };
    let row: usize = m.split("on row ").nth(1)?
        .split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()?;
    let residual = if let Some(t) = m.split("left: ").nth(1) {
        let a: u64 = t.split_whitespace().next()?.parse().ok()?;
        let b: u64 = m.split("right: ").nth(1)?.split_whitespace().next()?.parse().ok()?;
        (a + P_KOALA - b % P_KOALA) % P_KOALA
    } else {
        let rest = m.split("on row ").nth(1)?;
        let (x, y) = rest.split_once(" != ")?;
        let a: u64 = x.rsplit(": ").next()?.trim().parse().ok()?;
        let b: u64 = y.split_whitespace().next()?.parse().ok()?;
        (a + P_KOALA - b % P_KOALA) % P_KOALA
    };
    Some((row, residual))
}
/// The KoalaBear field modulus.
pub const P_KOALA: u64 = 2_130_706_433;
/// Returns -k as the field element a gate residual carries.
pub fn minus(k: u64) -> u64 { (P_KOALA - k % P_KOALA) % P_KOALA }

/// Requires rejection at an exact row and residual derived from the forgery.
pub fn assert_rejected_at(label: &str, o: Outcome, row: usize, residual: u64) {
    assert_constraint_rejected(label, o.clone());
    let (r, v) = rejection_site(&o).expect("a ConstraintRejected message always carries a row");
    let msg = match &o { Outcome::ConstraintRejected(m) => m.clone(), _ => unreachable!() };
    assert!(
        (r, v) == (row, residual),
        "{label}: rejected, but NOT where the forgery owes it — expected row {row} residual {residual} \
         (= {} as a shortfall), observed row {r} residual {v} (= {} as a shortfall). The gate's own line \
         is in: {msg}",
        minus(residual), minus(v));
}

/// Token a failing guard prints when a forged input was accepted; mutation runners require it.
pub const KILL_EVIDENCE: &str = "MUTATION-KILL-EVIDENCE";
#[allow(unused_macros)]
macro_rules! assert_unprovable {
    ($accepted:expr, $($arg:tt)+) => {{
        let accepted: bool = $accepted;
        assert!(!accepted, "{}: the forged input was ACCEPTED — {}", $crate::common::KILL_EVIDENCE, format!($($arg)+));
    }};
}
#[allow(unused_imports)]
pub(crate) use assert_unprovable;
#[allow(unused_macros)]
macro_rules! assert_rejects {
    ($rejected:expr, $($arg:tt)+) => {{
        let rejected: bool = $rejected;
        assert!(rejected, "{}: the forged input was ACCEPTED (every constraint held) — {}", $crate::common::KILL_EVIDENCE, format!($($arg)+));
    }};
}
#[allow(unused_imports)]
pub(crate) use assert_rejects;
#[allow(unused_macros)]
macro_rules! assert_constraint_rejected_fmt {
    ($outcome:expr, $($arg:tt)+) => {{
        $crate::common::assert_constraint_rejected(&format!($($arg)+), $outcome);
    }};
}
#[allow(unused_imports)]
pub(crate) use assert_constraint_rejected_fmt;


/// One evaluation window: two main rows, two preprocessed rows and the public inputs.
pub struct Window<'a> {
    pub local: &'a [F],
    pub next: &'a [F],
    pub prep_local: &'a [F],
    pub prep_next: &'a [F],
    pub pis: &'a [F],
    pub is_first: bool,
    pub is_last: bool,
    pub is_transition: bool,
}

/// Evaluates a symbolic constraint on one window, memoised per node; the memo is valid for one row.
pub fn ev(e: &SE<F>, w: &Window<'_>, memo: &mut HashMap<*const SE<F>, F>) -> F {
    let key = e as *const SE<F>;
    if let Some(v) = memo.get(&key) {
        return *v;
    }
    let v = ev_raw(e, w, memo);
    memo.insert(key, v);
    v
}

fn ev_raw(e: &SE<F>, w: &Window<'_>, memo: &mut HashMap<*const SE<F>, F>) -> F {
    match e {
        SE::Constant(c) => *c,
        SE::IsFirstRow => F::from_bool(w.is_first),
        SE::IsLastRow => F::from_bool(w.is_last),
        SE::IsTransition => F::from_bool(w.is_transition),
        SE::Variable(v) => match v.entry {
            Entry::Main { offset: 0 } => w.local[v.index],
            Entry::Main { offset: _ } => w.next[v.index],
            Entry::Preprocessed { offset: 0 } => w.prep_local[v.index],
            Entry::Preprocessed { offset: _ } => w.prep_next[v.index],
            Entry::Public => w.pis[v.index],
            other => panic!("the AIR read a {other:?} entry, which this evaluator cannot supply"),
        },
        SE::Add { x, y, .. } => ev(x, w, memo) + ev(y, w, memo),
        SE::Sub { x, y, .. } => ev(x, w, memo) - ev(y, w, memo),
        SE::Mul { x, y, .. } => ev(x, w, memo) * ev(y, w, memo),
        SE::Neg { x, .. } => -ev(x, w, memo),
    }
}

/// Collects the main-trace columns a constraint reads, using a visited set over shared nodes.
pub fn columns_read_memo(
    e: &SE<F>,
    out: &mut std::collections::BTreeSet<usize>,
    seen: &mut std::collections::HashSet<*const SE<F>>,
) {
    if !seen.insert(e as *const SE<F>) {
        return;
    }
    match e {
        SE::Variable(v) => {
            if let Entry::Main { .. } = v.entry {
                out.insert(v.index);
            }
        }
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
            columns_read_memo(x, out, seen);
            columns_read_memo(y, out, seen);
        }
        SE::Neg { x, .. } => columns_read_memo(x, out, seen),
        SE::Constant(_) | SE::IsFirstRow | SE::IsLastRow | SE::IsTransition => {}
    }
}

/// Collects the main columns one constraint reads, with a fresh visited set.
pub fn columns_read(e: &SE<F>, out: &mut std::collections::BTreeSet<usize>) {
    let mut seen = std::collections::HashSet::new();
    columns_read_memo(e, out, &mut seen);
}

/// True iff the constraint reads any main column outside `inside`; memoises the answer per node.
pub fn reads_outside(
    e: &SE<F>,
    inside: &[bool],
    memo: &mut std::collections::HashMap<*const SE<F>, bool>,
) -> bool {
    let key = e as *const SE<F>;
    if let Some(v) = memo.get(&key) {
        return *v;
    }
    let v = match e {
        SE::Variable(var) => match var.entry {
            Entry::Main { .. } => !inside.get(var.index).copied().unwrap_or(false),
            _ => false,
        },
        SE::Add { x, y, .. } | SE::Sub { x, y, .. } | SE::Mul { x, y, .. } => {
            let a = reads_outside(x, inside, memo);
            let b = reads_outside(y, inside, memo);
            a || b
        }
        SE::Neg { x, .. } => reads_outside(x, inside, memo),
        SE::Constant(_) | SE::IsFirstRow | SE::IsLastRow | SE::IsTransition => false,
    };
    memo.insert(key, v);
    v
}
