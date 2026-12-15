//! Shared outcome classification for fold-level negative tests.
//! A composition or fold-step attempt ends in exactly one outcome. Only the outcomes a test names
//! count as the rejection it claims; any other panic or error is a harness fault, never a pass.
//! Also holds the mutation-kill evidence token and the producer fee accounting shared by fixtures.
#![allow(dead_code)]
use std::any::Any;

/// How a fold attempt ended: weld conflict, typed error, bad proof, panic, or success.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FoldOutcome {
    WitnessConflict(String),
    TypedReject(String),
    ProofRejected,
    UnexpectedPanic(String),
    Proves,
}
impl FoldOutcome {
    pub fn tag(&self) -> &'static str {
        match self {
            FoldOutcome::WitnessConflict(_) => "witness-conflict (copy-constraint weld)",
            FoldOutcome::TypedReject(_) => "typed-reject",
            FoldOutcome::ProofRejected => "proof-rejected",
            FoldOutcome::UnexpectedPanic(_) => "UNEXPECTED-PANIC",
            FoldOutcome::Proves => "proves",
        }
    }
}

pub fn panic_msg(e: Box<dyn Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<&str>() { return s.to_string(); }
    if let Some(s) = e.downcast_ref::<String>() { return s.clone(); }
    "<non-string panic payload>".to_string()
}
/// plonky2's panic text for a connected partition receiving two different values.
pub const WITNESS_CONFLICT: &str = "was set twice with different values";

/// Classifies a caught attempt as proved, proof-rejected, typed error, weld conflict or panic.
pub fn classify<T, E: std::fmt::Debug>(r: Result<Result<T, E>, Box<dyn Any + Send>>, verify: impl FnOnce(T) -> bool) -> FoldOutcome {
    match r {
        Ok(Ok(v)) => if verify(v) { FoldOutcome::Proves } else { FoldOutcome::ProofRejected },
        Ok(Err(e)) => FoldOutcome::TypedReject(format!("{e:?}")),
        Err(p) => {
            let m = panic_msg(p);
            if m.contains(WITNESS_CONFLICT) { FoldOutcome::WitnessConflict(m) } else { FoldOutcome::UnexpectedPanic(m) }
        }
    }
}
/// Runs a builder that panics on rejection and classifies the result.
pub fn classify_build<T>(f: impl FnOnce() -> T + std::panic::UnwindSafe) -> FoldOutcome {
    let prev = std::panic::take_hook();
    if std::env::var("SPECIE_CLASSIFY_LOUD").is_err() { std::panic::set_hook(Box::new(|_| {})); }
    let r = std::panic::catch_unwind(f);
    std::panic::set_hook(prev);
    match r {
        Ok(_) => FoldOutcome::Proves,
        Err(p) => { let m = panic_msg(p); if m.contains(WITNESS_CONFLICT) { FoldOutcome::WitnessConflict(m) } else { FoldOutcome::UnexpectedPanic(m) } }
    }
}
pub fn assert_outcome(label: &str, got: &FoldOutcome, want: &str) {
    let evidence = if want != "proves" && got.tag() == "proves" { format!("{KILL_EVIDENCE}: the forged input was ACCEPTED — ") } else { String::new() };
    assert!(got.tag() == want, "{evidence}{label}: expected outcome '{want}', got '{}' — {got:?}", got.tag());
}

/// Token a guard logs only if the forged input was accepted; kill counting requires it.
pub const KILL_EVIDENCE: &str = "MUTATION-KILL-EVIDENCE";
/// Fails with the kill-evidence token iff the forged input was accepted.
#[allow(unused_macros)]
macro_rules! assert_unprovable {
    ($accepted:expr, $($arg:tt)+) => {{
        let accepted: bool = $accepted;
        assert!(!accepted, "{}: the forged input was ACCEPTED — {}", $crate::common::KILL_EVIDENCE, format!($($arg)+));
    }};
}
#[allow(unused_imports)]
pub(crate) use assert_unprovable;
/// Fails with the kill-evidence token iff every constraint held on the forged input.
#[allow(unused_macros)]
macro_rules! assert_rejects {
    ($rejected:expr, $($arg:tt)+) => {{
        let rejected: bool = $rejected;
        assert!(rejected, "{}: the forged input was ACCEPTED (every constraint held) — {}", $crate::common::KILL_EVIDENCE, format!($($arg)+));
    }};
}
#[allow(unused_imports)]
pub(crate) use assert_rejects;


/// Floating output of a transaction: inputs minus realized fee minus security fee.
pub fn net_out(height: u64, sum_in: u64, rfee: u64) -> u64 {
    sum_in - rfee - specie_prover::state_machine::sec_fee(height, sum_in)
}

/// Required coinbase output total: emission, per-transaction security fees and release fees.
pub fn coinbase_total(height: u64, emission: u64, tx_sum_ins: &[u64], n_releases: u64) -> u64 {
    let sec: u64 = tx_sum_ins.iter().map(|&s| specie_prover::state_machine::sec_fee(height, s)).sum();
    emission + sec + specie_prover::state_machine::F_FEE * n_releases
}

/// Asserts a fixture input pays a nonzero security fee.
pub fn assert_sec_is_exercised(height: u64, sum_in: u64) {
    assert!(specie_prover::state_machine::sec_fee(height, sum_in) > 0,
        "fixture input {sum_in} at height {height} rounds to a ZERO security fee — price it above the \
         threshold or the case cannot distinguish a producer that charges the fee from one that omits it");
}
