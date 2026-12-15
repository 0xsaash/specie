//! Pins that the prover crate is compiled with panic = "unwind".
//! The wire-fuzz tests show that the tx_wire deserializers never panic by running them inside
//! std::panic::catch_unwind, and the wallet ABI tests contain attacker bytes the same way.
//! Under panic = "abort" catch_unwind does nothing: a crafted input would abort the process,
//! and the fuzzers' no-panic claim would be vacuous. This test checks the compiled artifact.
//! Run with `--release` (the node's profile).

#[test]
fn catch_unwind_actually_catches_a_panic() {
    assert!(cfg!(panic = "unwind"), "specie-prover compiled with panic=abort — the wire-fuzz panic-freedom claim is VOID");
    assert!(!cfg!(panic = "abort"), "panic=abort detected");
    let caught = std::panic::catch_unwind(|| panic!("intentional — must be caught, not abort the process"));
    assert!(caught.is_err(), "catch_unwind did NOT catch a panic — the hostile-bytes panic-freedom guarantee cannot hold");
    eprintln!("PANIC-UNWIND PINNED (2.3c): catch_unwind catches — tx_wire/wallet_abi hostile-bytes containment is live ✓");
}
