//! Pins that the build unwinds on panic instead of aborting.
//! The bridge-in defense against hostile wrap verifying-key bytes runs the deserialization and
//! verification inside std::panic::catch_unwind. Under panic = "abort" that defense does nothing:
//! a crafted length prefix would abort the process and let a peer take the node down.
//! The test asserts the cfg and then catches a real panic, so the compiled artifact proves it.
//! Under abort the test binary aborts, which also turns CI red. Run it with --release, the profile
//! the node's static library links. ci/check_panic_unwind.sh guards the source-level setting.

#[test]
fn catch_unwind_actually_catches_a_panic() {
    assert!(cfg!(panic = "unwind"), "fold/specie-fold compiled with panic=abort — the catch_unwind DoS defense is VOID");
    assert!(!cfg!(panic = "abort"), "panic=abort detected");

    let caught = std::panic::catch_unwind(|| {
        panic!("intentional — the defense depends on this being caught, not aborting the process");
    });
    assert!(caught.is_err(), "catch_unwind did NOT catch a panic — the wrap-VK DoS defense cannot work");
    eprintln!("PANIC-UNWIND PINNED (2.3c): catch_unwind catches — the wrap-VK deser DoS defense is live ✓");
}
