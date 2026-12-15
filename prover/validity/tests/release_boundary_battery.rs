//! Boundary battery for the bridge release accounting path (cheap tier, no proving).
//! `apply_releases_12` is the native reserve-debit and nullifier-splice reference, mirrored by C++
//! `bridge_release.hpp::apply_releases`. This file pins the exact edges where its verdict flips:
//! balance equal to the gross, one below it, amounts at 2^32-1, a duplicate nullifier as a reject
//! control, and adjacent nullifiers. It is a fixed list of cases, not a fuzzer.
//! Not yet covered: promoting these edges into the cross-language KAT file, and a fold-prove test of a
//! block mixing an ordinary tx with a release.

use specie_prover::bridge_release::{apply_releases_12, Release12, ReleaseError};
use specie_prover::nullifier_w24::{word_of, Nullifier};
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::registry_w24::Registry;

const H_APPLY: u64 = specie_prover::state_machine::AGG_LAG + 1;

fn run(balance: u64, cid: &Word12, releases: &[Release12]) -> Result<(), ReleaseError> {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    reg.register(cid, &ZERO12).unwrap();
    if balance > 0 {
        reg.credit(cid, balance).unwrap();
    }
    let mut nf = Nullifier::seeded();
    apply_releases_12(&c, &mut reg, &mut nf, releases, H_APPLY)
}

#[test]
fn release_boundary_battery() {
    let cid = word_of(0xC1);
    let mk = |amount: u64, nf: u32| Release12 { chain_id: cid, amount, nf: word_of(nf) };

    assert!(
        run(250_000, &cid, &[mk(250_000, 1)]).is_ok(),
        "balance == gross: reserve drains exactly to zero, must ACCEPT"
    );

    assert!(
        run(250_000, &cid, &[mk(150_000, 10), mk(100_000, 11)]).is_ok(),
        "balance == Σreleases (two ops, same chain): must ACCEPT"
    );

    assert_eq!(
        run(249_999, &cid, &[mk(250_000, 2)]),
        Err(ReleaseError::ReserveUnderflow),
        "balance == gross-1: one unit short, must ReserveUnderflow"
    );

    const RETIRED_MIN_INITIAL_LOCK: u64 = 210_000;
    assert!(
        run(RETIRED_MIN_INITIAL_LOCK, &cid, &[mk(10_000, 3)]).is_ok(),
        "balance == the retired bond: must ACCEPT"
    );
    assert!(
        run(RETIRED_MIN_INITIAL_LOCK - 1, &cid, &[mk(10_000, 4)]).is_ok(),
        "balance one unit BELOW the retired bond must now ACCEPT — the reserve covers the gross"
    );

    let big = (1u64 << 32) - 1;
    assert!(
        run(big, &cid, &[mk(big, 5)]).is_ok(),
        "gross == 2^32-1: max pre-overflow amount must ACCEPT with no wrap"
    );

    assert_eq!(
        run(300_000, &cid, &[mk(10_000, 6), mk(10_000, 6)]),
        Err(ReleaseError::ReplayedNullifier),
        "CONTROL: duplicate nf in one block must be ReplayedNullifier"
    );

    assert!(
        run(300_000, &cid, &[mk(10_000, 100), mk(10_000, 101)]).is_ok(),
        "adjacent nfs (k, k+1): distinct members, both splice, must ACCEPT"
    );
}
