//! Checks the balance-weld direction obligation of the bridge lock and release compositions.
//! balance_weld24 serves both the lock credit and the release debit through its is_debit public
//! input; the composition must pin that bit to the operation, or the prover chooses the direction.
//! Each negative builds every component proof honestly for the forged direction, so only the
//! direction weld can reject, and the rejection must be a copy-constraint (witness) conflict.
//! Cases: a release proven as a credit, a lock proven as a debit, a lock over-credited by one
//! atom, and a lock whose credited amount is decoupled from the lock pair. Honest controls run
//! first. Dev FRI config; several component STARKs plus a composition each.
mod common;
use common::*;
use specie_fold::testkit::{build_lock_op_debited_for_test, build_lock_op_on, build_lock_op_amount_decoupled_for_test, build_lock_op_overcredited_for_test, build_release_debit_side_credited_for_test, build_release_debit_side_on};
use specie_prover::poseidon2_w24::ZERO12;
use specie_prover::registry_w24::{word_of, Registry};

fn funded_registry() -> (Registry, [p3_koala_bear::KoalaBear; 12]) {
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 500_000).unwrap();
    (reg, cid)
}

#[test]
fn release_debit_proven_as_credit_is_a_witness_conflict() {
    let (reg, cid) = funded_registry();
    let gross = 250_000u64;
    let mut rh = reg.clone();
    let ((data, proof), _, _) = build_release_debit_side_on(&mut rh, &cid, gross);
    assert!(data.verify(proof).is_ok(), "control: honest release debit composes");
    assert_eq!(rh.leaves[&rh.index_of(&cid).unwrap()].balance, 250_000, "control debited the reserve");
    let got = classify_build(|| build_release_debit_side_credited_for_test(&reg, &cid, gross));
    assert_outcome("release debit proven as a credit (reserve grows while net is minted)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: a release cannot be proven as a credit — rejected by the direction weld");
}

#[test]
fn lock_proven_as_debit_is_a_witness_conflict() {
    let (reg, cid) = funded_registry();
    let a_lock = 100_000u64;
    let (dest, nonce) = (word_of(0x0DE5), word_of(0x0ACE));
    let mut rh = reg.clone();
    let ((data, proof), _, _, _) = build_lock_op_on(&mut rh, &cid, 1, &dest, &nonce, a_lock, &ZERO12, 1);
    assert!(data.verify(proof).is_ok(), "control: honest lock composes");
    assert_eq!(rh.leaves[&rh.index_of(&cid).unwrap()].balance, 600_000, "control credited the reserve");
    let got = classify_build(|| build_lock_op_debited_for_test(&reg, &cid, 1, &dest, &nonce, a_lock, &ZERO12, 1));
    assert_outcome("lock proven as a debit", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: a lock cannot be proven as a debit — rejected by the direction weld");
}

/// An over-credited lock has no valid balance-weld proof, so the composition cannot be built.
#[test]
fn lock_over_credit_is_unprovable() {
    let (reg, cid) = funded_registry();
    let a_lock = 100_000u64;
    let (dest, nonce) = (word_of(0x0DE5), word_of(0x0ACE));
    let mut rh = reg.clone();
    let ((data, proof), _, _, _) = build_lock_op_on(&mut rh, &cid, 1, &dest, &nonce, a_lock, &ZERO12, 1);
    assert!(data.verify(proof).is_ok(), "control: honest lock composes");
    let got = classify_build(|| build_lock_op_overcredited_for_test(&reg, &cid, 1, &dest, &nonce, a_lock, 1, &ZERO12, 1));
    match &got {
        common::FoldOutcome::UnexpectedPanic(m) if m.contains("balance weld verifies natively") => {}
        common::FoldOutcome::Proves => panic!("{}: lock over-credit (reserve += a_lock + 1) — the forged input was ACCEPTED", common::KILL_EVIDENCE),
        other => panic!("lock over-credit: expected the balance-weld component refusal, got {other:?}"),
    }
    eprintln!("NEG ok: an over-credited lock cannot be composed — the balance_weld24 component has no valid proof");
}

/// A lock crediting more than its lock pair's amount is rejected by the amount weld.
#[test]
fn lock_amount_decoupled_from_lock_pair_is_a_witness_conflict() {
    let (reg, cid) = funded_registry();
    let a_lock = 100_000u64;
    let (dest, nonce) = (word_of(0x0DE5), word_of(0x0ACE));
    let got = classify_build(|| build_lock_op_amount_decoupled_for_test(&reg, &cid, 1, &dest, &nonce, a_lock, 1, &ZERO12, 1));
    assert_outcome("lock amount decoupled (reserve += a_lock + 1, balance proof of a_lock + 1, lock pair a_lock)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: a lock cannot credit more than its lock pair's a_lock — rejected by the amount weld");
}
