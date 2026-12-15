//! Negative tests for the indexed-insert composition welds in nullifier and register folds.
//! Each case builds every component proof honestly for a malicious internal choice, so only the
//! composition weld can reject; the rejection must be a copy-constraint failure (`witness-conflict`),
//! never an arbitrary panic. Honest controls run first. The release mutation runner removes each weld
//! in turn and these tests must then fail.
//! Cases: wrong successor (value, and separately index), occupied destination, wrong index,
//! skipped slot, forged predecessor opening, and a two-step ordering corruption plus replay.
//! One field is forged per witness so each weld is the sole rejector.
//! Dev config; several component STARKs plus a composition each (minutes), so full tier only.
mod common;
use common::*;
use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use specie_fold::testkit::{build_release_nullifier_side_malicious, build_release_nullifier_side_on, compose_register_malicious24, compose_register_occupied_destination24, compose_register_scenario24, compose_register_wrong_index24, NullMalice, RegMalice};
use specie_prover::nullifier_w24::{nf_key, word_lt_12, Nullifier};
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::registry_w24::{word_of, Registry};

fn w(x: u32) -> Word12 { core::array::from_fn(|i| KoalaBear::from_canonical_u32(x + i as u32)) }

fn abc(c: &Consts24, cid: &Word12) -> (Nullifier, Word12, Word12, Word12) {
    let mut q = Nullifier::seeded();
    let mut nfs = vec![w(0x1000), w(0x2000), w(0x3000), w(0x4000), w(0x5000)];
    nfs.sort_by(|x, y| if word_lt_12(&nf_key(c, cid, x), &nf_key(c, cid, y)) { core::cmp::Ordering::Less } else { core::cmp::Ordering::Greater });
    let (a, b, cc) = (nfs[0], nfs[1], nfs[2]);
    q.insert(c, cid, &a).unwrap();
    q.insert(c, cid, &cc).unwrap();
    (q, a, b, cc)
}

#[test]
fn nullifier_insert_wrong_successor_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, _cc) = abc(&c, &cid);
    let mut qh = q.clone();
    let ((data, proof), _, _) = build_release_nullifier_side_on(&mut qh, &cid, &b);
    assert!(data.verify(proof).is_ok(), "control: honest nullifier insert composes");
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::WrongSuccessor));
    assert_outcome("wrong successor (new.next_value = +∞)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: wrong successor rejected by the inherited-successor weld");
}

#[test]
fn nullifier_insert_distinct_key_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, a, b, _cc) = abc(&c, &cid);
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::DistinctKey { replay_nf: a }));
    assert_outcome("distinct key (gap proven for B, leaf inserted for the present A)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: distinct inserted key rejected by the key-equality weld");
}

#[test]
fn nullifier_insert_fake_predecessor_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, _cc) = abc(&c, &cid);
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::FakePredecessor));
    assert_outcome("fake predecessor decode (successor index +1, real low leaf folded)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: fabricated predecessor decode rejected by the authentic-predecessor weld");
}

#[test]
fn nullifier_insert_root_discontinuity_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, _cc) = abc(&c, &cid);
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::RootDiscontinuity));
    assert_outcome("root discontinuity (fold B over the pre-splice tree)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: pre-splice fold B rejected by the root-continuity weld");
}

#[test]
fn nullifier_insert_broken_spliced_leaf_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, _cc) = abc(&c, &cid);
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::BrokenSplicedLeaf));
    assert_outcome("broken spliced leaf (written predecessor ≠ decoded predecessor)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: written-vs-decoded predecessor mismatch rejected by the preserved-predecessor weld");
}

#[test]
fn nullifier_insert_wrong_successor_index_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, _cc) = abc(&c, &cid);
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::WrongSuccessorIndex));
    assert_outcome("wrong successor index (new.next_index = 0)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: wrong successor index rejected by the inherited-successor index weld");
}

#[test]
fn nullifier_insert_occupied_destination_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, cc) = abc(&c, &cid);
    let vc = nf_key(&c, &cid, &cc);
    let victim = *q.leaves.iter().find(|(_, l)| l.v == vc).map(|(i, _)| i).expect("C is in the tree");
    assert_ne!(victim, q.low_leaf(&nf_key(&c, &cid, &b)), "the victim is not B's predecessor");
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::OccupiedDestination { victim_idx: victim }));
    assert_outcome("occupied destination (fold B replaces an existing leaf)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: occupied destination rejected by the empty-destination weld (nullifier)");
}

#[test]
fn nullifier_insert_wrong_index_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, _cc) = abc(&c, &cid);
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::WrongIndex));
    assert_outcome("wrong index (written slot ≠ pointed slot)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: wrong index rejected by the index-linkage weld (nullifier)");
}

#[test]
fn nullifier_insert_skipped_slot_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, _cc) = abc(&c, &cid);
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::SkipSlot));
    assert_outcome("skipped slot (written == pointed == h+1, h empty)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: skipped allocator slot rejected by the occupancy assert (nullifier)");
}

#[test]
fn nullifier_insert_forged_predecessor_opening_is_a_witness_conflict() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, _cc) = abc(&c, &cid);
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::ForgedPredecessorOpening));
    assert_outcome("forged predecessor opening (non-EMPTY leaf not in R1)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: forged predecessor opening rejected by the opening-root weld (nullifier)");
}

#[test]
fn register_wrong_index_is_a_witness_conflict() {
    let got = classify_build(|| compose_register_wrong_index24());
    assert_outcome("register wrong index (written slot ≠ pointed slot)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: wrong index rejected by the index-linkage weld (register)");
}

#[test]
fn register_wrong_successor_is_a_witness_conflict() {
    let got = classify_build(|| compose_register_malicious24(RegMalice::WrongSuccessor));
    assert_outcome("register wrong successor (new.next_value = +∞)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: wrong successor rejected by the inherited-successor weld (register)");
}

#[test]
fn register_skipped_slot_is_a_witness_conflict() {
    let got = classify_build(|| compose_register_malicious24(RegMalice::SkipSlot));
    assert_outcome("register skipped slot (written == pointed == h+1, h empty)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: skipped allocator slot rejected by the occupancy assert (register)");
}

#[test]
fn register_forged_predecessor_opening_is_a_witness_conflict() {
    let got = classify_build(|| compose_register_malicious24(RegMalice::ForgedPredecessorOpening));
    assert_outcome("register forged predecessor opening (non-EMPTY leaf not in R1)", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: forged predecessor opening rejected by the opening-root weld (register)");
}

#[test]
fn register_occupied_destination_is_a_witness_conflict() {
    let (wrap, _, _, _) = compose_register_scenario24(0, false, false);
    assert!(wrap.0.verify(wrap.1).is_ok(), "control: honest register composes");
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    reg.register(&word_of(0x1000), &word_of(0x9931)).unwrap();
    reg.register(&word_of(0x9000), &word_of(0x9932)).unwrap();
    let _ = c;
    let candidates: Vec<u64> = reg.leaves.keys().copied().filter(|i| *i != 0).collect();
    let mut got = None;
    for v in candidates {
        let r = std::panic::catch_unwind(|| compose_register_occupied_destination24(v));
        match r {
            Err(p) => { let m = panic_msg(p); if m.contains("victim must be") { continue; } got = Some(if m.contains(WITNESS_CONFLICT) { FoldOutcome::WitnessConflict(m) } else { FoldOutcome::UnexpectedPanic(m) }); break; }
            Ok(_) => { got = Some(FoldOutcome::Proves); break; }
        }
    }
    let got = got.expect("a victim leaf other than the predecessor exists");
    assert_outcome("register occupied destination", &got, "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: occupied destination rejected by the empty-destination weld (register)");
}

#[test]
fn two_step_ordering_corruption_then_replay_is_stopped_at_step_one() {
    let c = Consts24::frozen();
    let cid = w(0xC0DE);
    let (q, _a, b, cc) = abc(&c, &cid);
    let got = classify_build(|| build_release_nullifier_side_malicious(&q, &cid, &b, NullMalice::WrongSuccessor));
    assert_outcome("step 1: corrupted insert of B", &got, "witness-conflict (copy-constraint weld)");
    let mut q2 = q.clone();
    let vb = nf_key(&c, &cid, &b);
    let low_idx = q2.low_leaf(&vb);
    let mut low = q2.leaves[&low_idx].clone();
    let new_idx = q2.h;
    low.next_index = new_idx; low.next_value = vb;
    q2.leaves.insert(low_idx, low);
    q2.leaves.insert(new_idx, specie_prover::nullifier_w24::Leaf { v: vb, next_index: 0, next_value: ZERO12 });
    q2.h += 1;
    let vc = nf_key(&c, &cid, &cc);
    let b_leaf = &q2.leaves[&new_idx];
    let gap_passes = word_lt_12(&b_leaf.v, &vc) && (b_leaf.next_value == ZERO12 || word_lt_12(&vc, &b_leaf.next_value));
    assert!(gap_passes, "with the corrupted list adopted, C's replay would pass the value-gap check against B (C is orphaned) — this is the replay the weld prevents");
    let mut q3 = q.clone();
    build_release_nullifier_side_on(&mut q3, &cid, &b);
    let low3 = q3.leaves.values().filter(|l| word_lt_12(&l.v, &vc)).max_by(|x, y| if word_lt_12(&x.v, &y.v) { core::cmp::Ordering::Less } else { core::cmp::Ordering::Greater }).unwrap().clone();
    assert_eq!(low3.v, vb, "the replayer's best low leaf on the honest list is B");
    let honest_gap = word_lt_12(&low3.v, &vc) && (low3.next_value == ZERO12 || word_lt_12(&vc, &low3.next_value));
    assert!(!honest_gap, "on the honest list the replay of C fails the gap check (B.next == C)");
    eprintln!("two-step: step 1 rejected; the replay it would have enabled is demonstrated natively and fails on the honest list");
}
