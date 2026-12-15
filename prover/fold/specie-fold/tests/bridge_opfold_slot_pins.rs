//! Checks that lock and register wraps pin the bridge op-fold slot public inputs to zero.
//! A lock or register leaf touches no slot, so its op word is [op_type, txi, 0, 0, 0^8], the same
//! word the block AIR folds for that segment. Without the pins an aggregate could fold such a leaf
//! carrying a slot, leaving the block-side accumulator weld as the only defence.
//! Each negative builds an otherwise honest op whose op-fold component carries a non-zero slot (low
//! limb, then high limb) and requires rejection by a copy-constraint weld. Only a witness conflict
//! counts; a typed refusal, a generator refusal or any other panic fails as a harness fault.
//! Honest ops with slot 0 are the positive baselines. Heavy: composed recursions; run with --release.
mod common;
use common::*;
use specie_fold::testkit::{build_lock_op_on_with_opfold_slot, build_register_op_on_with_opfold_slot};
use specie_prover::poseidon2_w24::{Word12, ZERO12};
use specie_prover::registry_w24::{word_of, Registry};

fn registered_reg() -> (Registry, Word12) {
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 210_000).unwrap();
    (reg, cid)
}

fn lock_outcome(slot: u32) -> FoldOutcome {
    classify_build(|| {
        let (mut reg, cid) = registered_reg();
        let (wrap, _o, _n, _bd) = build_lock_op_on_with_opfold_slot(&mut reg, &cid, 7, &word_of(0xD00D), &word_of(0x0ADD), 25_000, &ZERO12, 1, slot);
        wrap.0.verify(wrap.1).expect("a built lock op must verify");
    })
}

fn register_outcome(slot: u32) -> FoldOutcome {
    classify_build(|| {
        let mut reg = Registry::seeded();
        reg.register(&word_of(0x1000), &word_of(0x9931)).unwrap();
        reg.register(&word_of(0x9000), &word_of(0x9932)).unwrap();
        let params: [Word12; 5] = [
            word_of(0x3333), word_of(0xA17C), word_of(0x4444), word_of(0x6666), specie_prover::bridge_verify::conformant_cfg_word(100),
        ];
        let (wrap, _o, _n, _bd) = build_register_op_on_with_opfold_slot(&mut reg, &params, &ZERO12, 1, slot)
            .expect("harness: the register builder refused to build (not a weld verdict)");
        wrap.0.verify(wrap.1).expect("a built register op must verify");
    })
}

#[test]
fn honest_lock_and_register_opfold_slot_zero_prove() {
    assert_outcome("positive baseline: lock, op-fold slot 0", &lock_outcome(0), "proves");
    assert_outcome("positive baseline: register, op-fold slot 0", &register_outcome(0), "proves");
}

#[test]
fn lock_opfold_with_a_slot_is_unprovable() {
    assert_outcome("lock op word carrying slot 5 (idx_lo; PI 38 pinned to 0)", &lock_outcome(5), "witness-conflict (copy-constraint weld)");
}

#[test]
fn lock_opfold_with_a_high_slot_is_unprovable() {
    assert_outcome("lock op word carrying slot 2^16 (idx_hi; PI 39 pinned to 0)", &lock_outcome(1 << 16), "witness-conflict (copy-constraint weld)");
}

#[test]
fn register_opfold_with_a_slot_is_unprovable() {
    assert_outcome("register op word carrying slot 5 (idx_lo; PI 38 pinned to 0)", &register_outcome(5), "witness-conflict (copy-constraint weld)");
}

#[test]
fn register_opfold_with_a_high_slot_is_unprovable() {
    assert_outcome("register op word carrying slot 2^16 (idx_hi; PI 39 pinned to 0)", &register_outcome(1 << 16), "witness-conflict (copy-constraint weld)");
}
