//! Checks that the bundle-fed bridge op builders match the held-tree builders.
//! build_lock_op_from_path (reads a stream-2 RegPath) and build_lock_op_on (reads the held Registry)
//! must agree on old_root, new_root, bd_out and the full wrap public inputs; the same is checked for
//! register and for the release debit and nullifier sides.
//! This shows the stateless witness path equals the state path without a full fold bake.
//! A hostile bundle whose balance plus a_lock overflows u64 yields None rather than a panic.
//! Run with --release (dev FRI).

use specie_fold::bundle::{NullPath, NullSplice, RegEntry, RegPath, RegSplice};
use specie_fold::testkit::{
    build_lock_op_from_path, build_lock_op_on, build_register_op_from_splice, build_register_op_on,
    build_release_debit_side_from_path, build_release_debit_side_on, build_release_nullifier_side_from_splice,
    build_release_nullifier_side_on,
};
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::registry_w24::{word_of, Entry, Registry};

fn entry_to_wire(e: &Entry) -> RegEntry {
    RegEntry {
        chain_id: e.chain_id,
        anchor_state: e.anchor_state,
        mono: e.mono,
        balance: e.balance,
        next_index: e.next_index,
        next_value: e.next_value,
    }
}

#[test]
#[should_panic(expected = "cid must be registered before lock")]
fn held_tree_refuses_reserved_lock() {
    use specie_prover::poseidon2_w24::{hexw, F};
    let kat: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../conformance/bridge_lock_kats.json"
    )).unwrap();
    let word = |v: &serde_json::Value| serde_json::from_value::<[u32; 12]>(v.clone()).unwrap().map(F::new);
    let mut reg = Registry::seeded();
    let cid = word(&kat["registered"]["chain_id"]);
    reg.register(&cid, &word(&kat["anchor_genesis"])).unwrap();
    assert_eq!(hexw(&reg.root(&Consts24::frozen())), kat["pre_root"].as_str().unwrap());
    let reserved = word(&kat["reserved"]["chain_id"]);
    assert_eq!(reserved, ZERO12);
    build_lock_op_on(&mut reg, &reserved, 0, &word_of(1), &word_of(2),
                     kat["amount"].as_u64().unwrap(), &ZERO12, 1);
}

#[test]
fn bundle_fed_lock_overflow_is_none_not_panic() {
    let reg_path = RegPath {
        index: 3,
        entry: RegEntry {
            chain_id: word_of(0x2718), anchor_state: word_of(0x9931), mono: 0,
            balance: u64::MAX,
            next_index: 0, next_value: ZERO12,
        },
        siblings: (0..30).map(|i| word_of(i as u32)).collect(),
    };
    let out = build_lock_op_from_path(&reg_path, 7, &word_of(0xD00D), &word_of(0x0ADD), 1, &ZERO12, 1);
    assert!(out.is_none(), "an overflowing lock credit must return None (graceful), never panic");
}

#[test]
fn bundle_fed_lock_matches_held_tree() {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 210_000).unwrap();

    let idx = reg.index_of(&cid).unwrap();
    let e = reg.leaves[&idx].clone();
    let sibs = reg.path(&c, idx);
    let reg_path = RegPath {
        index: idx,
        entry: RegEntry {
            chain_id: e.chain_id,
            anchor_state: e.anchor_state,
            mono: e.mono,
            balance: e.balance,
            next_index: e.next_index,
            next_value: e.next_value,
        },
        siblings: sibs,
    };

    let (token, dest, nonce): (u32, Word12, Word12) = (7, word_of(0xD00D), word_of(0x0ADD));
    let a_lock = 250_000u64;
    let tx_index = 1u32;
    let bd_in = ZERO12;

    let held = build_lock_op_on(&mut reg, &cid, token, &dest, &nonce, a_lock, &bd_in, tx_index);
    let fed = build_lock_op_from_path(&reg_path, token, &dest, &nonce, a_lock, &bd_in, tx_index)
        .expect("lock op from path (no balance overflow on this fixture)");

    assert_eq!(held.1, fed.1, "old_root (reg_in) diverged — the bundle path reconstructs a different entering root");
    assert_eq!(held.2, fed.2, "new_root (reg_out) diverged — the pure credit != Registry::credit");
    assert_eq!(held.3, fed.3, "bd_out diverged");
    assert_eq!(
        held.0 .1.public_inputs, fed.0 .1.public_inputs,
        "the bundle-fed lock op-wrap PIs != the held-tree wrap — the stateless witness path is NOT equivalent"
    );
}

#[test]
fn bundle_fed_register_matches_held_tree() {
    use specie_prover::bridge_register::chain_id_12;
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    reg.register(&word_of(0x9000), &word_of(0x9932)).unwrap();

    let anchor_genesis = word_of(0xA17C);
    let param_words: [Word12; 5] = [
        word_of(0x3333), anchor_genesis, word_of(0x4444), word_of(0x6666), specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let chain_id = chain_id_12(&c, &param_words);
    let bd_in = ZERO12;
    let tx_index = 1u32;

    let splice = {
        let mut r = reg.clone();
        let low_idx = r.low_leaf(&chain_id);
        let low = r.leaves[&low_idx].clone();
        let path_low = r.path(&c, low_idx);
        let new_idx = r.h;
        let mut low_spliced = low.clone();
        low_spliced.next_index = new_idx;
        low_spliced.next_value = chain_id;
        r.leaves.insert(low_idx, low_spliced);
        let path_h = r.path(&c, new_idx);
        let prev = specie_fold::testkit::reg_slot_opening(&c, &r, new_idx - 1);
        RegSplice {
            low: RegPath { index: low_idx, entry: entry_to_wire(&low), siblings: path_low },
            new_index: new_idx,
            new_siblings: path_h,
            prev,
        }
    };

    let held = build_register_op_on(&mut reg, &param_words, &bd_in, tx_index).expect("held register");
    let fed = build_register_op_from_splice(&splice, &param_words, &bd_in, tx_index);

    assert_eq!(held.1, fed.1, "register old_root diverged");
    assert_eq!(held.2, fed.2, "register new_root diverged — the splice/append reconstruction differs");
    assert_eq!(held.3, fed.3, "register bd_out diverged");
    assert_eq!(
        held.0 .1.public_inputs, fed.0 .1.public_inputs,
        "the bundle-fed register op-wrap PIs != the held-tree wrap — the stateless splice path is NOT equivalent"
    );
}

#[test]
fn bundle_fed_release_debit_side_matches_held_tree() {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 500_000).unwrap();
    let gross = 250_000u64;

    let idx = reg.index_of(&cid).unwrap();
    let e = reg.leaves[&idx].clone();
    let sibs = reg.path(&c, idx);
    let reg_path = RegPath { index: idx, entry: entry_to_wire(&e), siblings: sibs };

    let held = build_release_debit_side_on(&mut reg, &cid, gross);
    let fed = build_release_debit_side_from_path(&reg_path, gross);
    assert_eq!(held.1, fed.1, "debit old_root diverged");
    assert_eq!(held.2, fed.2, "debit new_root diverged — the pure debit != Registry::debit");
    assert_eq!(held.0 .1.public_inputs, fed.0 .1.public_inputs, "release debit side wrap diverged");
}

#[test]
fn bundle_fed_release_null_side_matches_held_tree() {
    use specie_prover::nullifier_w24::{nf_key, Leaf, Nullifier};
    let c = Consts24::frozen();
    let mut q = Nullifier::seeded();
    let cid = word_of(0x2718);
    let nf = word_of(0xBEEF);
    let v = nf_key(&c, &cid, &nf);

    let splice = {
        let mut r = q.clone();
        let low_idx = r.low_leaf(&v);
        let low = r.leaves[&low_idx].clone();
        let path_low = r.path(&c, low_idx);
        let new_idx = r.h;
        let low_spliced = Leaf { v: low.v, next_index: new_idx, next_value: v };
        r.leaves.insert(low_idx, low_spliced);
        let path_h = r.path(&c, new_idx);
        let prev = specie_fold::testkit::null_slot_opening(&c, &r, new_idx - 1);
        NullSplice {
            low: NullPath {
                low_index: low_idx,
                low_key: low.v,
                low_next_value: low.next_value,
                low_next_index: low.next_index,
                siblings: path_low,
            },
            new_index: new_idx,
            new_siblings: path_h,
            prev,
        }
    };

    let held = build_release_nullifier_side_on(&mut q, &cid, &nf);
    let fed = build_release_nullifier_side_from_splice(&splice, &cid, &nf);
    assert_eq!(held.1, fed.1, "null old_root diverged");
    assert_eq!(held.2, fed.2, "null new_root diverged");
    assert_eq!(held.0 .1.public_inputs, fed.0 .1.public_inputs, "release null side wrap diverged");
}
