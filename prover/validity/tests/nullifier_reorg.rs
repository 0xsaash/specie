//! Nullifier reorg round trip (rule:reorg, def:nullifierset).
//! The nullifier set is append-only along the canonical chain, but the nullifiers appended by a
//! disconnected block are reverted exactly from the journal. The test applies a block, reverts to a
//! checkpoint, and checks the root, the history counter H and the journal length are restored, then
//! reconnects the block and checks the resulting root is deterministic. Mirrors the reorg case in
//! state-trees/check_nullifier_kats.cpp.
use specie_prover::nullifier_w24::{word_of as limb0, Nullifier};
use specie_prover::poseidon2_w24::{Consts24, Word12};
use p3_field::PrimeField32;

fn hexw(w: &Word12) -> String {
    w.iter().map(|l| format!("{:08x}", l.as_canonical_u32())).collect()
}

#[test]
fn reorg_round_trip_is_root_exact() {
    let c = Consts24::frozen();
    let cid = limb0(0xC0DE);
    let mut t = Nullifier::seeded();

    for k in [3u32, 1, 6, 5, 4] {
        t.insert(&c, &cid, &limb0(k)).expect("insert");
    }
    let tip = hexw(&t.root(&c));
    let tip_h = t.h;
    let cp = t.checkpoint();

    for k in [7u32, 8, 2] {
        t.insert(&c, &cid, &limb0(k)).expect("insert");
    }
    assert_ne!(hexw(&t.root(&c)), tip, "the block must change the root");

    t.revert_to(cp);
    assert_eq!(hexw(&t.root(&c)), tip, "disconnect must restore the exact prior root");
    assert_eq!(t.h, tip_h, "disconnect must rewind H");
    assert_eq!(t.journal.len(), cp, "journal rewound to the checkpoint");

    for k in [7u32, 8, 2] {
        t.insert(&c, &cid, &limb0(k)).expect("reinsert");
    }
    let reconnected = hexw(&t.root(&c));
    t.revert_to(cp);
    assert_eq!(hexw(&t.root(&c)), tip, "second disconnect also root-exact");

    let mut u = Nullifier::seeded();
    for k in [3u32, 1, 6, 5, 4] {
        u.insert(&c, &cid, &limb0(k)).expect("insert");
    }
    assert_eq!(reconnected, {
        for k in [7u32, 8, 2] {
            u.insert(&c, &cid, &limb0(k)).expect("insert");
        }
        hexw(&u.root(&c))
    }, "reconnected root is history-deterministic");
}
