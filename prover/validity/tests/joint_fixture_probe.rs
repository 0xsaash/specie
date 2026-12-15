//! Probe of three facts the joint fixture's producer must not assume.
//! The tests assert them against production code rather than recording them from a reading: the
//! default ring depth, the emission and difficulty at the fixture heights, and the empty payload and
//! state roots. They also check that the committed aggregate-KAT headers carry a difficulty and a
//! placeholder payload root that no prescribed block would have, that the producer's base-fee
//! calculation is protected above the fee floor, and that applying a coinbase-only block preserves
//! the state root.
//! It is a probe: it prints the values the producer must carry, builds no fixture and exports nothing.

use specie_prover::header::{self, target_from_nbits};
use specie_prover::indexed_tree_w24::{apply_block, Block, IndexedTree, State};
use specie_prover::difficulty;
use specie_prover::mmr::work_from_target;
use p3_field::AbstractField;
use specie_prover::poseidon2_w24::{Consts24, Word12, F};
use specie_prover::ring_w24::CoinbaseRing;
use specie_prover::state_machine::emission;
use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
use specie_prover::tx_wire::{coinbase_leaf, word_to_bytes_12, WORD_BYTES};

const KAT_HEADER_NBITS: u32 = 0x207f_ffff;

#[test]
fn ring_default_depth_is_seven_not_merely_available() {
    let c = Consts24::frozen();
    let ring = CoinbaseRing::new(c);
    assert_eq!(ring.depth(), 7, "CoinbaseRing::new must default to the consensus depth 7");
    assert_eq!(ring.slots(), 128, "depth 7 must give 128 slots, as RingModel's `% 128` requires");
    assert_eq!(ring.slot_of(1), 1, "height 1 must land in slot 1 % 128");
    assert_eq!(ring.slot_of(2), 2, "height 2 must land in slot 2 % 128");
}

#[test]
fn emission_is_fifty_million_at_both_fixture_heights() {
    assert_eq!(emission(1), 50_000_000, "height 1");
    assert_eq!(emission(2), 50_000_000, "height 2 (same era: 2 / 210000 == 0)");
}

#[test]
fn fixture_difficulty_gives_work_two_per_block() {
    let t = target_from_nbits(KAT_HEADER_NBITS).expect("0x207fffff must decode");
    let w = work_from_target(&t);
    let mut want = [0u8; 32];
    want[31] = 2;
    assert_eq!(w, want, "work per block at 0x207fffff must be 2");
}

#[test]
fn empty_payload_root_and_empty_state_root_are_what_the_producer_will_carry() {
    let c = Consts24::frozen();

    let empty_pr = header::payload_root(&[specie_prover::tx_wire::matured_leaf(&[])]);

    let tree = IndexedTree::new(c);
    let empty_sr = tree.root();

    println!("empty payload_root = {}", hex(&empty_pr));
    println!("empty state root   = {:?}", empty_sr);
    assert_ne!(empty_pr, [0u8; 32], "an empty payload root of all zeros would be suspicious");
}

#[test]
fn the_kat_headers_difficulty_is_above_max_target_and_the_prescribed_one_is_stationary() {
    let anchor = anchor_nbits();
    let max_target = target_from_nbits(anchor).expect("the anchor's target must decode");
    let kat_target = target_from_nbits(KAT_HEADER_NBITS).expect("0x207fffff must decode");

    assert!(
        kat_target > max_target,
        "0x207fffff must decode above MAX_TARGET; if this ever fails, 47's whole argument is wrong"
    );
    let late = difficulty::asert_nbits(1, 0, &max_target, 3, 10_000_000, &max_target);
    assert_eq!(late, anchor, "however far behind schedule, the output is clamped to MAX_TARGET");

    let t1 = 1_700_000_600i64;
    for h in 2u64..6 {
        let parent_time = t1 + difficulty::INTERVAL_SECONDS * (h as i64 - 2);
        assert_eq!(
            difficulty::asert_nbits(1, t1, &max_target, h, parent_time, &max_target),
            anchor,
            "on-schedule at height {h}, the prescribed nBits must stay the anchor's"
        );
    }
}

/// The anchor's compact difficulty target, read from the conformance vectors.
fn anchor_nbits() -> u32 {
    const KATS: &str = include_str!("../../../conformance/difficulty_kats.json");
    let k = "\"target_nbits\"";
    let i = KATS.find(k).expect("the KAT must carry the anchor's target_nbits");
    let rest = &KATS[i + k.len()..];
    let a = rest.find("0x").expect("a 0x-prefixed compact target") + 2;
    let b = a + rest[a..].find('"').expect("the closing quote");
    u32::from_str_radix(&rest[a..b], 16).expect("a hex compact target")
}

#[test]
fn the_producers_base_fee_calculation_is_protected_above_the_floor() {
    use specie_prover::state_machine::{base_fee_next, block_capacity_load, F_FEE};

    const BALANCES: [u64; 6] = [F_FEE, 100, 100_000, 1_000_000, 40_000_000, 4_000_000_000];

    let correct = |b: u64| fixture_fee::base_fee_for_child(b, 0);
    let wrong_load =
        |b: u64| base_fee_next(b, fixture_fee::occupancy(0), block_capacity_load(0, 0, 0, 0, 0, 0, 0));
    let wrong_payload = |b: u64| base_fee_next(b, fixture_fee::body_len(0), fixture_fee::fee_load(0));

    let witness = |f: &dyn Fn(u64) -> u64| BALANCES.iter().copied().find(|&b| correct(b) != f(b));

    let w1 = witness(&wrong_load).expect(
        "the capacity load must change the producer's base fee at SOME balance — if not, this test \
         protects nothing and the choice of load function is unconstrained",
    );
    let w2 = witness(&wrong_payload).expect(
        "the body's byte length must change the producer's base fee at SOME balance — if not, the \
         occupancy/byte-length distinction is unconstrained here",
    );
    println!("wrong-load witness at balance {w1}; wrong-payload witness at balance {w2}");

    assert_eq!(correct(F_FEE), F_FEE, "at the floor the correct calculation returns the floor");
    assert_eq!(wrong_load(F_FEE), F_FEE, "and so does the wrong load — the concealment");
    assert_eq!(wrong_payload(F_FEE), F_FEE, "and so does the wrong payload quantity");
}

#[test]
fn the_fee_load_and_the_capacity_load_differ_on_an_empty_body() {
    use specie_prover::state_machine::{block_capacity_load, block_load};
    assert_eq!(block_load(0, 0, 0, 0, 0, 0), 0, "the fee load of an EMPTY body is 0");
    assert_eq!(
        block_capacity_load(0, 0, 0, 0, 0, 0, 0), 1,
        "the capacity load of an empty body is 1 — it carries the `+1` the fee load does not"
    );
}


fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
fn the_actual_state_transition_preserves_the_root_for_a_coinbase_only_block() {
    let c = Consts24::frozen();
    let mut st = State::new(Consts24::frozen());
    let before = st.root();

    let blk = Block { coinbase_matured: vec![], txs: vec![] };
    let journal = apply_block(&mut st, &blk).expect("a coinbase-only block must apply");
    assert!(journal.is_empty(), "a coinbase-only block must have no state effects to journal");
    assert_eq!(
        st.root(), before,
        "the coinbase-only transition must PRESERVE the state root — `Specie.Protocol.ValidBlock.parent_state` rests on it"
    );

    let owner: Word12 = core::array::from_fn(|i| if i == 0 { F::one() } else { F::zero() });
    let matured = commitment_of_12(&c, emission(1), &owner, &coinbase_salt_12(&c, 1, 0));
    apply_block(&mut st, &Block { coinbase_matured: vec![matured], txs: vec![] })
        .expect("a maturing block must apply");
    assert_ne!(st.root(), before, "a matured coinbase must MOVE the state root");
}

#[test]
fn a_ring_deposit_moves_the_ring_root() {
    let c = Consts24::frozen();
    let mut ring = CoinbaseRing::new(Consts24::frozen());
    let before = ring.root();
    let owner: Word12 = core::array::from_fn(|i| if i == 0 { F::one() } else { F::zero() });
    let amount = emission(1);
    let salt = coinbase_salt_12(&c, 1, 0);
    ring.push(ring.slot_of(1), &[commitment_of_12(&c, amount, &owner, &salt)]);
    assert_ne!(ring.root(), before, "a coinbase deposit must move the ring root");

    assert_eq!(WORD_BYTES, 48, "a header root field is 48 bytes");
    println!("empty ring root (48B) = {}", hex(&word_to_bytes_12(&before)));
    println!("b1 coinbase leaf      = {}", hex(&coinbase_leaf(&[(amount, owner)])));
}

#[test]
fn committed_aggregate_kat_headers_carry_the_placeholder_payload_root() {
    let placeholder = [7u8; 32];
    for key in ["receipt_b1_header_hex", "header_hex", "live_b1_header_hex", "live_header_hex"] {
        let pr = header_field(key, 36, 32);
        assert_eq!(
            pr.as_slice(),
            &placeholder[..],
            "{key}: expected the [7u8;32] placeholder — if this header has gained a real payload \
             commitment, the fixture inventory in the record needs revisiting"
        );
    }
}

#[test]
fn live_headers_carry_the_real_empty_state_root() {
    let empty = word_to_bytes_12(&IndexedTree::new(Consts24::frozen()).root());
    for key in ["live_b1_header_hex", "live_header_hex"] {
        assert_eq!(header_field(key, 80, 48).as_slice(), &empty[..],
            "{key}: stateRoot should be the empty depth-30 root");
    }
    for key in ["receipt_b1_header_hex", "header_hex"] {
        assert_ne!(header_field(key, 80, 48).as_slice(), &empty[..],
            "{key}: this family's state root is not the empty one");
    }
}

#[path = "common/fixture_fee.rs"]
mod fixture_fee;

const VECTORS: &str = include_str!("../../../conformance/mainnet/aggregate_kats/vectors.json");

/// Reads a header field straight from the committed vectors.
fn header_field(key: &str, off: usize, len: usize) -> Vec<u8> {
    let k = format!("\"{key}\"");
    let i = VECTORS.find(&k).unwrap_or_else(|| panic!("{key} must be present"));
    let rest = &VECTORS[i + k.len()..];
    let a = rest.find('"').expect("value start") + 1;
    let b = rest[a..].find('"').expect("value end") + a;
    let h = &rest[a..b];
    (0..h.len() / 2).map(|n| u8::from_str_radix(&h[2 * n..2 * n + 2], 16).unwrap()).collect::<Vec<_>>()
        [off..off + len]
        .to_vec()
}
