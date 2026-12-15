//! Replays the committed explicit-placement vector through the Rust oracle.
//! The vector `conformance/placement_kats.json` lists seed ops, two valid placements of the same
//! transactions, equal commitments at distinct slots, and negative blocks with expected rejects.
//! Each is applied with `apply_block_placed`, the consensus applicator, and the roots are compared.
//! This is the freshness gate for the vector: a change to the generator or oracle without
//! regenerating it fails here. It is the twin of the C++ check that replays the same bytes
//! through the C++ applicator.
use specie_prover::indexed_tree_w24::{apply_block_placed, ckey, PlacedBlock, PlacedTx, Reject, State, EMPTY};
use specie_prover::poseidon2_w24::{hexw, Consts24, Word12, F};

fn word_from_hex(s: &str) -> Word12 {
    core::array::from_fn(|i| F::new(u32::from_str_radix(&s[i * 8..i * 8 + 8], 16).unwrap()))
}
fn parse_ops(ops: &str) -> PlacedBlock {
    let mut b = PlacedBlock::default();
    for (k, txs) in ops.split(';').enumerate() {
        let mut tx = PlacedTx::default();
        for op in txs.split(',').filter(|s| !s.is_empty()) {
            let (kind, rest) = op.split_at(1);
            let (slot, hex) = rest.split_once('=').unwrap();
            let e = (word_from_hex(hex), slot.parse::<u64>().unwrap());
            match kind { "M" => b.coinbase_matured.push(e), "D" => tx.inputs.push(e), "C" => tx.outputs.push(e), _ => panic!("bad op {op}") }
        }
        if k > 0 || !tx.inputs.is_empty() || !tx.outputs.is_empty() { b.txs.push(tx); }
    }
    b
}
fn rname(r: &Reject) -> &'static str {
    match r { Reject::IndexOutOfRange => "IndexOutOfRange", Reject::InputSlotMismatch => "InputSlotMismatch", Reject::InputSlotConsumed => "InputSlotConsumed", Reject::OutputSlotOccupied => "OutputSlotOccupied", Reject::CommitmentIsEmpty => "CommitmentIsEmpty", Reject::InputNotInState => "InputNotInState", Reject::CapacityExhausted => "CapacityExhausted" }
}

#[test]
fn placement_kats_replay_matches_the_committed_vector() {
    let js: serde_json::Value = serde_json::from_str(include_str!("../../../conformance/placement_kats.json")).unwrap();
    let s = |v: &serde_json::Value| v.as_str().unwrap().to_string();
    let c = Consts24::frozen();
    let mut seed = State::new(c.clone());
    apply_block_placed(&mut seed, &parse_ops(&s(&js["seed_ops"]))).unwrap();
    assert_eq!(hexw(&seed.root()), s(&js["seed_root"]), "seed_root");
    for key in ["policy", "alternate"] {
        let mut st = seed.clone();
        apply_block_placed(&mut st, &parse_ops(&s(&js[key]["ops"]))).unwrap();
        assert_eq!(hexw(&st.root()), s(&js[key]["root"]), "{key} root");
    }
    assert_ne!(s(&js["policy"]["root"]), s(&js["alternate"]["root"]), "two placements, two roots");
    let mut st = seed.clone();
    apply_block_placed(&mut st, &parse_ops(&s(&js["a52"]["setup_ops"]))).unwrap();
    assert_eq!(hexw(&st.root()), s(&js["a52"]["setup_root"]));
    apply_block_placed(&mut st, &parse_ops(&s(&js["a52"]["ops"]))).expect("equal commitments at distinct slots both consumable");
    assert_eq!(hexw(&st.root()), s(&js["a52"]["root"]));
    let negs = js["negatives"].as_array().unwrap();
    assert!(negs.len() >= 10);
    for n in negs {
        let mut st = seed.clone();
        let r = apply_block_placed(&mut st, &parse_ops(&s(&n["ops"])));
        assert_eq!(r.as_ref().err().map(rname), Some(s(&n["reject"]).as_str()), "negative {}", s(&n["name"]));
        assert_eq!(hexw(&st.root()), s(&js["seed_root"]), "negative {} leaves the state untouched", s(&n["name"]));
    }
    let _ = (ckey, EMPTY);
}
