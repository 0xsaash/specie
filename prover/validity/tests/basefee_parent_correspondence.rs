//! Parent base-fee correspondence on parents mined by a live regtest node.
//!
//! `node/test/fixtures/basefee_parents.json` is written by
//! `node/test/functional/feature_basefee_parent_correspondence.py` with
//! `SPECIE_FEE_PARENT_DUMP`. Each row is a parent block the standard node mined, with the base fee
//! it met, its occupancy (B, L) as the specification model computed it from the raw bytes, and the
//! base fee the node then wrote into the child header. Small parents carry their producer-body
//! bytes; the two load-target parents (about 660 KB each) carry their transaction shapes only.
//!
//! For every row this checks the prover's side of the same step:
//!   - the production decoder (`deserialize_producer_body_batch_v2`) accepts the bytes and yields
//!     the recorded shape;
//!   - segments built from the decoded body the way the fold's prove path builds them give the
//!     same (B, L) through `block_occupancy`, the function that fills the block AIR's
//!     `PI_PAYLOAD_LEN` and `PI_BLOCK_LOAD` (the AIR constrains its accumulators to those inputs on
//!     the last row);
//!   - `payload_vbytes` and `block_load` give the same (B, L) from the shape;
//!   - `base_fee_next(parent_fee, B, L)` equals the node's child fee, which is the value the
//!     fold's parent weld requires of the next block.
use serde_json::Value;
use specie_prover::air::block_tx24::{block_occupancy, Op, Seg};
use specie_prover::poseidon2_w24::ZERO12;
use specie_prover::state_machine::{base_fee_next, block_load, payload_vbytes, TARGET_LOAD};
use specie_prover::tx_wire::deserialize_producer_body_batch_v2;

const FIXTURE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../node/test/fixtures/basefee_parents.json");

fn u(v: &Value, k: &str) -> u64 {
    v[k].as_u64().unwrap_or_else(|| panic!("fixture field {k}"))
}

fn shape_of(row: &Value) -> Vec<(u8, usize, usize)> {
    row["txs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| {
            let t = t.as_array().unwrap();
            (t[0].as_u64().unwrap() as u8, t[1].as_u64().unwrap() as usize, t[2].as_u64().unwrap() as usize)
        })
        .collect()
}

fn seg(op: Op) -> Seg {
    Seg { op, amount: 0, owner: ZERO12, salt: ZERO12 }
}

/// The prove path's segment order (fold `prove.rs`): coinbase inserts, matured inserts, then per
/// transaction its inputs, outputs and any lock or registration segment.
fn segs_from_body(body: &[u8]) -> (Vec<Seg>, Vec<(u8, usize, usize)>, u64, u64) {
    let (_em, coinbase, matured, txs, releases, _w) =
        deserialize_producer_body_batch_v2(body).expect("the production decoder rejects a node-mined parent");
    let mut segs: Vec<Seg> = coinbase.iter().map(|_| seg(Op::CoinbaseInsert)).collect();
    segs.extend(matured.iter().map(|_| seg(Op::MaturedCoinbaseInsert)));
    let mut shape = Vec::new();
    for tx in &txs {
        let del = if tx.lock.is_some() { Op::InputDeleteLock } else { Op::InputDelete };
        segs.extend(tx.inputs.iter().map(|_| seg(del)));
        segs.extend(tx.outputs.iter().map(|_| seg(Op::OutputInsert)));
        if tx.lock.is_some() {
            segs.push(seg(Op::BridgeLock));
        }
        if tx.reg_params.is_some() {
            segs.push(seg(Op::BridgeRegister));
        }
        shape.push((tx.version, tx.inputs.len(), tx.outputs.len()));
    }
    (segs, shape, coinbase.len() as u64, releases.len() as u64)
}

fn occupancy_of_shape(n_cb: u64, shape: &[(u8, usize, usize)], n_rel: u64) -> (u64, u64) {
    let n_in: u64 = shape.iter().map(|t| t.1 as u64).sum();
    let n_out: u64 = shape.iter().map(|t| t.2 as u64).sum();
    let n_v2 = shape.iter().filter(|t| t.0 == 2).count() as u64;
    let n_v3 = shape.iter().filter(|t| t.0 == 3).count() as u64;
    (payload_vbytes(n_cb, shape.iter().copied(), n_rel), block_load(n_cb, n_in, n_out, n_v2, n_v3, n_rel))
}

#[test]
fn node_mined_parents_give_the_node_child_fee() {
    let doc: Value = serde_json::from_str(&std::fs::read_to_string(FIXTURE).expect("fixture")).unwrap();
    let rows = doc["parents"].as_array().unwrap();
    let labels: Vec<&str> = rows.iter().map(|r| r["label"].as_str().unwrap()).collect();
    for want in ["registration", "reference_spend", "load_above_target", "load_at_target", "coinbase_only"] {
        assert!(labels.contains(&want), "fixture lacks the {want} parent");
    }
    let mut with_bytes = 0;
    for row in rows {
        let label = row["label"].as_str().unwrap();
        let (b, big_b, l, child) = (u(row, "parent_fee"), u(row, "B"), u(row, "L"), u(row, "child_fee"));
        let shape = shape_of(row);
        let (n_cb, n_rel) = (u(row, "n_cb"), u(row, "n_rel"));
        assert_eq!(occupancy_of_shape(n_cb, &shape, n_rel), (big_b, l), "{label}: payload_vbytes/block_load");
        if let Some(hex_body) = row["producer_body_hex"].as_str() {
            let body = hex::decode(hex_body).unwrap();
            let (segs, dec_shape, dec_cb, dec_rel) = segs_from_body(&body);
            assert_eq!((dec_shape, dec_cb, dec_rel), (shape.clone(), n_cb, n_rel), "{label}: decoded shape");
            assert_eq!(block_occupancy(&segs, &[]), (big_b, l), "{label}: block_occupancy (AIR occupancy inputs)");
            with_bytes += 1;
        }
        assert_eq!(base_fee_next(b, big_b, l), child, "{label}: base_fee_next vs the node's child header");
    }
    assert!(with_bytes >= 3, "only {with_bytes} parents carried bytes");

    let reg = &rows[labels.iter().position(|l| *l == "registration").unwrap()];
    assert_eq!((u(reg, "parent_fee"), u(reg, "B"), u(reg, "L"), u(reg, "child_fee")), (2, 7692, 1, 2));
    let at = &rows[labels.iter().position(|l| *l == "load_at_target").unwrap()];
    let (b, big_b, l) = (u(at, "parent_fee"), u(at, "B"), u(at, "L"));
    assert_eq!(l, TARGET_LOAD);
    assert!(base_fee_next(b, big_b, l - 1) < b && base_fee_next(b, big_b, l + 1) > b,
            "the at-target row does not separate hold from fall and rise");
}
