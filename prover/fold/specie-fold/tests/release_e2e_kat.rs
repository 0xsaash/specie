//! Consumer of the op-4 release end-to-end vector in node/test/fixtures/bridge_release_e2e.json.
//! The node is the primary consumer. These checks pin invariants that do not depend on FRI, so the
//! vector cannot drift into a self-consistent but wrong state:
//!   the gross-debit and net-debit bridge roots differ (the negative control is not vacuous);
//!   gross debit equals net plus the release fee, and the net-debit reserve is exactly one fee higher;
//!   the released coin and nullifier are word-shaped and the coin matches its derivation;
//!   the ramp no-op blocks precede the release, and the spend block consumes the released coin.

use serde_json::Value;
use specie_prover::state_machine::release_fee;

#[test]
fn release_e2e_kat_differential_is_real() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../node/test/fixtures/bridge_release_e2e.json");
    let js: Value = serde_json::from_str(
        &std::fs::read_to_string(path).expect("read node/test/fixtures/bridge_release_e2e.json"),
    )
    .expect("parse release e2e kat");

    let b_rel = &js["block_release"];
    let rel = &b_rel["release"];
    let net = rel["net"].as_u64().expect("release.net");
    let gross = rel["gross_debit"].as_u64().expect("gross_debit");
    let fee = release_fee(b_rel["height"].as_u64().expect("block_release.height"), gross);
    assert_eq!(js["release_fee"].as_u64().expect("release_fee"), fee, "the vector's release_fee is the consensus fee at the release height");

    assert_eq!(gross, net + fee, "gross_debit must be net + the release fee (the reserve is debited GROSS, not net)");

    let gross_root = b_rel["post_bridge_root"].as_str().expect("post_bridge_root");
    let neg = &b_rel["negative_control_net_debit"];
    let net_root = neg["post_bridge_root"].as_str().expect("negative_control.post_bridge_root");
    assert_ne!(
        gross_root, net_root,
        "the net-debit negative control MUST differ from the GROSS post_bridge_root — else the differential is vacuous"
    );

    let bal = b_rel["reserve_balance_after"].as_u64().expect("reserve_balance_after");
    let bal_net = neg["reserve_balance_after"].as_u64().expect("negative_control.reserve_balance_after");
    assert_eq!(bal_net, bal + fee, "net-debit reserve is exactly one release fee higher than the GROSS-debited reserve");

    assert_eq!(rel["released_coin"].as_str().expect("released_coin").len(), 96, "released_coin is a 48-byte word");
    assert_eq!(rel["nf"].as_str().expect("nf").len(), 96, "nf is a 48-byte word");
    {
        use specie_prover::tx_wire::{word_from_bytes_12, word_to_bytes_12};
        let w = |k: &str| -> [u8; 48] {
            let h = rel[k].as_str().expect(k);
            let v: Vec<u8> = (0..48).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).expect("hex")).collect();
            v.try_into().unwrap()
        };
        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        let derived = specie_prover::hash::bridge_released_coin_12(&c, net, &word_from_bytes_12(&w("dest")), &word_from_bytes_12(&w("nf")));
        assert_eq!(w("released_coin"), word_to_bytes_12(&derived),
            "released_coin must equal bridge_released_coin_12(net, dest, nf) = commit(net, dest, derived salt) — the vector is stale or mis-derived");
    }

    let agg_lag = js["agg_lag"].as_u64().expect("agg_lag (post-ramp schema)");
    let noops = js["ramp_noop_blocks"].as_array().expect("ramp_noop_blocks");
    assert_eq!(noops.len() as u64, agg_lag.saturating_sub(2), "ramp_noop_blocks covers heights 3..=AGG_LAG");
    for nb in noops {
        assert_eq!(nb["op_type"].as_u64(), Some(0), "a ramp no-op block carries no bridge op (op_type 0)");
    }
    assert_eq!(b_rel["height"].as_u64(), Some(agg_lag + 1), "the REAL release is at the first post-ramp height (AGG_LAG+1)");

    assert_eq!(js["block1_register"]["op_type"].as_u64(), Some(5), "block1 is op-5 (register)");
    assert_eq!(js["block2_lock"]["op_type"].as_u64(), Some(3), "block2 is op-3 (lock)");
    assert_eq!(b_rel["op_type"].as_u64(), Some(4), "block_release is op-4 (release)");

    let b_spend = &js["block_spend"];
    assert_eq!(b_spend["op_type"].as_u64(), Some(0), "the spend carries no bridge op (op_type 0)");
    assert_eq!(
        b_spend["height"].as_u64(),
        Some(agg_lag + 2),
        "the spend is the block AFTER the release (AGG_LAG+2) — the released leaf must already be in S"
    );
    assert_eq!(
        b_spend["spent_coin"].as_str().expect("block_spend.spent_coin"),
        rel["released_coin"].as_str().expect("released_coin"),
        "block_spend MUST consume exactly the coin block_release inserted (the recipient's opening)"
    );
    for k in ["body_hex", "txid", "post_state_root", "post_ring_root", "post_bridge_root", "execution_root"] {
        let v = b_spend[k].as_str().unwrap_or_else(|| panic!("block_spend.{k}"));
        assert!(!v.is_empty() && v.len() % 2 == 0, "block_spend.{k} is even-length hex");
        assert!(v.bytes().all(|c| c.is_ascii_hexdigit()), "block_spend.{k} is hex");
    }
    for k in ["txid", "post_state_root", "post_ring_root", "post_bridge_root", "execution_root"] {
        assert_eq!(b_spend[k].as_str().unwrap().len(), 96, "block_spend.{k} is a 48-byte word");
    }
    assert_ne!(
        b_spend["post_state_root"].as_str().unwrap(),
        b_rel["post_state_root"].as_str().expect("block_release.post_state_root"),
        "the spend must CHANGE the state root (it consumes the released leaf and inserts its outputs)"
    );
    assert_ne!(
        b_spend["execution_root"].as_str().unwrap(),
        b_rel["execution_root"].as_str().expect("block_release.execution_root"),
        "the spend's executionRoot must differ from the release's — different op sequences"
    );
    assert_ne!(
        b_spend["post_bridge_root"].as_str().unwrap(),
        b_rel["post_bridge_root"].as_str().expect("block_release.post_bridge_root"),
        "bridgeRoot folds the block's own bridge-op digest, so a no-bridge-op block must differ from the release's"
    );
}
