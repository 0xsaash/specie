//! Live-genesis fixture: the fold base step's network pins, end to end.
//! A seeded KAT chain differs from the pinned live genesis, so it cannot exercise the authenticated
//! first-step path. `testkit::build_live_genesis_fixture` builds a chain from the empty state whose
//! block 1 has hashPrev equal to the live regtest genesis id, with coinbase-only blocks folded by the
//! production `FoldProver`. The tests (dev FRI, regtest depth, full tier) check that the aggregates
//! verify through the C ABI's authenticated path against the network pins, and that history receipts
//! for block 1 and the tip verify with the right identifiers through the native ABI.
use specie_fold::abi::{verify_aggregate_authenticated_pis, verify_history_receipt_against_pis};
use specie_fold::canonicity::HIST_OFF_CLASSED;
use specie_fold::network_pins::{live_genesis_id, r_genesis};
use specie_fold::testkit::build_live_genesis_fixture;
use specie_prover::header::Header;
use specie_prover::history_w24::{leaf, prove, MemStore};
use specie_prover::poseidon2_w24::Consts24;

#[test]
fn live_genesis_fixture_verifies_against_network_pins_dev_fri() {
    let c = Consts24::frozen();
    let gid = live_genesis_id(true);
    let f = build_live_genesis_fixture(1, 3, gid, 2);
    assert_eq!(f.genesis_root, r_genesis());
    assert_eq!(f.headers.len(), 2);
    for (i, agg) in f.step_aggs.iter().enumerate() {
        let h = i as u64 + 1;
        verify_aggregate_authenticated_pis(&f.vk_bytes, &f.headers[i], h, &f.cum_work_be_at(h), &r_genesis(), &gid, agg)
            .unwrap_or_else(|rc| panic!("agg({h}) must verify against the LIVE pins (rc {rc})"));
    }
    let tip_pis = verify_aggregate_authenticated_pis(&f.vk_bytes, &f.headers[1], 2, &f.cum_work_be, &r_genesis(), &gid, &f.step_aggs[1]).unwrap();
    let mut store = MemStore::new();
    store.push(&c, leaf(&c, &gid));
    for hb in &f.headers { store.push(&c, leaf(&c, &Header::deserialize(hb).id())); }
    for h in 1..=2u64 {
        let p = prove(&store, h).unwrap();
        let id = verify_history_receipt_against_pis(&tip_pis, HIST_OFF_CLASSED, specie_prover::signing_domain::Network::Regtest, h, &f.headers[h as usize - 1], &p.path)
            .unwrap_or_else(|rc| panic!("receipt for block {h} against the live-genesis aggregate (rc {rc})"));
        assert_eq!(id, Header::deserialize(&f.headers[h as usize - 1]).id());
    }
    let p0 = prove(&store, 0).unwrap();
    assert_eq!(p0.path.len(), 1);
    eprintln!("live-genesis fixture (regtest, dev FRI): 2 aggregates verify against the wrapper pins; receipts for blocks 1 and 2 verify");
}

#[test]
fn testnet_live_fixture_uses_the_network_named_by_its_genesis() {
    let gid = live_genesis_id(false);
    let f = build_live_genesis_fixture(1, 7, gid, 1);
    verify_aggregate_authenticated_pis(
        &f.vk_bytes, &f.headers[0], 1, &f.cum_work_be, &r_genesis(), &gid, &f.step_aggs[0],
    ).expect("the depth-7 live fixture must bind testnet, not the prover default regtest");
}
