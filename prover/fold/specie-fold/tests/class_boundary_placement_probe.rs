//! Diagnostic probe for body placement at the class-128 capacity boundary, with no proving or bake.
//! `place_body_against` takes a `BlockStateTree` directly, so whether a body places can be answered
//! in seconds instead of through a long fold run (see `class_boundary_prove`).
//! The test walks the output count up through the boundary and reports which counts place, so a
//! refusal is located rather than guessed at. A 1-output control must always place.
//!
//!     cargo test --release --test class_boundary_placement_probe -- --ignored --nocapture

use specie_fold::testkit::{signed_spend, Sm};
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{
    block_capacity_class, block_capacity_load, block_capacity_segs, realized_fee, sec_fee, vsize, FLOOR,
    MAX_OUTPUTS,
};
use specie_prover::tx_wire::{self, WireOutput, WireTx};

fn multi_out_spend(c: &Consts24, r: &mut Sm, n_out: usize) -> (Word12, WireTx) {
    let per_out = FLOOR;
    let out_total = per_out * n_out as u64;
    let rfee = realized_fee(specie_prover::state_machine::BASE_FEE_GENESIS, vsize(1, 1, n_out));
    let mut a_in = out_total;
    for _ in 0..8 {
        a_in = out_total + rfee + sec_fee(1, a_in);
    }
    assert_eq!(a_in - out_total - rfee - sec_fee(1, a_in), 0, "conservation must close");
    let owners: Vec<Word12> = (1..n_out).map(|_| r.word()).collect();
    let salts: Vec<Word12> = (1..n_out).map(|_| r.word()).collect();
    signed_spend(c, r, a_in, per_out, |_o, inp, out| {
        let mut outs = vec![out];
        for k in 1..n_out {
            outs.push(WireOutput { amount: per_out, owner: owners[k - 1], salt: salts[k - 1], idx: 0 });
        }
        WireTx::v1(specie_prover::hash::A_MAX, 1_000_000, vec![inp], outs)
    })
}

/// Builds `n_txs` one-input txs carrying `n_outputs` outputs and returns (segs, load, class, placed).
fn try_place(n_txs: usize, n_outputs: usize, class: usize) -> (u64, u64, Option<u64>, bool) {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xB0_1111_DA);

    assert!(n_outputs >= n_txs && n_outputs <= n_txs * MAX_OUTPUTS,
            "{n_outputs} outputs cannot be split over {n_txs} txs of 1..={MAX_OUTPUTS}");
    let base = n_outputs / n_txs;
    let extra = n_outputs % n_txs;
    let per_tx: Vec<usize> = (0..n_txs).map(|i| base + usize::from(i < extra)).collect();
    assert_eq!(per_tx.iter().sum::<usize>(), n_outputs);

    let cb_owner = r.word();
    let coinbase = vec![(specie_prover::state_machine::EMISSION_INITIAL, cb_owner)];
    let mut coins = Vec::new();
    let mut txs = Vec::new();
    for &n_out in &per_tx {
        let (coin, tx) = multi_out_spend(&c, &mut r, n_out);
        coins.push(coin);
        txs.push(tx);
    }
    let body = tx_wire::serialize_producer_body(&coinbase, &txs);

    // The state tree depth is STATE_DEPTH, not the coinbase ring depth; with the wrong depth no seeded
    // coin is found and every body is refused, including the control.
    let mut tree = BlockStateTree::new(c.clone(), specie_fold::bundle::STATE_DEPTH);
    for &cm in &coins {
        tree.insert(cm);
    }
    tree.commit_block();

    let csegs = block_capacity_segs(1, n_txs as u64, n_outputs as u64, 0, 0, 0, 0);
    let load = block_capacity_load(1, n_txs as u64, n_outputs as u64, 0, 0, 0, 0);
    let (_emission, _coinbase, _matured, re_txs, _releases, _witnesses) =
        specie_prover::tx_wire::deserialize_producer_body_with_releases_and_witnesses_v2(&body)
            .expect("THE PARSE: the body this probe just serialized must parse, or the refusal is a \
                     serialize/deserialize mismatch and says nothing about the class boundary");
    let mut missing = 0usize;
    for tx in &re_txs {
        for inp in &tx.inputs {
            if !tree.contains(&specie_prover::hash::commitment_of_12(&c, inp.amount, &inp.owner, &inp.salt)) {
                missing += 1;
            }
        }
    }
    if missing > 0 {
        println!("      !! {missing} input commitment(s) absent from the seeded tree -- placement cannot                   succeed and the refusal says nothing about the class boundary");
    }
    let placed = specie_fold::prove::place_body_against(&tree, &[], 1, &body, class).is_some();
    (csegs, load, block_capacity_class(load), placed)
}

#[test]
#[ignore = "diagnostic probe: locates the placement refusal without a bake"]
fn which_output_counts_place_at_class_128() {
    println!("  n_txs n_out  csegs  load  class  places");
    for n_outputs in [100usize, 500, 900, 985, 989, 990, 991, 992] {
        let (csegs, load, cls, placed) = try_place(31, n_outputs, 128);
        println!("    31   {:4}  {:5}  {:4}  {:?}  {}", n_outputs, csegs, load, cls, placed);
    }
    let (csegs, load, cls, placed) = try_place(31, 31, 128);
    println!("  control 1-out txs: csegs {} load {} class {:?} places {}", csegs, load, cls, placed);
    assert!(placed, "the 1-out control must place, or the probe itself is wrong");
}
