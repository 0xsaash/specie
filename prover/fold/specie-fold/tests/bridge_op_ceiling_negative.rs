//! Negative test for the fold's bridge-operation ceiling: a block may carry at most
//! `MAX_BRIDGE_PROOFS` (32) bridge operations. A block of 33 registrations is refused by
//! `build_block_from_body` after the fast trace build and before `prove()`, so only the dev bake is
//! needed. The transactions are well formed and fit the 256 signature class, and the test checks that
//! the refusal comes from the ceiling guard itself, not from an earlier check.
//! Run with --release (dev FRI); one dev FoldProver bake, so full-tier fold lane only.

use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::*;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::registry_w24::{within_bridge_op_ceiling, MAX_BRIDGE_PROOFS};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::tx_wire::{self, RegParams, WireTx};

const CLASS: usize = 256;
const SM_SEED: u64 = 0x4B31_9E5D;
const HEIGHT: u64 = 1;
const EMISSION: u64 = specie_prover::state_machine::EMISSION_INITIAL;
const FEE_MAX: u64 = 1_000;
const N_OPS: usize = MAX_BRIDGE_PROOFS as usize + 1;
const PROVE_SRC: &str = include_str!("../src/prove.rs");

fn register_spend(c: &Consts24, r: &mut Sm, fee_max: u64) -> (Word12, WireTx, u64) {
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in = reg_fee + rfee + 500_000;
    let sec_reg = specie_prover::state_machine::sec_fee(HEIGHT, a_in);
    let a_out = a_in - reg_fee - rfee - sec_reg;
    let params = RegParams {
        burn_contract: r.word(),
        anchor_genesis: r.word(),
        recovery_rule: r.word(),
        release_vk_commit: r.word(),
        envelope_version: 1,
        staleness_window: 100,
    };
    let (coin, tx) = signed_spend(c, r, a_in, a_out, move |_owner, inp, out| {
        WireTx::bridge_register(fee_max, 1_000_000, vec![inp], vec![out], params)
    });
    (coin, tx, sec_reg)
}

/// Genesis coins, the 33 registrations, and a coinbase paying emission plus every security fee, so a
/// refusal cannot come from coinbase accounting.
fn scenario(c: &Consts24) -> (Vec<Word12>, Vec<WireTx>, Vec<(u64, Word12)>) {
    let mut r = Sm(SM_SEED);
    let (mut coins, mut txs, mut sec) = (Vec::new(), Vec::new(), 0u64);
    for _ in 0..N_OPS {
        let (coin, tx, s) = register_spend(c, &mut r, FEE_MAX);
        coins.push(coin);
        txs.push(tx);
        sec += s;
    }
    let cbo = r.word();
    (coins, txs, vec![(EMISSION + sec, cbo)])
}

/// The scenario body, placed by the reference producer policy against the genesis state. The node
/// validates placement before counting bridge operations, so an unplaced body would be refused for the
/// wrong reason.
fn placed_body() -> Vec<u8> {
    let c = Consts24::frozen();
    let (coins, txs, cb) = scenario(&c);
    let mut tree = specie_prover::indexed_tree_w24::BlockStateTree::new(c.clone(), specie_fold::bundle::STATE_DEPTH);
    for coin in &coins { tree.insert(*coin); }
    tree.commit_block();
    specie_fold::place_body_against(&tree, &[], 1, &tx_wire::serialize_producer_body(&cb, &txs), CLASS)
        .expect("the body places (every input is a genesis coin)")
}

/// The header the scenario runs under. The ceiling guard fires before the base fee is read, so a
/// placeholder header is enough.
fn scenario_header() -> [u8; specie_prover::header::HEADER_LEN] {
    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    hdr
}

/// No-bake boundary: the placed body parses, holds 33 registrations and no releases, and is one
/// operation over the ceiling. This rules out malformed framing as the reason for the fold's refusal.
#[test]
fn negative_body_is_well_formed_and_over_budget() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let body = placed_body();
    let (_coinbase_total, coinbase, txs, releases) = tx_wire::deserialize_producer_body_with_releases(&body)
        .expect("placed body parses");
    assert_eq!(coinbase.len(), 1);
    assert_eq!(txs.len(), N_OPS);
    assert!(releases.is_empty());
    assert!(txs.iter().all(|t| t.version == 3 && t.reg_params.is_some()));
    assert!(within_bridge_op_ceiling(0, N_OPS - 1, 0));
    assert!(!within_bridge_op_ceiling(0, N_OPS, 0));
}

/// The bake half: the fold refuses the 33-operation block at the ceiling guard and advances no tip.
#[test]
fn block_over_the_bridge_op_ceiling_is_rejected() {
    // The signing domain is network-specific and `FoldProver` builds for regtest; a fixture that does
    // not declare a network signs for mainnet and is refused at the signature gate instead.
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let (coins, txs, cb) = scenario(&c);

    let mut prover = FoldProver::new(1); // dev FRI
    let _root = prover.seed_genesis(&coins); // every input's S-path resolves, so the block reaches the guard
    let hdr = scenario_header();

    let body = tx_wire::serialize_producer_body(&cb, &txs);
    let body = prover.place_body(&body, CLASS).expect("reference placement");
    assert_eq!(body, placed_body(), "the two test paths place different bodies");
    let _ = specie_fold::take_last_refusal();
    let out = prover.build_block_from_body(&hdr, &body, CLASS);
    assert!(out.is_none(), "a block of {N_OPS} bridge operations must be refused");
    match specie_fold::take_last_refusal() {
        Some(specie_fold::BuildRefusal::Reject { line }) => {
            let guard = PROVE_SRC.lines().nth(line as usize - 2).unwrap_or("");
            assert!(guard.contains("within_bridge_op_ceiling"),
                "refused at prove.rs:{line}, not at the bridge-op ceiling guard (line before reads {guard:?})");
        }
        other => panic!("expected a refusal at the bridge-op ceiling guard, got {other:?}"),
    }
    assert_eq!(prover.height(), 0, "a refused block must not advance the producer tip");
}
