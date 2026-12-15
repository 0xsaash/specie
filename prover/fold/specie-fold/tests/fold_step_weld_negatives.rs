//! In-circuit negatives for the header welds of the production classed fold step.
//!
//! The classed fold welds the header's PoW-committed fields (stateRoot, ringRoot, executionRoot,
//! bridgeRoot, baseFee, hashPrev, rulesVersion, formatVersion) and the coinbase-to-ring leaf to the
//! proven block, ring and bridge values. This test calls `FoldProver::prove_step` directly with
//! validly mined but forged headers, so no native precheck runs and only the circuit weld can reject.
//! Each forgery must fail as a witness conflict (a copy-constraint weld). An honest control proves
//! first. `ci/mutants_fold_step.py` neutralizes each weld in turn and this test must then fail.
//! It costs one dev-FRI bake and runs in the full tier.
#[path = "common/ingress.rs"]
mod ingress;
mod common;
use common::*;
use specie_fold::config::{C, D, NHO};
use specie_fold::testkit::Sm;
use specie_fold::*;
type Proof = plonky2::plonk::proof::ProofWithPublicInputs<p3_koala_bear::KoalaBear, C, D, NHO>;
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::ring_w24::CoinbaseRing;
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};
use specie_prover::tx_wire::{self, WireTx};

const CLASS: usize = 128;

fn v1_block(c: &Consts24, r: &mut Sm, a_in: u64, a_out: u64, fee_max: u64, n: usize) -> (Vec<u8>, Vec<Word12>) {
    let mut txs = Vec::new();
    let mut coins = Vec::new();
    for _ in 0..n {
        let (coin, tx) = specie_fold::testkit::signed_spend(c, r, a_in, a_out, |_o, inp, out| WireTx::v1(fee_max, 1_000_000, vec![inp], vec![out]));
        coins.push(coin);
        txs.push(tx);
    }
    (tx_wire::serialize_producer_body(&vec![(EMISSION_INITIAL, r.word())], &txs), coins)
}

/// Drives a base fold step directly and classifies the outcome.
fn step(prover: &FoldProver, wrap: &Proof, ring: &Proof, hdr: &specie_prover::header::Header, genesis: (&[p3_koala_bear::KoalaBear], &[u8; 32])) -> FoldOutcome {
    let prev = std::panic::take_hook();
    if std::env::var("SPECIE_CLASSIFY_LOUD").is_err() { std::panic::set_hook(Box::new(|_| {})); }
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.prove_step(None, wrap, ring, &hdr.pow_words().unwrap(), 0, Some(genesis))));
    std::panic::set_hook(prev);
    classify(r, |p| prover.verify(p))
}

/// As `step`, with the ring statement and path given directly.
fn step_path(prover: &FoldProver, wrap: &Proof, statement: &[p3_koala_bear::KoalaBear], path: &[Word12], hdr: &specie_prover::header::Header, genesis: (&[p3_koala_bear::KoalaBear], &[u8; 32])) -> FoldOutcome {
    let prev = std::panic::take_hook();
    if std::env::var("SPECIE_CLASSIFY_LOUD").is_err() { std::panic::set_hook(Box::new(|_| {})); }
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.prove_step_with_ring_path(None, wrap, statement, path, &hdr.pow_words().unwrap(), 0, Some(genesis))));
    std::panic::set_hook(prev);
    classify(r, |p| prover.verify(p))
}

fn flip48(mut w: [u8; 48]) -> [u8; 48] { w[0] ^= 1; w }
/// Drives a fold step onto a previous aggregate directly, with no native precheck.
fn step_fold(prover: &FoldProver, prev: &Proof, wrap: &Proof, ring: &Proof, hdr: &specie_prover::header::Header) -> FoldOutcome {
    let p = std::panic::take_hook();
    if std::env::var("SPECIE_CLASSIFY_LOUD").is_err() { std::panic::set_hook(Box::new(|_| {})); }
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.prove_step(Some(prev), wrap, ring, &hdr.pow_words().unwrap(), 0, None)));
    std::panic::set_hook(p);
    classify(r, |p| prover.verify(p))
}

#[test]
fn fold_step_weld_negatives_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xF01D_3E1D);
    let a_in = 1_000u64;
    let a_out = a_in - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut prover = FoldProver::new(1);
    ingress::malformed_bodies(&mut prover);
    let depth = prover.ring_depth() as usize;
    let (body1, coins1) = v1_block(&c, &mut r, a_in, a_out, 100, CLASS);
    let genesis_root: Word12 = prover.seed_genesis(&coins1);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; specie_prover::header::HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let (wrap1, ring1) = prover.build_block_from_body(&dummy, &body1, CLASS).expect("block 1 builds");
    let (r1, q1) = (word_bytes12_kb(&prover.tree_root()), word_bytes12_kb(&prover.ring_root()));
    let exec1 = word_bytes12_kb(&wrap1.public_inputs[42..54]);
    let gen = (&genesis_root[..], &genesis_id);

    let honest = mine_canonicity_header_ring(genesis_id, r1, q1, exec1, 0);
    ingress::block_network_and_parent(&prover, &wrap1, &ring1, &honest.pow_words().unwrap(), gen);
    let p1 = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(||
        prover.prove_step(None, &wrap1, &ring1, &honest.pow_words().unwrap(), 0, Some(gen))
    )) {
        Ok(Ok(proof)) => proof,
        Ok(Err(err)) => panic!("control: the honest block-1 header was rejected: {err:?}"),
        Err(payload) => panic!("control: the honest block-1 header panicked: {}", panic_msg(payload)),
    };
    assert!(prover.verify(p1.clone()), "control: the honest block-1 header verifies");
    eprintln!("control ok");

    let forged: Vec<(&str, specie_prover::header::Header)> = vec![
        ("stateRoot", mine_canonicity_header_ring(genesis_id, flip48(r1), q1, exec1, 1)),
        ("ringRoot", mine_canonicity_header_ring(genesis_id, r1, flip48(q1), exec1, 2)),
        ("executionRoot", mine_canonicity_header_ring(genesis_id, r1, q1, flip48(exec1), 3)),
        ("baseFee", mine_canonicity_header_ring_basefee(genesis_id, r1, q1, exec1, 4, BASE_FEE_GENESIS + 1)),
        ("hashPrev", mine_canonicity_header_ring({ let mut g = genesis_id; g[0] ^= 1; g }, r1, q1, exec1, 5)),
        ("rulesVersion low limb (2: not the launch rule set)", specie_fold::pipeline::mine_canonicity_header_ring_rules(genesis_id, r1, q1, exec1, 8, 2)),
        ("rulesVersion high limb (RULES_VERSION + 2^16)", specie_fold::pipeline::mine_canonicity_header_ring_rules(genesis_id, r1, q1, exec1, 9, specie_prover::header::RULES_VERSION | (1 << 16))),
        ("formatVersion low limb (2: another layout)", specie_fold::pipeline::mine_canonicity_header_ring_nversion(genesis_id, r1, q1, exec1, 10, 2)),
        ("formatVersion high limb (FORMAT_VERSION + 2^16)", specie_fold::pipeline::mine_canonicity_header_ring_nversion(genesis_id, r1, q1, exec1, 11, specie_prover::header::FORMAT_VERSION | (1 << 16))),
        ("bridgeRoot", {
            let reg = specie_prover::registry_w24::Registry::seeded().root(&c);
            let null = specie_prover::nullifier_w24::Nullifier::seeded().root(&c);
            let honest_br = word_bytes12_kb(&specie_prover::hash::bridge_root_12(&c, &reg, &null, &ZERO12));
            mine_canonicity_header_ring_bridge(genesis_id, r1, q1, exec1, flip48(honest_br), 6)
        }),
    ];
    for (name, hdr) in &forged {
        assert_outcome(&format!("forged {name} (validly mined; no native precheck on prove_step)"), &step(&prover, &wrap1, &ring1, hdr, gen), "witness-conflict (copy-constraint weld)");
        eprintln!("NEG ok: {name} weld rejects (witness conflict)");
    }

    let wrong_leaf: Word12 = commitment_of_12(&c, 1, &r.word(), &r.word());
    let (rb, q_wrong) = specie_fold::prove::ring_wrap_bundle(&c, &CoinbaseRing::new_with_depth(c.clone(), depth), core::slice::from_ref(&wrong_leaf), 1);
    let (_rd, ring_wrong) = wrap_real_ring24(&rb);
    let hdr_ring = mine_canonicity_header_ring(genesis_id, r1, word_bytes12_kb(&q_wrong), exec1, 7);
    assert_outcome("forged ring leaf (a ring wrap for a leaf other than this block's coinbase)", &step(&prover, &wrap1, &ring_wrong, &hdr_ring, gen), "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: ring leaf_new weld rejects (witness conflict)");

    let (_e, cb, _m, _txs) = tx_wire::deserialize_producer_body_v2(&body1).expect("body1 parses");
    let cb_leaf = commitment_of_12(&c, cb[0].0, &cb[0].1, &specie_prover::hash::coinbase_salt_12(&c, 1, 0));
    let (_rb2, q_slot2) = specie_fold::prove::ring_wrap_bundle(&c, &CoinbaseRing::new_with_depth(c.clone(), depth), core::slice::from_ref(&cb_leaf), 2);
    let hdr_slot = mine_canonicity_header_ring(genesis_id, r1, word_bytes12_kb(&q_slot2), exec1, 12);
    // prove_step checks the ring path natively, so this forgery goes through prove_step_with_ring_path
    // with its own consistent path: only the in-circuit slot weld can reject it.
    let mut ring_s2 = CoinbaseRing::new_with_depth(c.clone(), depth);
    let (q0, old2, path2) = (ring_s2.root(), ring_s2.leaf(2), ring_s2.path(2));
    ring_s2.push(2, core::slice::from_ref(&cb_leaf));
    assert_eq!(ring_s2.root(), q_slot2, "fixture precondition: the forged statement is the slot-2 wrap's");
    let stmt_slot2 = specie_prover::air::ring24::public_inputs(&old2, &ring_s2.leaf(2), &q0, &ring_s2.root(), 2);
    assert_outcome("forged ring slot (this block's coinbase ring-wrapped at height 2's slot)", &step_path(&prover, &wrap1, &stmt_slot2, &path2, &hdr_slot, gen), "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: ring slot weld rejects (witness conflict)");

    assert_eq!(cb.len(), 1, "fixture precondition: this block has a SINGLE coinbase output (has2 = 0)");
    let second_lane: Word12 = commitment_of_12(&c, 2, &r.word(), &r.word());
    assert_ne!(second_lane.to_vec(), specie_prover::poseidon2_w24::ZERO12.to_vec(), "the 2nd lane must be a real coin, else the two-lane fold equals the one-lane one");
    let (rb3, q_arity) = specie_fold::prove::ring_wrap_bundle(&c, &CoinbaseRing::new_with_depth(c.clone(), depth), &[cb_leaf, second_lane], 1);
    let (_rd3, ring_arity) = wrap_real_ring24(&rb3);
    let hdr_arity = mine_canonicity_header_ring(genesis_id, r1, word_bytes12_kb(&q_arity), exec1, 19);
    assert_outcome("forged ring ARITY (this block's single coinbase folded as a two-lane slot leaf)", &step(&prover, &wrap1, &ring_arity, &hdr_arity, gen), "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: ring leaf ARITY weld rejects (witness conflict)");

    let (body2, coins2) = v1_block(&c, &mut r, a_in, a_out, 100, CLASS);
    let r1_prime = prover.seed_genesis(&coins2);
    assert_ne!(word_bytes12_kb(&r1_prime), r1, "the held tree diverged from the attested R1");
    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let (wrap2, ring2) = prover.build_block_from_body(&dummy, &body2, CLASS).expect("block 2 builds on the diverged tree");
    let (r2, q2) = (word_bytes12_kb(&prover.tree_root()), word_bytes12_kb(&prover.ring_root()));
    let exec2 = word_bytes12_kb(&wrap2.public_inputs[42..54]);
    let hdr2 = mine_canonicity_header_ring(honest.id(), r2, q2, exec2, 13);
    assert_outcome("forged entering root (block-2 wrap entering R1' ≠ agg(1).r_latest)", &step_fold(&prover, &p1, &wrap2, &ring2, &hdr2), "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: entering-root continuity weld rejects (witness conflict)");
}
