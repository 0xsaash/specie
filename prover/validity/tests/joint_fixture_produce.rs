//! Builds a coherent two-block chain fixture: genesis and block 1, produced by a single run.
//!
//! Configuration: ring depth 7 (128 slots) as the formal RingModel requires, state depth 30,
//! timestamps one target interval apart, and nBits read from the ASERT anchor in
//! `conformance/difficulty_kats.json`. An easier value such as 0x207fffff cannot occur in a valid
//! chain, because the target is clamped to MAX_TARGET (2^232) and the difficulty rule would reject it.
//!
//! Block 1's difficulty is checked against production's own rule (the anchor's `target_nbits`),
//! and its chain link, proof of work, state transition and ring transition are checked rather than
//! assumed. This costs real mining, about 2^24 hashes per block. Block 2, the body and state export
//! and the Lean-side obligations are not part of this stage.

use p3_field::AbstractField;
use specie_prover::difficulty;
use specie_prover::hash::{bridge_root_12, coinbase_salt_12, commitment_of_12};
use specie_prover::header::{self, meets_target, target_from_nbits, Header, RULES_VERSION, ROOT_LEN};
use specie_prover::indexed_tree_w24::{apply_block, Block, State};
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, F};
use specie_prover::registry_w24::Registry;
use specie_prover::ring_w24::CoinbaseRing;
use specie_prover::state_machine::{emission, BASE_FEE_GENESIS, F_FEE};

#[path = "common/fixture_fee.rs"]
mod fixture_fee;
use specie_prover::tx_wire::{coinbase_leaf, matured_leaf, serialize_producer_body_v2, word_to_bytes_12};

const DIFF_KATS: &str = include_str!("../../../conformance/difficulty_kats.json");

fn anchor_nbits() -> u32 {
    let k = "\"target_nbits\"";
    let i = DIFF_KATS.find(k).expect("the KAT must carry the anchor's target_nbits");
    let rest = &DIFF_KATS[i + k.len()..];
    let a = rest.find("0x").expect("a 0x-prefixed compact target") + 2;
    let b = a + rest[a..].find('"').expect("the value's closing quote");
    u32::from_str_radix(&rest[a..b], 16).expect("a hex compact target")
}
const T_GENESIS: u32 = 1_700_000_000;
const INTERVAL: u32 = 600;

fn w48(w: &Word12) -> [u8; ROOT_LEN] {
    word_to_bytes_12(w)
}

fn owner_at(height: u64) -> Word12 {
    let c = Consts24::frozen();
    let a: Word12 = core::array::from_fn(|i| F::from_canonical_u64(height * 12 + i as u64 + 1));
    let b: Word12 = core::array::from_fn(|i| F::from_canonical_u64(height + 7 * i as u64 + 3));
    hash_two_n12(&c, &a, &b)
}

fn empty_bridge_root(c: &Consts24) -> Word12 {
    let reg = Registry::default();
    let nul = Nullifier::default();
    let zero: Word12 = core::array::from_fn(|_| F::zero());
    bridge_root_12(c, &reg.root(c), &nul.root(c), &zero)
}

fn mine(c: &Consts24, hdr: &Header, target: &[u8; 32], threads: u32, cap: u32) -> Option<(u32, [u8; 32])> {
    use std::sync::atomic::{AtomicU32, Ordering};
    let best = AtomicU32::new(u32::MAX);
    std::thread::scope(|sc| {
        for tid in 0..threads {
            let best = &best;
            sc.spawn(move || {
                let mut h = hdr.clone();
                let mut n = tid;
                while n < cap {
                    if n > best.load(Ordering::Relaxed) {
                        break;
                    }
                    h.n_nonce = n;
                    if let Some(d) = h.pow_hash(c) {
                        if meets_target(&d, target) {
                            best.fetch_min(n, Ordering::Relaxed);
                            break;
                        }
                    }
                    n += threads;
                }
            });
        }
    });
    let n = best.load(Ordering::Relaxed);
    if n == u32::MAX {
        return None;
    }
    let mut h = hdr.clone();
    h.n_nonce = n;
    Some((n, h.pow_hash(c).expect("the winning header must hash")))
}

fn mine_threads() -> u32 {
    std::env::var("SPECIE_FIXTURE_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(16)
}

#[test]
fn genesis_and_block_one_are_built_and_checked_by_one_run() {
    let nbits = anchor_nbits();
    let c = Consts24::frozen();

    let mut st = State::new(Consts24::frozen());
    let mut ring = CoinbaseRing::new(Consts24::frozen());
    assert_eq!(ring.depth(), 7, "the formal RingModel hard-codes depth 7");
    assert_eq!(ring.slots(), 128, "…and 128 slots");
    let exec_empty: Word12 = core::array::from_fn(|_| F::zero());
    let bridge_empty = empty_bridge_root(&c);

    let gen_body = serialize_producer_body_v2(&[], &[], &[]);
    let gen_payload_root = header::payload_root(&[matured_leaf(&[])]);
    let genesis = Header {
        n_version: 1,
        hash_prev: [0u8; 32],
        payload_root: gen_payload_root,
        n_time: T_GENESIS,
        n_bits: nbits,
        n_nonce: 0,
        state_root: w48(&st.root()),
        rules_version: RULES_VERSION,
        extra_nonce: 0,
        ring_root: w48(&ring.root()),
        execution_root: w48(&exec_empty),
        bridge_root: w48(&bridge_empty),
        base_fee: BASE_FEE_GENESIS,
    };
    let genesis_id = genesis.id();

    let amount = emission(1);
    let owner = owner_at(1);
    let salt = coinbase_salt_12(&c, 1, 0);
    let b1_body = serialize_producer_body_v2(&[(amount, owner)], &[], &[]);
    let b1_payload_root = header::payload_root(&[coinbase_leaf(&[(amount, owner)]), matured_leaf(&[])]);

    let st_before = st.root();
    let journal = apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![] })
        .expect("a coinbase-only block must apply");
    assert!(journal.is_empty(), "no state effects to journal");
    assert_eq!(st.root(), st_before, "the coinbase-only transition must preserve the state root");

    let slot = ring.slot_of(1);
    assert_eq!(slot, 1, "height 1 deposits into slot 1");
    ring.push(slot, &[commitment_of_12(&c, amount, &owner, &salt)]);

    assert_eq!(
        gen_body.len() as u64, fixture_fee::body_len(0),
        "the literal body is the occupancy metric PLUS the 4-byte placement overhead the metric excludes"
    );
    let b1_base_fee = fixture_fee::base_fee_for_child(genesis.base_fee, 0);

    let mut b1 = Header {
        n_version: 1,
        hash_prev: genesis_id,
        payload_root: b1_payload_root,
        n_time: T_GENESIS + INTERVAL,
        n_bits: nbits,
        n_nonce: 0,
        state_root: w48(&st.root()),
        rules_version: RULES_VERSION,
        extra_nonce: 0,
        ring_root: w48(&ring.root()),
        execution_root: w48(&exec_empty),
        bridge_root: w48(&bridge_empty),
        base_fee: b1_base_fee,
    };

    let target = target_from_nbits(nbits).expect("the anchor's compact target must decode");
    let (nonce, b1_pow) = mine(&c, &b1, &target, mine_threads(), 1 << 29)
        .expect("no nonce met MAX_TARGET in 2^29 tries — implausible");
    b1.n_nonce = nonce;

    assert_eq!(b1.hash_prev, genesis_id, "block 1's parent link IS the genesis identifier");
    assert_eq!(b1.id(), b1_pow, "the block id IS its PoW hash");
    assert!(meets_target(&b1.id(), &target), "block 1 must meet its own target");
    assert_eq!(b1.n_time, genesis.n_time + INTERVAL, "timestamps strictly increase (39.1)");

    let round_trip = header::nbits_from_target(&target);
    assert_eq!(round_trip, nbits, "the anchor's compact target must be canonically encoded");
    let prescribed_h2 = difficulty::asert_nbits(
        1,
        b1.n_time as i64,
        &target,
        2,
        b1.n_time as i64,
        &target,
    );
    assert_eq!(
        prescribed_h2, nbits,
        "block 2's nBits must BE the ASERT output at its own timestamps — not a value chosen to match"
    );
    assert_eq!(amount, 50_000_000, "the emission amount at height 1");
    assert_eq!(BASE_FEE_GENESIS, F_FEE, "the genesis base fee IS the base-fee floor, pinned at 2");
    assert!(b1_base_fee >= F_FEE, "the base fee may never fall below its floor");

    let amount2 = emission(2);
    let owner2 = owner_at(2);
    let salt2 = coinbase_salt_12(&c, 2, 0);
    let b2_body = serialize_producer_body_v2(&[(amount2, owner2)], &[], &[]);
    let b2_payload_root = header::payload_root(&[coinbase_leaf(&[(amount2, owner2)]), matured_leaf(&[])]);

    let st_before2 = st.root();
    let journal2 = apply_block(&mut st, &Block { coinbase_matured: vec![], txs: vec![] })
        .expect("block 2 must apply");
    assert!(journal2.is_empty(), "no state effects at height 2 either");
    assert_eq!(st.root(), st_before2, "height 2 must also preserve the state root");

    let slot2 = ring.slot_of(2);
    assert_eq!(slot2, 2, "height 2 deposits into slot 2");
    assert_ne!(slot2, slot, "the two blocks must occupy DIFFERENT ring slots — no maturation");
    ring.push(slot2, &[commitment_of_12(&c, amount2, &owner2, &salt2)]);

    assert_eq!(
        b1_body.len() as u64, fixture_fee::body_len(1),
        "block 1's literal body is its occupancy metric plus the same 4-byte placement overhead"
    );
    let b2_base_fee = fixture_fee::base_fee_for_child(b1.base_fee, 1);

    let mut b2 = Header {
        n_version: 1,
        hash_prev: b1.id(),
        payload_root: b2_payload_root,
        n_time: T_GENESIS + 2 * INTERVAL,
        n_bits: nbits,
        n_nonce: 0,
        state_root: w48(&st.root()),
        rules_version: RULES_VERSION,
        extra_nonce: 0,
        ring_root: w48(&ring.root()),
        execution_root: w48(&exec_empty),
        bridge_root: w48(&bridge_empty),
        base_fee: b2_base_fee,
    };
    let (nonce2, _) = mine(&c, &b2, &target, mine_threads(), 1 << 29)
        .expect("no nonce met MAX_TARGET for block 2 in 2^29 tries");
    b2.n_nonce = nonce2;

    assert_eq!(b2.hash_prev, b1.id(), "block 2's parent link IS block 1's identifier");
    assert!(meets_target(&b2.id(), &target), "block 2 must meet its own target");
    assert!(b2.n_time > b1.n_time && b1.n_time > genesis.n_time, "timestamps strictly increase");
    assert!(b2_base_fee >= F_FEE, "the base fee may never fall below its floor");
    assert_ne!(b1.ring_root, genesis.ring_root, "block 1's deposit must move the ring root");
    assert_ne!(b2.ring_root, b1.ring_root, "block 2's deposit must move it again");
    assert_ne!(b2.ring_root, genesis.ring_root, "and block 2's must differ from genesis's");

    let mut out = String::new();
    out.push_str("-- AUTO-GENERATED by prover/validity/tests/joint_fixture_produce.rs -- DO NOT EDIT.\n");
    out.push_str("-- Regenerate: RefChain_FIXTURE_WRITE=1 cargo test --release --test joint_fixture_produce\n");
    out.push_str("--\n-- ONE COHERENT TWO-BLOCK CHAIN, produced by a single run: genesis, block 1, block 2.\n");
    out.push_str(&format!(
        "-- CONFIGURATION, DERIVED NOT CHOSEN: ring depth 7 / 128 slots, state depth 30, timestamps one\n\
         -- target interval (600 s) apart, and nBits 0x{nbits:08x} -- the ASERT anchor's own target_nbits\n\
         -- from conformance/difficulty_kats.json, which is MAX_TARGET (2^232). Both branches of the\n\
         -- difficulty rule are CHECKED by the producing run: height 1 against MAX_TARGET_NBITS, height 2\n\
         -- against asert_nbits at these timestamps (dt = 0, so the rule is stationary).\n"
    ));
    out.push_str("--\n-- WHAT THIS IS NOT: evidence of native validity. It is the DATA the Lean obligations read.\n\n");
    out.push_str("namespace Specie.RefChainChainFixture\n\n");
    let hdr = |n: &str, h: &Header| format!("/-- {n}'s canonical 292 bytes -/\ndef {n}Header : List Nat := [{}]\n\n",
        h.serialize().iter().map(|b| b.to_string()).collect::<Vec<_>>().join(", "));
    let body = |n: &str, b: &[u8]| format!("/-- {n}'s body bytes -/\ndef {n}Body : List Nat := [{}]\n\n",
        b.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "));
    let w = |n: &str, x: &[u8]| format!("def {n} : List Nat := [{}]\n\n",
        x.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(", "));
    out.push_str(&hdr("genesis", &genesis));
    out.push_str(&body("genesis", &gen_body));
    out.push_str(&hdr("b1", &b1));
    out.push_str(&body("b1", &b1_body));
    out.push_str(&hdr("b2", &b2));
    out.push_str(&body("b2", &b2_body));
    out.push_str("/-- the identifiers, each its header's own PoW hash -/\n");
    out.push_str(&w("genesisId", &genesis.id()));
    out.push_str(&w("b1Id", &b1.id()));
    out.push_str(&w("b2Id", &b2.id()));
    out.push_str("/-- the state root, unchanged across both blocks, and the three ring roots -/\n");
    out.push_str(&w("stateRoot", &w48(&st.root())));
    out.push_str(&w("ringRootGenesis", &genesis.ring_root));
    out.push_str(&w("ringRootB1", &b1.ring_root));
    out.push_str(&w("ringRootB2", &b2.ring_root));
    let prepow = |h: &Header| -> (Vec<u8>, Vec<u8>) {
        let d = h.pow_digest(&c).expect("a canonical header must have a precommit");
        let dig = header::pow_digest_bytes(&d);
        let ser = h.serialize();
        let mut pre = Vec::with_capacity(4 + 4 + header::PREFIX_LEN + dig.len());
        pre.extend_from_slice(&header::DOM_POW_OUTER.to_be_bytes());
        pre.extend_from_slice(&(header::PREFIX_LEN as u32).to_le_bytes());
        pre.extend_from_slice(&ser[..header::PREFIX_LEN]);
        pre.extend_from_slice(&dig);
        (dig.to_vec(), pre)
    };
    out.push_str("/-- the Poseidon2 PoW precommits (`pow_digest`, 48 bytes) and the Blake3 preimages\n");
    out.push_str("    (`DOM_POW_OUTER ‖ len ‖ header[0,292) ‖ precommit`, 348 bytes) -/\n");
    for (n, h) in [("genesis", &genesis), ("b1", &b1), ("b2", &b2)] {
        let (dig, pre) = prepow(h);
        out.push_str(&w(&format!("{n}Dig"), &dig));
        out.push_str(&w(&format!("{n}Pre"), &pre));
    }
    out.push_str("end Specie.RefChainChainFixture\n");

    let path = "../../formal/instances/RefChainChainFixture.lean";
    if std::env::var("RefChain_FIXTURE_WRITE").is_ok() {
        std::fs::write(path, &out).unwrap();
        eprintln!("wrote {path}");
    } else if let Ok(golden) = std::fs::read_to_string(path) {
        assert_eq!(out, golden, "the chain fixture drifted — regenerate with RefChain_FIXTURE_WRITE=1");
    } else {
        eprintln!("NOTE {path} absent — run once with RefChain_FIXTURE_WRITE=1");
    }

    println!("CONFIGURATION: ring depth 7 / 128 slots, state depth 30, nBits 0x{nbits:08x} (ASERT anchor)");
    println!("               PARAMETERISED — not a deployed-network configuration");
    println!("genesis id       = {}", hex(&genesis_id));
    println!("genesis payload  = {}", hex(&gen_payload_root));
    println!("genesis body len = {}", gen_body.len());
    println!("b1 id (pow hash) = {}", hex(&b1.id()));
    println!("b1 nonce found   = {nonce}");
    println!("b1 payload root  = {}", hex(&b1_payload_root));
    println!("b1 body len      = {}", b1_body.len());
    println!("b1 base fee      = {b1_base_fee}  (genesis {BASE_FEE_GENESIS} = F_FEE floor)");
    println!("b1 ring root     = {}", hex(&b1.ring_root));
    println!("b2 ring root     = {}", hex(&b2.ring_root));
    println!("state root (both)= {}", hex(&w48(&st.root())));
    println!("b2 id            = {}  nonce {nonce2}", hex(&b2.id()));
    println!("b2 base fee      = {b2_base_fee}   b2 body len = {}", b2_body.len());
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
