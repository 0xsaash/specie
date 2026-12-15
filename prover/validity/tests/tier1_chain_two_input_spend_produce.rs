//! **two-input-spend variant: the 131-block chain EXTENDED to height 261, whose last block is a 2-INPUT spend.**
//!
//! GENERATED from `tier1_chain_produce.rs` by `ci/gen_chain_variant_f7.py`; the baseline producer is untouched and this file writes to
//! its OWN output (`formal/kat/chain261_two_input_spend_vectors.json`). Heights 0 to 130 are REPRODUCED from the baseline (every nonce reused and
//! its header id re-checked against the baseline's recorded one), so the first 131 blocks are byte-identical:
//! `ci/check_chain_fixture_prefix.py --diverges-at 131` (the baseline length: a pure EXTENSION) is the mechanical proof.
//! Heights 131 to 261 are new, really mined. The coinbases of 131 and 132 are paid to two NEW signing identities (the baseline's other
//! coinbases belong to `owner_at(h)`, whose secret nobody holds), and block 261 = 132 + 129 is the first that can spend both: a v1
//! transaction with TWO inputs (each signed by its own owner over the one digest) and two outputs.
//!
//! BASELINE DOC FOLLOWS.
//!
//! **THE MATURITY-PLUS-TWO CHAIN — heights 0 to `1<<depth + 1`, so a TRANSACTION can be inside a
//! `ValidBlock`.** Default mainnet: depth 7, 131 blocks, tip at 130. `SPECIE_RING_DEPTH=3` produces
//! the regtest fixture: depth 3, 11 blocks, tip at 10 (`SPECIE_CHAIN_VECTORS_OUT` names its output).
//!
//! `joint_fixture_produce.rs` builds genesis and two blocks. That chain cannot carry a transaction, and
//! the reason is arithmetic rather than incidental: `RingModel.slotOf d ht = ht % (1 << d)` with
//! `ringStepM` overwriting the slot it popped, so a coinbase deposited at height `h` is popped at
//! `h + (1 << d)`. A popped coin is INSERTED by the block that pops it, while `ValidTx.inputs_exist`
//! reads the state ENTERING the block — so the earliest height that can SPEND the genesis-era coinbase
//! is `h + (1 << d) + 1`.
//!
//! With block 1's coinbase in slot 1, that is height `(1 << d) + 2` — 130 at mainnet, 10 at regtest.
//! This file builds every block from 0 to the tip, at whichever depth the environment selects.
//!
//! **WHAT IS CHEAP HERE AND EXPENSIVE IN LEAN.** Mining is ~2^24 hashes per block at the anchor's
//! `MAX_TARGET`, so a mainnet produce is ~2^31 hashes — a minute on a many-core host, and the regtest
//! produce (11 blocks) is proportionally trivial; neither is a reason to fake any header. Every block is
//! therefore REALLY MINED and its transition REALLY EXECUTED. The expensive side is Lean, and what it
//! needs decides what this exports: `ValidBlock` reads an ancestor only through
//! `Linked` (`child.prevId = headerId par ∧ child.height = par.height + 1`), the height-1 ancestor's
//! timestamp for ASERT, and the top eleven timestamps for the median. `pow` is the block's OWN. Nothing
//! reads an intermediate ancestor's state, ring or payload root — so the headers go out whole and only
//! the parent's and the block's bodies and roots are needed besides.
//!
//! **THE INPUT COIN IS NOT CHOSEN, IT IS MINED.** The transaction at the tip spends the coinbase paid
//! at height 1, so that coinbase's owner must be an XMSS root this file can sign under — the one-time WOTS
//! leaf is fixed before the coin exists, which is what makes this orderable at all.

use p3_field::{AbstractField, PrimeField32};
use specie_prover::air::block_wots24::xmss_root_from_leaf;
use specie_prover::hash::{bridge_root_12, coinbase_salt_12, commitment_of_12};
use specie_prover::header::{self, meets_target, target_from_nbits, Header, RULES_VERSION, ROOT_LEN};
use specie_prover::indexed_tree_w24::{apply_block, ckey, Block, State, Tx as StTx};
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, F};
use specie_prover::registry_w24::Registry;
use specie_prover::ring_w24::CoinbaseRing;
use specie_prover::state_machine::{base_fee_next, block_load, emission, payload_vbytes, realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, FLOOR};
use specie_prover::tx_wire::{self, coinbase_leaf, serialize_producer_body_v2, word_to_bytes_12};
use specie_prover::digest_w24;
use specie_prover::exec_root::exec_root_w24::exec_digest_12_txbound;
use specie_prover::exec_root::{OP_COINBASE_INSERT, OP_INPUT_DELETE, OP_OUTPUT_INSERT};
use specie_prover::wots_w24::{self, CHAINS};
use specie_prover::xmss_w24::{self, H as XMSS_H};
use specie_prover::xmss_sig;

#[path = "common/fixture_fee.rs"]
mod fixture_fee;

/// the ASERT anchor's compact target, PARSED from the conformance KAT rather than transcribed — the same
/// source `joint_fixture_produce.rs` reads, for the same reason: no spec value is typed in a fixture.
const DIFF_KATS: &str = include_str!("../../../conformance/difficulty_kats.json");

fn anchor_nbits() -> u32 {
    let v: serde_json::Value = serde_json::from_str(DIFF_KATS).expect("difficulty_kats.json parses");
    let n = v["anchor"]["target_nbits"]
        .as_u64()
        .or_else(|| {
            v["anchor"]["target_nbits"]
                .as_str()
                .and_then(|s| u32::from_str_radix(s.trim_start_matches("0x"), 16).ok().map(|x| x as u64))
        })
        .expect("the anchor carries target_nbits");
    n as u32
}

const T_GENESIS: u32 = 1_700_000_000;
const INTERVAL: u32 = 600;
/// the tx-bearing block: `tip = maturity + 2` because block 1's coinbase occupies ring slot 1 and
/// matures at `1 + maturity` — mainnet 130 (depth 7), regtest 10 (depth 3).
/// the leaf the one-time signature is produced at — fixed before the coin it will spend exists
const SPEND_LEAF: u32 = 4_242;
/// the tip of the chain this variant is built on. The baseline derives its tip from the ring depth
/// (`let tip = maturity + 2`) and no longer makes it a constant; every variant pins its own, as all
/// six F-numbered producers do.
const TIP: u64 = 130;
/// the last block, the 2-input spend; its inputs are the coinbases of F7_A and F7_B, spendable from F7_A + 129 and F7_B + 129
const END: u64 = 261;
const F7_A: u64 = 131;
const F7_B: u64 = 132;
const F7_LEAF_A: u32 = 4_243;
const F7_LEAF_B: u32 = 4_244;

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

/// a deterministic stream, so the whole fixture is reproducible from one seed
struct Sm(u64);
impl Sm {
    fn u32(&mut self) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 32) as u32
    }
    fn word(&mut self) -> Word12 {
        core::array::from_fn(|_| F::from_canonical_u32(self.u32() % 2_130_706_433))
    }
}

/// the WOTS leaf and the XMSS root it sits under, at a FABRICATED authentication path. The leaf is
/// message-independent — `wots_sk(sk_seed, leaf_index)` does not read the message — which is exactly why
/// the owner can be fixed at height 1 for a transaction built at height 130.
fn root_of(
    c: &Consts24,
    sk_seed: &Word12,
    kp: &xmss_w24::KpSeed,
    leaf: u32,
    auth: &[Word12],
) -> (Word12, Word12) {
    let wkp = xmss_w24::wots_kp_for_leaf(c, kp, leaf);
    let sk = xmss_w24::wots_sk(c, sk_seed, leaf);
    let ends: [Word12; CHAINS] =
        core::array::from_fn(|i| wots_w24::chain(c, &sk[i], &wkp, i as u32, 0, wots_w24::L as u32));
    let leaf_hash = wots_w24::compress_pk(c, &ends, &wkp);
    (leaf_hash, xmss_root_from_leaf(c, &leaf_hash, leaf, kp, auth))
}

/// **THE NONCE SEARCH, PARALLEL AND DETERMINISTIC** — the same construction `joint_fixture_produce.rs`
/// uses, for the same reason. Each thread strides the nonce space and records hits into a shared minimum,
/// breaking once its own counter passes that minimum; because every thread scans upward, the value left in
/// `best` is the LOWEST winning nonce, so the fixture does not depend on thread count or scheduling.
///
/// It mines on `pow_hash`, the Poseidon2 precommit fold followed by Blake3 — NOT on `id()`. That the two
/// coincide is asserted per block rather than assumed here.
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

/// polite on a host carrying two live chains: a fraction of the cores, never all of them
fn mine_threads() -> u32 {
    std::env::var("SPECIE_FIXTURE_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(16)
}

/// **REUSING WORK THAT IS STILL VALID.** The `executionRoot` fix changes exactly those headers whose op
/// table is NON-empty — heights 129 and 130. Every height below that is byte-for-byte the chain already
/// mined, so its nonce still meets the target and re-mining it would buy nothing for an hour of work.
///
/// NOTHING IS TAKEN ON TRUST. A reused nonce is used only where the op table is empty, the completed header
/// is re-hashed and re-checked against the target, and its identifier is checked to reproduce the one the
/// old fixture recorded — so a drift in ANY other header field surfaces as a failure here rather than as a
/// Lean theorem about a block that was never mined.
fn reused_headers() -> Option<Vec<(u32, String)>> {
    let p = std::env::var("SPECIE_REUSE_NONCES").ok()?;
    let txt = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("cannot read {p}: {e}"));
    let v: serde_json::Value = serde_json::from_str(&txt).expect("the chain fixture parses");
    assert_eq!(v["smoke"], serde_json::Value::Bool(false),
               "refusing to reuse nonces from a SMOKE fixture: that work is FAKE");
    Some(
        v["headers"].as_array().expect("headers is an array").iter()
            .map(|h| {
                (h["n_nonce"].as_u64().expect("n_nonce") as u32,
                 h["id"].as_str().expect("id").to_string())
            })
            .collect(),
    )
}

/// **SMOKE MODE, and why it exists.** A real run is ~37 s per block measured — 80 minutes for the chain —
/// and the first one died on the last block on a wrong assertion about body lengths. Eighty minutes is not
/// an iteration step, so `SPECIE_FIXTURE_SMOKE=1` mines against a TRIVIAL target instead of the anchor's.
///
/// Everything else is identical: the same `nBits` goes in the header, so the fee rule, the difficulty
/// obligation, the ring, the state, the bodies, the transaction and the signature all execute exactly as
/// in a real run, and every assertion is exercised. Only the work is fake — which is why a smoke run
/// writes to its OWN path and says so loudly. A smoke fixture is NOT a valid chain and Lean must never
/// see one.
fn smoke() -> bool {
    std::env::var("SPECIE_FIXTURE_SMOKE").is_ok_and(|v| v == "1")
}

/// the slot a live commitment occupies: the SMALLEST-index coin of that value, which is the state
/// machine own deterministic tie-break (#9, matching State::spend). BlockStateTree::index_of says the
/// same thing one layer down; State exposes the multimap directly and this reads it, so the slot written
/// into the exported body is the ALLOCATOR choice and never a guess.
fn slot_of(st: &State, commitment: &Word12) -> u64 {
    *st.map
        .get(&ckey(commitment))
        .and_then(|s| s.iter().next())
        .expect("slot_of: commitment not live in the state")
}

/// the child's base fee from the parent's fee, its coinbase-output count and its transactions' shapes (version, inputs, outputs). For
/// a coinbase-only parent this is `fixture_fee::base_fee_for_child` (asserted at every such height); the baseline helper cannot take a
/// parent that carries a transaction, which block 131 (parent 130) and block 262 would need.
fn child_base_fee(parent_base_fee: u64, n_cb: u64, txs: &[(u8, usize, usize)]) -> u64 {
    let occ = payload_vbytes(n_cb, txs.iter().copied(), 0);
    let ti: u64 = txs.iter().map(|t| t.1 as u64).sum();
    let to: u64 = txs.iter().map(|t| t.2 as u64).sum();
    base_fee_next(parent_base_fee, occ, block_load(n_cb, ti, to, 0, 0, 0))
}

/// the witness in the shape `gen_txsigkat.py` reads, for ONE input's signature over `dig`
fn witness_js(c: &Consts24, owner: &Word12, dig: &Word12, leaf_hash: &Word12, leaf: u32, sig: &xmss_sig::XmssSignature) -> String {
    let digits = digest_w24::message_digits(c, dig);
    let words = digest_w24::expand_seed_to_message(c, dig);
    format!(
        "{{\n    \"owner_root\": {},\n    \"seed\": {},\n    \"leaf\": {},\n    \
         \"leaf_index\": {},\n    \"kp\": {},\n    \"kp_tree\": {},\n    \
         \"digits\": {},\n    \"expansion_words\": {},\n    \
         \"sigma\": [\n      {}\n    ],\n    \"auth\": [\n      {}\n    ]\n  }}",
        js_u64(&limbs(owner)),
        js_u64(&limbs(dig)),
        js_u64(&limbs(leaf_hash)),
        leaf,
        js32(&sig.wots.kp.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        js32(&sig.kp_tree.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        js32(&digits),
        js32(&words.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        jwords(&sig.wots.sigma),
        jwords(&sig.auth),
    )
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{:02x}", x)).collect()
}

fn limbs(w: &Word12) -> Vec<u64> {
    w.iter().map(|f| f.as_canonical_u32() as u64).collect()
}

fn js32(v: &[u32]) -> String {
    format!("[{}]", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
}

fn jwords(xs: &[Word12]) -> String {
    xs.iter().map(|w| js_u64(&limbs(w))).collect::<Vec<_>>().join(",\n      ")
}

fn js_u64(v: &[u64]) -> String {
    format!("[{}]", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
}

/// one header as the Lean generator consumes it — every field, nothing derived on the Lean side
fn js_header(h: &Header, height: u64, id: &[u8; 32]) -> String {
    format!(
        "{{\"height\":{},\"id\":\"{}\",\"n_version\":{},\"hash_prev\":\"{}\",\"payload_root\":\"{}\",\
         \"n_time\":{},\"n_bits\":{},\"n_nonce\":{},\"state_root\":\"{}\",\"rules_version\":{},\
         \"extra_nonce\":{},\"ring_root\":\"{}\",\"execution_root\":\"{}\",\"bridge_root\":\"{}\",\
         \"base_fee\":{}}}",
        height,
        hex(id),
        h.n_version,
        hex(&h.hash_prev),
        hex(&h.payload_root),
        h.n_time,
        h.n_bits,
        h.n_nonce,
        hex(&h.state_root),
        h.rules_version,
        h.extra_nonce,
        hex(&h.ring_root),
        hex(&h.execution_root),
        hex(&h.bridge_root),
        h.base_fee,
    )
}

#[test]
#[ignore = "mines 131 blocks at the anchor difficulty; run explicitly to regenerate the chain fixture"]
fn chain_to_tip_is_built_and_checked_by_one_run() {
    let nbits = anchor_nbits();
    let c = Consts24::frozen();
    let real_target = target_from_nbits(nbits).expect("the anchor's compact target must decode");
    // in smoke mode the WORK is fake and nothing else is; `nbits` still goes into every header
    let target: [u8; 32] = if smoke() { [0xFF; 32] } else { real_target };
    if smoke() {
        eprintln!("*** SMOKE MODE: the work is FAKE. This fixture is NOT a valid chain. ***");
    }
    assert!(smoke() || target == real_target, "a non-smoke run must mine the prescribed target");
    let reuse = reused_headers();
    if let Some(r) = reuse.as_ref() {
        eprintln!("reusing {} verified nonces for the heights whose op table is empty", r.len());
    }
    let exec_empty: Word12 = core::array::from_fn(|_| F::zero());
    let bridge_empty = empty_bridge_root(&c);

    // ---- the signing identity, fixed BEFORE the coin exists ----------------------------------------
    let mut r = Sm(0x5EED_1234_ABCD_0001);
    let sk_seed: Word12 = r.word();
    let kp_tree: xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32() % 2_130_706_433));
    let auth: Vec<Word12> = (0..XMSS_H).map(|_| r.word()).collect();
    let (spend_leaf_hash, spend_owner) = root_of(&c, &sk_seed, &kp_tree, SPEND_LEAF, &auth);
    assert_ne!(spend_leaf_hash, spend_owner, "the tree layer must do work");
    // two further identities, drawn after the baseline's own three draws, so spend_owner is unchanged
    let f7_ids: Vec<(Word12, xmss_w24::KpSeed, u32, Vec<Word12>, Word12, Word12)> = [F7_LEAF_A, F7_LEAF_B]
        .iter()
        .map(|&leaf| {
            let sk: Word12 = r.word();
            let kp: xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32() % 2_130_706_433));
            let au: Vec<Word12> = (0..XMSS_H).map(|_| r.word()).collect();
            let (lh, ow) = root_of(&c, &sk, &kp, leaf, &au);
            assert_ne!(lh, ow, "the tree layer must do work");
            (sk, kp, leaf, au, lh, ow)
        })
        .collect();
    assert_ne!(f7_ids[0].5, f7_ids[1].5, "the two inputs have different owners");
    assert!(f7_ids[0].5 != spend_owner && f7_ids[1].5 != spend_owner);

    let started = std::time::Instant::now();
    // PER-NETWORK DEPTH. Default mainnet 7 (⇒ 128 slots, maturity 128, tip at 130); the regtest
    // fixture runs depth 3 (⇒ 8 slots, maturity 8, tip at 10) via SPECIE_RING_DEPTH. The formal
    // RingModel takes the depth as an argument (`Specie.RingModel.slotOf d` etc.), so one producer
    // serves both — the maturity lag IS `1 << depth`, the spend lands at `maturity + 2` exactly as
    // at mainnet (`1 + maturity` for the pop, `+2` for the spend block).
    let depth: usize = std::env::var("SPECIE_RING_DEPTH").ok()
        .and_then(|v| v.parse().ok()).unwrap_or(7);
    let maturity: u64 = 1 << depth;
    let tip: u64 = maturity + 2;
    let mut st = State::new(Consts24::frozen());
    let mut ring = CoinbaseRing::new_with_depth(Consts24::frozen(), depth);
    assert_eq!(ring.depth(), depth, "the ring is built at the requested depth");
    assert_eq!(ring.slots() as u64, maturity, "…and 1<<depth slots = the maturity lag");

    // ---- GENESIS. Empty body; not validated by `ValidBlock`, reached through the `parent_*` fields.
    let gen_body = serialize_producer_body_v2(&[], &[], &[]);
    let genesis = Header {
        n_version: 1,
        hash_prev: [0u8; 32],
        payload_root: header::payload_root(&[tx_wire::matured_leaf(&[])]),  // genesis has an empty body: only the always-present matured leaf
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

    let mut hdrs: Vec<(u64, Header, [u8; 32])> = vec![(0, genesis.clone(), genesis.id())];
    let mut bodies: Vec<(u64, Vec<u8>)> = vec![(0, gen_body.clone())];
    // the coinbase preimage per height, so a maturing coin can be named later
    let mut cb_coin: Vec<(u64, Word12, Word12)> = Vec::new(); // (amount, owner, salt) by height index

    // ---- heights 1 .. tip --------------------------------------------------------------------------
    // `tx_in_slot` is the slot the ALLOCATOR gives block 1's maturing coinbase at height 129. It is read
    // from the journal, never assumed: smallest-free-slot allocation is the state machine's choice.
    let mut tx_in_slot: Option<u64> = None;
    let mut st_after_pop: Option<State> = None;
    // matured slots per height, indexed by height; genesis has none
    let mut matured_counts: Vec<u64> = vec![0];
    let mut spend_fee: u64 = 0;
    let mut spend_sec_fee: u64 = 0;
    let mut spend_outs: Vec<(u64, Word12, Word12)> = Vec::new();
    let mut st_entering_tip: Vec<(u64, Word12)> = Vec::new();
    let mut ring_entering_tip: Vec<Vec<Word12>> = Vec::new();
    let mut tip_tx: Option<tx_wire::WireTx> = None;
    let mut tip_sig: Option<xmss_sig::XmssSignature> = None;
    // the digest BEFORE the output slots are patched in, so the placement claim can be checked
    let mut tip_dig_preplacement: Option<Word12> = None;
    // state: per-height tx shapes (the fee rule reads the parent's), and the 2-input block's data
    let mut txs_by_height: Vec<Vec<(u8, usize, usize)>> = vec![vec![]];
    let mut f7_ring_entering: Vec<Vec<Word12>> = Vec::new();
    let mut f7_state_entering: Vec<(u64, Word12)> = Vec::new();
    let mut f7_in: Vec<(u64, u64, Word12, Word12, u32)> = Vec::new(); // (coin height, amount, owner, salt, slot)
    let mut f7_outs: Vec<(u64, Word12, Word12, u32)> = Vec::new(); // (amount, owner, salt, slot)
    let mut f7_tx: Option<tx_wire::WireTx> = None;
    let mut f7_sigs: Vec<xmss_sig::XmssSignature> = Vec::new();
    let mut f7_fee: u64 = 0;
    let mut f7_sec_fee: u64 = 0;

    for h in 1..=END {
        let parent = &hdrs[hdrs.len() - 1];
        let (parent_height, parent_hdr, parent_id) = (parent.0, parent.1.clone(), parent.2);
        assert_eq!(parent_height, h - 1, "the loop must extend the chain by exactly one height");
        let parent_body = bodies[bodies.len() - 1].1.clone();
        // the fee rule reads the parent body's COINBASE-OUTPUT COUNT, not its byte length: genesis has
        // none, every mined block here has exactly one. The occupancy metric excludes the matured-slot
        // placement overhead, so height 130's parent needs no adjustment for its matured section.
        let parent_cb_outs: u64 = if parent_height == 0 { 0 } else { 1 };
        // the parent body is the occupancy metric, plus the 4-byte matured-COUNT field, plus four bytes
        // per matured SLOT. `fixture_fee::body_len` covers the first two; the third is this fixture's own
        // novelty, since no body in the two-block fixture ever matured anything. The fee reads only
        // `occupancy`, which excludes all of it by design, so a matured section moves the body
        // length without moving the fee — and asserting the two together is what pins that.
        let parent_matured: u64 = matured_counts[parent_height as usize];
        let parent_txs: Vec<(u8, usize, usize)> = txs_by_height[parent_height as usize].clone();
        assert_eq!(parent_body.len() as u64,
                   payload_vbytes(parent_cb_outs, parent_txs.iter().copied(), 0) + 4 + 4 * parent_matured
                       + 4 * parent_txs.iter().map(|t| (t.1 + t.2) as u64).sum::<u64>(),
                   "the parent body IS the occupancy metric plus the placement overhead the metric excludes (matured count + slots, and one slot per tx input and output)");
        if parent_txs.is_empty() {
            assert_eq!(child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs),
                       fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs),
                       "for a coinbase-only parent the generalised fee helper IS the baseline's");
        }

        // **THE tip'S SPEND FEES, both halves, computed before the coinbase one of them pays.** The
        // congestion fee is BURNED; the security fee `sec_fee(height, Sigma-in)` is PAID TO THE COINBASE, so
        // `Sigma-cb = emission(h) + Sigma sec_fee` and the coinbase cannot be built until the fee this
        // block's spend will owe is known. Both halves are decided before the transaction is assembled:
        // its input is block 1's coinbase, already mined, and its 1-in/2-out shape fixes vsize at
        // VSIZE_REF. Every height below the tip carries no transaction, hence no security fee.
        let (tip_realized_fee, tip_sec_fee) = if h == tip {
            let sum_in = cb_coin[0].0;
            (
                child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs),
                sec_fee(h, sum_in),
            )
        } else if h == END {
            let sum_in = cb_coin[(F7_A - 1) as usize].0 + cb_coin[(F7_B - 1) as usize].0;
            (
                realized_fee(child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs), vsize(1, 2, 2)),
                sec_fee(h, sum_in),
            )
        } else {
            (0, 0)
        };

        // the coinbase: height 1's is paid to the SIGNING identity, every other to the derived owner
        let amount = emission(h) + tip_sec_fee;
        let owner = if h == 1 { spend_owner }
                    else if h == F7_A { f7_ids[0].5 }
                    else if h == F7_B { f7_ids[1].5 }
                    else { owner_at(h) };
        let salt = coinbase_salt_12(&c, h, 0);
        cb_coin.push((amount, owner, salt));

        // ---- what this block MATURES: the ring's own slot, popped before this block's push ----------
        let slot = ring.slot_of(h);
        let popped: Vec<Word12> = ring.slot(slot).to_vec();
        if h < maturity + 1 {
            assert!(popped.is_empty(), "the first ring cycle is {maturity} blocks long: height {h} pops nothing");
        }
        if h == maturity + 1 {
            assert_eq!(popped.len(), 1, "height {} pops exactly block 1's coinbase", maturity + 1);
            assert_eq!(
                popped[0],
                commitment_of_12(&c, cb_coin[0].0, &cb_coin[0].1, &cb_coin[0].2),
                "the popped commitment IS block 1's coinbase commitment"
            );
        }

        // ---- the state and the ring ENTERING this block, captured for the tip ------------------------
        if h == tip {
            for (k, _) in (0..ring.slots()).map(|k| (k, ())) {
                ring_entering_tip.push(ring.slot(k).to_vec());
            }
            let sl = tx_in_slot.expect("the maturing coin's slot must be known before the tip");
            st_entering_tip.push((sl, commitment_of_12(&c, cb_coin[0].0, &cb_coin[0].1, &cb_coin[0].2)));
        }

        // ---- the TRANSACTION, at the tip only --------------------------------------------------------
        let mut wire_txs: Vec<tx_wire::WireTx> = Vec::new();
        let mut state_txs: Vec<StTx> = Vec::new();
        if h == tip {
            let in_slot = tx_in_slot.expect("the maturing coin's slot");
            let (in_amount, in_owner, in_salt) = cb_coin[0];
            assert_eq!(in_owner, spend_owner, "the input coin is the one this file can sign for");

            // the congestion fee is the header's OWN base fee: a 1-in/2-out spend has vsize = VSIZE_REF,
            // so `realizedFee b v = b*v/VSIZE_REF` collapses to exactly `b`. The security fee is
            // proportional to the GROSS input, so at a 50-coin coinbase input it is four orders of
            // magnitude LARGER than the congestion half: a spend that pays only the congestion fee
            // violates conservation by the whole security fee, not by a rounding step.
            spend_fee = tip_realized_fee;
            spend_sec_fee = tip_sec_fee;
            assert_eq!(spend_sec_fee, sec_fee(h, in_amount),
                       "the security fee this block's coinbase was paid is the one this spend owes");
            assert!(in_amount > spend_fee + spend_sec_fee + 2 * FLOOR,
                    "the coinbase must cover both fees and two floors");
            let out0 = FLOOR;
            let out1 = in_amount - spend_fee - spend_sec_fee - out0;
            assert!(out1 >= FLOOR, "both outputs must clear the floor: the rule binds at two outputs");
            // EXACT conservation, the rule `ValidTx.conservation` states: the surplus IS the burned
            // congestion fee plus the security fee, with nothing left over and nothing missing.
            assert_eq!(in_amount - (out0 + out1), spend_fee + spend_sec_fee,
                       "Sigma-in minus Sigma-out must be exactly the congestion fee plus the security fee");
            // the coinbase-emission identity, asserted where both sides exist: this height's coinbase was
            // paid `emission(h) + Sigma sec_fee`, and this is the only transaction in the block.
            assert_eq!(cb_coin[cb_coin.len() - 1].0, emission(h) + spend_sec_fee,
                       "Sigma-cb must be emission(height) + Sigma sec_fee");

            let o0_owner = owner_at(1_000 + h);
            let o1_owner = owner_at(2_000 + h);
            let o0_salt = coinbase_salt_12(&c, 1_000 + h, 0);
            let o1_salt = coinbase_salt_12(&c, 2_000 + h, 1);
            spend_outs = vec![(out0, o0_owner, o0_salt), (out1, o1_owner, o1_salt)];

            // the state-machine view: one input commitment deleted, two output commitments created
            state_txs.push(StTx {
                inputs: vec![commitment_of_12(&c, in_amount, &in_owner, &in_salt)],
                outputs: vec![
                    commitment_of_12(&c, out0, &o0_owner, &o0_salt),
                    commitment_of_12(&c, out1, &o1_owner, &o1_salt),
                ],
            });

            // the WIRE view, which is what the digest and the signature are over
            let mut wtx = tx_wire::WireTx {
                version: 1,
                // the signed ceiling covers BOTH halves: production rejects a tx whose
                // `realized_fee + sec_fee` exceeds it (`FeeCeilingExceeded`), checked before
                // conservation, and `ValidTx.fee_ceiling` states the same sum.
                fee_max: spend_fee + spend_sec_fee,
                expiry_height: tip + 10,
                inputs: vec![tx_wire::WireInput {
                    amount: in_amount,
                    owner: in_owner,
                    salt: in_salt,
                    idx: in_slot as u32,
                    sig: Vec::new(),
                }],
                outputs: vec![
                    tx_wire::WireOutput { amount: out0, owner: o0_owner, salt: o0_salt, idx: 0 },
                    tx_wire::WireOutput { amount: out1, owner: o1_owner, salt: o1_salt, idx: 0 },
                ],
                lock: None,
                reg_params: None,
            };
            let dig = tx_wire::dig(&c, &wtx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the tip's digest must compute");
            tip_dig_preplacement = Some(dig);
            let sig = xmss_sig::sign(&c, &sk_seed, &kp_tree, SPEND_LEAF, &dig, &auth);
            // the one-time leaf is MESSAGE-INDEPENDENT, which is what let the owner be fixed at height 1
            assert_eq!(xmss_sig::leaf_of(&c, &dig, &sig), spend_leaf_hash,
                       "the leaf recovered from the finished signature is not the leaf fixed at height 1");
            assert!(xmss_sig::verify(&c, &spend_owner, &dig, &sig),
                    "production's own verifier must accept the signature over the digest");
            wtx.inputs[0].sig = xmss_sig::serialize(&sig);
            tip_sig = Some(sig);
            tip_tx = Some(wtx.clone());
            wire_txs.push(wtx);
        }

        // ---- the TWO-INPUT spend at END ------------------------------------------------------------
        if h == END {
            for k in 0..ring.slots() {
                f7_ring_entering.push(ring.slot(k).to_vec());
            }
            let mut ins: Vec<tx_wire::WireInput> = Vec::new();
            let mut sum_in: u64 = 0;
            for (j, ch) in [F7_A, F7_B].iter().enumerate() {
                let (amt, own, slt) = cb_coin[(*ch - 1) as usize];
                assert_eq!(own, f7_ids[j].5, "input {j} is the coin its own identity can sign for");
                let cm = commitment_of_12(&c, amt, &own, &slt);
                // the coin must be LIVE in the state ENTERING this block: popped at ch + 128, spendable from ch + 129
                assert!(h >= *ch + 129, "the coinbase of {ch} is not spendable before {}", *ch + 129);
                let sl = slot_of(&st, &cm);
                f7_state_entering.push((sl, cm));
                f7_in.push((*ch, amt, own, slt, sl as u32));
                ins.push(tx_wire::WireInput { amount: amt, owner: own, salt: slt, idx: sl as u32, sig: Vec::new() });
                sum_in += amt;
            }
            assert_ne!(f7_in[0].4, f7_in[1].4, "the two inputs are DISTINCT live coins in distinct slots");
            assert_ne!(f7_state_entering[0].1, f7_state_entering[1].1, "two distinct commitments");
            f7_fee = tip_realized_fee;
            f7_sec_fee = tip_sec_fee;
            assert_eq!(f7_sec_fee, sec_fee(h, sum_in), "the security fee the coinbase was paid is the one this spend owes");
            assert_eq!(f7_fee, realized_fee(child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs), vsize(1, 2, 2)),
                       "the congestion fee is production's realized_fee at the 2-in/2-out vsize");
            assert!(vsize(1, 2, 2) > specie_prover::state_machine::VSIZE_REF, "a 2-input tx is larger than the reference tx");
            assert!(sum_in > f7_fee + f7_sec_fee + 2 * FLOOR, "the inputs must cover both fees and two floors");
            let out0 = FLOOR;
            let out1 = sum_in - f7_fee - f7_sec_fee - out0;
            assert!(out1 >= FLOOR, "both outputs must clear the floor");
            assert_eq!(sum_in - (out0 + out1), f7_fee + f7_sec_fee,
                       "Sigma-in minus Sigma-out must be exactly the congestion fee plus the security fee");
            assert_eq!(cb_coin[cb_coin.len() - 1].0, emission(h) + f7_sec_fee, "Sigma-cb must be emission(height) + Sigma sec_fee");
            let o0_owner = owner_at(1_000 + h);
            let o1_owner = owner_at(2_000 + h);
            let o0_salt = coinbase_salt_12(&c, 1_000 + h, 0);
            let o1_salt = coinbase_salt_12(&c, 2_000 + h, 1);
            f7_outs = vec![(out0, o0_owner, o0_salt, 0), (out1, o1_owner, o1_salt, 0)];
            state_txs.push(StTx {
                inputs: f7_state_entering.iter().map(|(_, cm)| *cm).collect(),
                outputs: vec![
                    commitment_of_12(&c, out0, &o0_owner, &o0_salt),
                    commitment_of_12(&c, out1, &o1_owner, &o1_salt),
                ],
            });
            let mut wtx = tx_wire::WireTx {
                version: 1,
                fee_max: f7_fee + f7_sec_fee,
                expiry_height: END + 10,
                inputs: ins,
                outputs: vec![
                    tx_wire::WireOutput { amount: out0, owner: o0_owner, salt: o0_salt, idx: 0 },
                    tx_wire::WireOutput { amount: out1, owner: o1_owner, salt: o1_salt, idx: 0 },
                ],
                lock: None,
                reg_params: None,
            };
            let dig = tx_wire::dig(&c, &wtx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the digest computes");
            for (j, id) in f7_ids.iter().enumerate() {
                let sig = xmss_sig::sign(&c, &id.0, &id.1, id.2, &dig, &id.3);
                assert_eq!(xmss_sig::leaf_of(&c, &dig, &sig), id.4, "input {j}: the recovered leaf is the one fixed at its coinbase");
                assert!(xmss_sig::verify(&c, &id.5, &dig, &sig), "production's verifier must accept input {j}'s signature");
                wtx.inputs[j].sig = xmss_sig::serialize(&sig);
                f7_sigs.push(sig);
            }
            // each signature is over the SAME digest and does not verify under the OTHER input's owner
            assert!(!xmss_sig::verify(&c, &f7_ids[1].5, &dig, &f7_sigs[0]), "input 0's signature must not satisfy input 1's owner");
            assert!(!xmss_sig::verify(&c, &f7_ids[0].5, &dig, &f7_sigs[1]), "input 1's signature must not satisfy input 0's owner");
            f7_tx = Some(wtx.clone());
            wire_txs.push(wtx);
        }

        // ---- EXECUTE: deletes first, then matured inserts, then tx outputs -------------------------
        let journal = apply_block(
            &mut st,
            &Block { coinbase_matured: popped.clone(), txs: state_txs.clone() },
        )
        .expect("the block must apply");
        st.commit();

        // **THE TRANSACTION'S OUTPUT SLOTS, READ FROM THE ALLOCATOR.** Only known after the block
        // applies, and the body must carry them or `writtenSlots` repeats `0` and the recorded transition
        // is not the one performed.
        if h == tip {
            for (j, (amt, own, slt)) in spend_outs.iter().enumerate() {
                let cm = commitment_of_12(&c, *amt, own, slt);
                wire_txs[0].outputs[j].idx = slot_of(&st, &cm) as u32;
            }
            let a = wire_txs[0].outputs[0].idx;
            let b = wire_txs[0].outputs[1].idx;
            assert_ne!(a, b, "the allocator must give the two outputs DISTINCT slots");
            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert!(a != matured_slot && b != matured_slot,
                    "an output slot collides with the matured insert's: writtenSlots would repeat");
            // **PLACEMENT IS OUTSIDE THE DIGEST — CHECKED, NOT ASSUMED.** If `dig` read the slot, the
            // signature produced before the patch would no longer verify, and the fixture would be
            // silently unauthorized.
            let d2 = tx_wire::dig(&c, &wire_txs[0], specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the digest must still compute");
            assert_eq!(d2, tip_dig_preplacement.expect("the pre-placement digest"),
                       "patching the output slots CHANGED dig: placement is not outside the digest");
        }

        if h == END {
            let mut slots: Vec<u32> = Vec::new();
            for (j, (amt, own, slt, _)) in f7_outs.clone().iter().enumerate() {
                let cm = commitment_of_12(&c, *amt, own, slt);
                let sl = slot_of(&st, &cm) as u32;
                wire_txs[0].outputs[j].idx = sl;
                f7_outs[j].3 = sl;
                slots.push(sl);
            }
            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert_ne!(slots[0], slots[1], "the allocator must give the two outputs DISTINCT slots");
            assert!(slots[0] != matured_slot && slots[1] != matured_slot,
                    "an output slot collides with the matured insert's: writtenSlots would repeat");
            let d2 = tx_wire::dig(&c, &wire_txs[0], specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the digest must still compute");
            let want = tx_wire::dig(&c, f7_tx.as_ref().unwrap(), specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap();
            assert_eq!(d2, want, "patching the output slots CHANGED dig: placement is not outside the digest");
            for (j, id) in f7_ids.iter().enumerate() {
                assert!(xmss_sig::verify(&c, &id.5, &d2, &f7_sigs[j]), "input {j}'s signature still verifies after the placement patch");
            }
            f7_tx = Some(wire_txs[0].clone());
        }

        // the maturing coin's slot, READ from the allocator rather than assumed
        if h == maturity + 1 {
            let sl = slot_of(&st, &popped[0]);
            tx_in_slot = Some(sl);
            st_after_pop = Some(st.clone());
        }

        // ---- the ring step: this block's coinbase replaces the slot it popped -----------------------
        ring.push(slot, &[commitment_of_12(&c, amount, &owner, &salt)]);

        // ---- the body, its payload root, the header ---------------------------------------------------
        let matured_slots: Vec<u32> = popped.iter().map(|m| slot_of(&st, m) as u32).collect();

        // ---- THE EXECUTED OP TABLE, AND THE `executionRoot` IT FOLDS TO ----------------------------
        // Consensus `executionRoot` is the MD fold `d := h2(d, leaf)` from ZERO over the boundary-aware op
        // leaves `h2([op, tx_index, idx_lo, idx_hi, 0^8], C)` in canonical order: the matured-coinbase
        // inserts at tx index 0, then each transaction numbered from 1 with its input-deletes ahead of its
        // output-inserts. The block's OWN coinbase is not an op. A fixed zero is correct only while that
        // table is EMPTY — true of every height below 129 and of NEITHER 129 nor 130, so a constant here
        // writes a header that contradicts its own body.
        let mut ops: Vec<(u32, u32, u32, Word12)> = Vec::new();
        for (m, sl) in popped.iter().zip(matured_slots.iter()) {
            ops.push((OP_COINBASE_INSERT, 0, *sl, *m));
        }
        for (k, t) in wire_txs.iter().enumerate() {
            for i in &t.inputs {
                ops.push((OP_INPUT_DELETE, (k + 1) as u32, i.idx,
                          commitment_of_12(&c, i.amount, &i.owner, &i.salt)));
            }
            for o in &t.outputs {
                ops.push((OP_OUTPUT_INSERT, (k + 1) as u32, o.idx,
                          commitment_of_12(&c, o.amount, &o.owner, &o.salt)));
            }
        }
        let execution_root = exec_digest_12_txbound(&c, &ops);
        // the empty table's fold is ZERO — CHECKED, so the genesis header's constant is justified
        // mechanically rather than by reading the function.
        assert_eq!(ops.is_empty(), execution_root == exec_empty,
                   "height {h}: the op table is empty iff its fold is ZERO");
        assert_eq!(ops.is_empty(), h < maturity + 1,
                   "height {h}: only {} (the matured insert) and {} (insert + spend) carry ops",
                   maturity + 1, tip);
        let body = serialize_producer_body_v2(&[(amount, owner)], &matured_slots, &wire_txs);
        let mut leaves: Vec<Vec<u8>> = vec![coinbase_leaf(&[(amount, owner)]), tx_wire::matured_leaf(&matured_slots)];  // The matured item follows the coinbase item (node/specs/BLOCK-BODY-WIRE-FORMAT.md).
        for t in &wire_txs {
            leaves.push(t.serialize());
        }
        let payload_root = header::payload_root(&leaves);
        let base_fee = child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs);

        let mut hdr = Header {
            n_version: 1,
            hash_prev: parent_id,
            payload_root,
            n_time: T_GENESIS + (h as u32) * INTERVAL,
            n_bits: nbits,
            n_nonce: 0,
            state_root: w48(&st.root()),
            rules_version: RULES_VERSION,
            extra_nonce: 0,
            ring_root: w48(&ring.root()),
            execution_root: w48(&execution_root),
            bridge_root: w48(&bridge_empty),
            base_fee,
        };
        let (nonce, pow) = match reuse.as_ref().filter(|_| h <= TIP).and_then(|v| v.get(h as usize)) {
            Some((n, want_id)) => {
                hdr.n_nonce = *n;
                let d = hdr.pow_hash(&c).expect("the reused header must hash");
                assert!(meets_target(&d, &target),
                        "height {h}: the reused nonce {n} does NOT meet the target");
                assert_eq!(&hex(&hdr.id()), want_id,
                           "height {h}: the reused header's id differs from the recorded one — some \
                            field other than executionRoot moved, and the reuse is unsound");
                (*n, d)
            }
            None => mine(&c, &hdr, &target, mine_threads(), 1 << 29)
                .unwrap_or_else(|| panic!("no nonce met the target at height {h} in 2^29 tries")),
        };
        hdr.n_nonce = nonce;
        assert_eq!(hdr.id(), pow, "the block id IS its PoW hash");
        assert!(meets_target(&hdr.id(), &target), "height {h} must meet its own target");
        assert_eq!(hdr.hash_prev, parent_id, "height {h}'s parent link IS the parent identifier");
        let _ = journal;

        eprintln!(
            "  h={h:<4} nonce={nonce:<10} matured={} base_fee={} t={:.1}s",
            matured_slots.len(),
            base_fee,
            started.elapsed().as_secs_f64()
        );
        matured_counts.push(matured_slots.len() as u64);
        txs_by_height.push(wire_txs.iter().map(|t| (t.version, t.inputs.len(), t.outputs.len())).collect());
        hdrs.push((h, hdr.clone(), hdr.id()));
        bodies.push((h, body));
    }

    // ---- WHAT THE RUN ESTABLISHES, asserted here so the export cannot be of a broken chain ---------
    assert_eq!(hdrs.len() as u64, END + 1, "every height from 0 to {END} is present");
    for i in 1..hdrs.len() {
        assert_eq!(hdrs[i].0, hdrs[i - 1].0 + 1, "consecutive heights");
        assert_eq!(hdrs[i].1.hash_prev, hdrs[i - 1].2, "Linked: prevId IS the parent's identifier");
        assert!(hdrs[i].1.n_time > hdrs[i - 1].1.n_time, "timestamps ascend, so the median rule holds");
    }
    let st_after_pop = st_after_pop.expect("the maturity-pop height ran");
    let in_slot = tx_in_slot.expect("the maturity-pop height matured a coin into a slot");
    assert_eq!(st_entering_tip.len(), 1, "exactly one coin is spendable entering the tip");
    // the coin is named INDEPENDENTLY of how its slot was recorded: rebuilt from block 1's coinbase
    // preimage, then located through the state machine's own multimap. An earlier version compared
    // `st_entering_tip[0].0` against `in_slot`, which is where that value came from — a check of a value
    // against its own source, which cannot fail.
    let cb1 = commitment_of_12(&c, cb_coin[0].0, &cb_coin[0].1, &cb_coin[0].2);
    assert_eq!(st_entering_tip[0].1, cb1, "the spendable coin IS block 1's coinbase commitment");
    assert_eq!(st_entering_tip[0].0, slot_of(&st_after_pop, &cb1),
               "the recorded slot is the one the state machine holds that commitment at");
    assert_eq!(st_after_pop.alloc.occupied_count(), 1,
               "exactly one coin had entered the state by the maturity-pop height: nothing else matured");
    assert_eq!(ring_entering_tip.len() as u64, maturity, "the ring entering the tip has all 1<<depth slots");
    let occupied = ring_entering_tip.iter().filter(|s| !s.is_empty()).count();
    assert_eq!(occupied as u64, maturity, "after a full cycle every ring slot is occupied");

    // ---- the export ---------------------------------------------------------------------------------
    let tip_tx = tip_tx.expect("the tip carries a transaction");
    let tip_dig = tx_wire::dig(&c, &tip_tx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the tip's digest");
    let (in_amount, in_owner, in_salt) = cb_coin[0];
    let hdr_js: Vec<String> =
        hdrs.iter().map(|(ht, h, id)| js_header(h, *ht, id)).collect();
    let out_js: Vec<String> = spend_outs
        .iter()
        .map(|(a, o, s)| {
            format!("{{\"amount\":{},\"owner\":{},\"salt\":{}}}", a, js_u64(&limbs(o)), js_u64(&limbs(s)))
        })
        .collect();
    let ring_js: Vec<String> = ring_entering_tip
        .iter()
        .map(|slot| {
            format!("[{}]", slot.iter().map(|w| js_u64(&limbs(w))).collect::<Vec<_>>().join(","))
        })
        .collect();

    // the WITNESS, in the shape `gen_txsigkat.py` already reads, so `authorized` can be discharged for
    // the tip's transaction exactly as it is for the reference ones.
    let sig = tip_sig.expect("the tip's signature");
    let digits = digest_w24::message_digits(&c, &tip_dig);
    let words = digest_w24::expand_seed_to_message(&c, &tip_dig);
    let witness = format!(
        "{{\n    \"owner_root\": {},\n    \"seed\": {},\n    \"leaf\": {},\n    \
         \"leaf_index\": {},\n    \"kp\": {},\n    \"kp_tree\": {},\n    \
         \"digits\": {},\n    \"expansion_words\": {},\n    \
         \"sigma\": [\n      {}\n    ],\n    \"auth\": [\n      {}\n    ]\n  }}",
        js_u64(&limbs(&spend_owner)),
        js_u64(&limbs(&tip_dig)),
        js_u64(&limbs(&spend_leaf_hash)),
        SPEND_LEAF,
        js32(&sig.wots.kp.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        js32(&sig.kp_tree.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        js32(&digits),
        js32(&words.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        jwords(&sig.wots.sigma),
        jwords(&sig.auth),
    );

    // EVERY coinbase COMMITMENT, indexed BY HEIGHT, for Tier 3's per-height rings. `cb_coin` is pushed
    // once per height from 1, so index `h - 1` is height `h`; genesis has no coinbase at all and gets no
    // entry. Recovering this from `ring_entering_tip` on the Lean side would mean reconstructing the
    // height-to-slot map (slot 0 is height 128, slot 1 is height 129, slots 2..127 are heights 2..127),
    // which is a class of index error this export removes. The correspondence is ASSERTED here instead.
    assert_eq!(cb_coin.len(), END as usize, "expected {} coinbase coins, got {}", END, cb_coin.len());
    let cb_commits: Vec<Word12> = cb_coin.iter()
        .map(|(a, o, sl)| commitment_of_12(&c, *a, o, sl))
        .collect();
    // each height's commitment IS what the ring entering the tip holds at that height's slot, for every
    // height whose coinbase has not yet been overwritten (heights 2..=tip-1 at slot h % 128).
    for h in 2..tip {
        let slot = (h % maturity) as usize;
        assert_eq!(
            ring_entering_tip[slot].first().copied(),
            Some(cb_commits[(h - 1) as usize]),
            "height {h}'s coinbase commitment is not ring slot {slot} entering the tip"
        );
    }
    let cb_js: Vec<String> = cb_commits.iter().map(|w| js_u64(&limbs(w))).collect();
    // ---- export: the 2-input block (height END) ----
    let f7t = f7_tx.expect("block END carries the 2-input transaction");
    assert_eq!(f7t.inputs.len(), 2);
    let f7_dig = tx_wire::dig(&c, &f7t, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("f7 digest");
    let f7_in_js: Vec<String> = f7_in.iter().enumerate().map(|(j, (ch, amt, own, slt, sl))| format!(
        "{{\"coin_height\":{},\"slot\":{},\"amount\":{},\"owner\":{},\"salt\":{},\"leaf_index\":{}}}",
        ch, sl, amt, js_u64(&limbs(own)), js_u64(&limbs(slt)), f7_ids[j].2)).collect();
    let f7_out_js: Vec<String> = f7_outs.iter().map(|(a, o, sl, slot)| format!(
        "{{\"amount\":{},\"owner\":{},\"salt\":{},\"slot\":{}}}", a, js_u64(&limbs(o)), js_u64(&limbs(sl)), slot)).collect();
    let f7_ring_js: Vec<String> = f7_ring_entering.iter().map(|slot| {
        format!("[{}]", slot.iter().map(|w| js_u64(&limbs(w))).collect::<Vec<_>>().join(","))
    }).collect();
    let f7_wit_js: Vec<String> = f7_ids.iter().enumerate()
        .map(|(j, id)| witness_js(&c, &id.5, &f7_dig, &id.4, id.2, &f7_sigs[j])).collect();
    let f7_state_js: Vec<String> = f7_state_entering.iter()
        .map(|(sl, cm)| format!("[{}, {}]", sl, js_u64(&limbs(cm)))).collect();
    let f7_js = format!(
        "{{\n    \"height\": {},\n    \"inputs\": [{}],\n    \"outputs\": [{}],\n    \"fee\": {},\n    \"sec_fee\": {},\n    \
         \"fee_max\": {},\n    \"expiry\": {},\n    \"digest\": {},\n    \"state_entering\": [{}],\n    \
         \"witnesses\": [{}],\n    \"ring_entering\": [\n      {}\n    ],\n    \
         \"grandparent_body\": \"{}\",\n    \"parent_body\": \"{}\",\n    \"tip_body\": \"{}\"\n  }}",
        END, f7_in_js.join(","), f7_out_js.join(","), f7_fee, f7_sec_fee, f7_fee + f7_sec_fee, END + 10, js_u64(&limbs(&f7_dig)),
        f7_state_js.join(", "), f7_wit_js.join(","), f7_ring_js.join(",\n      "),
        hex(&bodies[(END - 2) as usize].1), hex(&bodies[(END - 1) as usize].1), hex(&bodies[END as usize].1));

    // EVERY body, for Tier 3: `Chained` wants a `ValidBlock` at every height and each one reads its own
    // body plus its parent's. The heights are ASSERTED against the index rather than assumed, so a
    // misalignment surfaces here instead of as a Lean theorem about the wrong block.
    for (i, (h, _)) in bodies.iter().enumerate() {
        assert_eq!(*h, i as u64, "bodies[{i}] carries height {h}, not {i}");
    }
    assert_eq!(bodies.len(), (END + 1) as usize, "expected {} bodies, got {}", END + 1, bodies.len());
    let all_bodies: Vec<String> = bodies.iter().map(|(_, b)| format!("\"{}\"", hex(b))).collect();

    // the three exported bodies ARE heights 128, 129 and 130 — checked, because `(TIP as usize) - 2` is an
    // index and an off-by-one here would hand Lean the wrong block's body with nothing to notice.
    assert_eq!(bodies[(TIP as usize) - 2].0, tip - 2, "the grandparent body is not height {}", tip - 2);
    assert_eq!(bodies[(TIP as usize) - 1].0, tip - 1, "the parent body is not height {}", tip - 1);
    assert_eq!(bodies[TIP as usize].0, TIP, "the tip body is not height {tip}");

    let out = format!(
        "{{\n  \"smoke\": {},\n  \"tip_height\": {},\n  \"headers\": [\n    {}\n  ],\n  \
         \"bodies\": [\n    {}\n  ],\n  \
         \"cb_commits\": [\n    {}\n  ],\n  \
         \"f7\": {},\n  \
         \"grandparent_body\": \"{}\",\n  \"parent_body\": \"{}\",\n  \"tip_body\": \"{}\",\n  \
         \"spend\": {{\n    \"in_slot\": {},\n    \"in_amount\": {},\n    \"in_owner\": {},\n    \
         \"in_salt\": {},\n    \"fee\": {},\n    \"sec_fee\": {},\n    \"fee_max\": {},\n    \
         \"expiry\": {},\n    \"outputs\": [{}],\n    \
         \"digest\": {},\n    \"leaf_index\": {}\n  }},\n  \
         \"ring_entering_tip\": [\n    {}\n  ],\n  \
         \"state_entering_tip\": [[{}, {}]],\n  \"witness\": {}\n}}\n",
        if smoke() { "true" } else { "false" },
        END,
        hdr_js.join(",\n    "),
        all_bodies.join(",\n    "),
        cb_js.join(",\n    "),
        f7_js,
        // height 128's body: `ValidBlock` at 129 reads its PARENT's body through `parent_body`,
        // `parent_parses` and `base_fee`, so the tier that makes the tip's entering state DERIVED rather
        // than asserted needs one body more than the tip alone did.
        hex(&bodies[(TIP as usize) - 2].1),
        hex(&bodies[(TIP as usize) - 1].1),
        hex(&bodies[TIP as usize].1),
        in_slot,
        in_amount,
        js_u64(&limbs(&in_owner)),
        js_u64(&limbs(&in_salt)),
        spend_fee,
        spend_sec_fee,
        spend_fee + spend_sec_fee,
        tip + 10,
        out_js.join(","),
        js_u64(&limbs(&tip_dig)),
        SPEND_LEAF,
        ring_js.join(",\n    "),
        in_slot,
        js_u64(&limbs(&commitment_of_12(&c, in_amount, &in_owner, &in_salt))),
        witness,
    );
    // The write path is env-overridable so the regtest produce (depth 3) lands in its own file
    // without touching the mainnet fixture; default = the mainnet chain130_vectors.json.
    let path: std::path::PathBuf = match std::env::var("SPECIE_CHAIN_VECTORS_OUT") {
        Ok(p) => p.into(),
        Err(_) => if smoke() {
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain261_two_input_spend_vectors.SMOKE.json").into()
        } else {
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain261_two_input_spend_vectors.json").into()
        },
    };
    std::fs::write(&path, out).expect("the chain fixture must be writable");
    eprintln!("wrote {} ({} headers, tip at height {END}, ring depth {depth})",
              path.display(), hdrs.len());
    eprintln!("  the spendable coin: slot {in_slot}, amount {in_amount}, \
               congestion fee {spend_fee}, security fee {spend_sec_fee}, ceiling {}",
              spend_fee + spend_sec_fee);
}
