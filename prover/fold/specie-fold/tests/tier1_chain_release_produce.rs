//! **release variant: block 130 = a v3 BRIDGE_REGISTER of a chain whose release VK is the REAL wrap VK, block 131 = a v2 BRIDGE_LOCK into it,
//! block 132 = a BRIDGE_RELEASE with a REAL wrapped burn proof the production accept gate returns `Foldable` for.**
//!
//! GENERATED from `tier1_chain_lock_produce.rs` by `ci/gen_chain_variant_release.py`; lives in the fold crate because only it can build the
//! release witness. Writes `formal/kat/chain132_release_vectors.json` (133 headers). Heights 0 to 129 are reproduced from the baseline.
//! Block 132 has NO ordinary transaction: coinbase (paying emission plus the release fee at height 132), the matured insert
//! (height 4's coin) and ONE op-4 release. The released coin enters the state at the allocator's slot, the registry reserve is debited by
//! the gross amount, the nullifier is consumed, the op table carries the op-4 leaf at `tx_index = txs.len() = 0`, the header's
//! `bridge_root` carries the post-release registry, nullifier root and op-4 digest, and `payloadRoot` commits `batch_release_leaf(statement,
//! witness)`. The body carries the batch witness, including the wrap proof and its verifier key.
//!
//! lock variant DOC FOLLOWS.
//!
//! **lock variant: the register chain (block 130 = a v3 BRIDGE_REGISTER) PLUS block 131 = a v2 BRIDGE_LOCK.**
//!
//! GENERATED from `tier1_chain_register_produce.rs` by `ci/gen_chain_variant_lock.py`; writes to its OWN output
//! (`formal/kat/chain131_lock_vectors.json`, 132 headers). Heights 0 to 129 are reproduced from the baseline (nonces reused, ids
//! re-checked). Block 130 is the register variant's register with ONE change: its single output is paid to a second signing identity (leaf `LOCK_LEAF`),
//! because the coin block 131 spends must be one this file can sign for (the height-2 coin matures into the state at 130 and is spendable
//! at 131, but its owner has no known key and changing it would change block 2). Block 131 locks `A_LOCK` of that output to the chain
//! block 130 registered: one input (the register's output, spendable at 131), ONE floating change output, the lock fields on the wire,
//! the reserve credited, the header's `bridge_root` carrying the post-lock registry and the op-3 digest, the op table carrying the op-3
//! leaf at the lock tx's own position, and the coinbase paying `emission + sec_fee(131, input)`. Block 131 also matures height 3's
//! coinbase.
//!
//! register variant DOC FOLLOWS.
//!
//! **REGISTER VARIANT OF THE 131-BLOCK CHAIN: the tip transaction is a v3 BRIDGE_REGISTER.**
//!
//! GENERATED from `tier1_chain_produce.rs` by `ci/gen_chain_variant_register.py`; the baseline producer is untouched and this file writes to
//! its OWN output (`formal/kat/chain130_register_vectors.json`), never to the baseline's. Heights 0 to 129 are REPRODUCED from the
//! baseline (every nonce reused and its header id re-checked against the baseline's recorded one), so the first 130 blocks are
//! byte-identical; `ci/check_chain_fixture_prefix.py --diverges-at 130` is the mechanical proof. At height 130 the 1-in/2-out v1 spend
//! becomes a 1-in/1-out v3 BRIDGE_REGISTER: five registration words (burn contract, anchor genesis, recovery rule, release vk commit,
//! config) whose `chain_id` fold is registered, the exact `REGISTRATION_FEE` burned beside the congestion and security fees, the header's
//! `bridge_root` carrying the post-registration registry, and the op table carrying the op-5 leaf. The coinbase, the ring and the
//! timestamps do not move.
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
use specie_prover::state_machine::{base_fee_next, block_load, emission, payload_vbytes, realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, F_FEE, FLOOR};
use specie_prover::air::block_tx24::{bridge_op_digest_of_slots, Op, Seg};
use specie_prover::bridge_register::{apply_registrations_12, Registration12, REGISTRATION_FEE, SUPPORTED_ENVELOPE_VERSIONS};
use specie_prover::exec_root::exec_root_w24::{exec_leaf_12_release, exec_leaf_12_txbound};
use specie_prover::tx_wire::{self, coinbase_leaf, batch_release_leaf, serialize_producer_body_batch_v2, serialize_producer_body_v2, word_to_bytes_12, WireReleaseGross, WireBatchWitness};
use specie_prover::digest_w24;
use specie_prover::exec_root::exec_root_w24::exec_digest_12_txbound;
use specie_prover::exec_root::{OP_BRIDGE_RELEASE_INSERT, OP_BRIDGE_LOCK_RESERVE, OP_BRIDGE_REGISTER_INSERT, OP_COINBASE_INSERT, OP_INPUT_DELETE, OP_OUTPUT_INSERT};
use specie_prover::wots_w24::{self, CHAINS};
use specie_prover::xmss_w24::{self, H as XMSS_H};
use specie_prover::xmss_sig;
use specie_fold::screen::{accept_batch_release_stateless, ReleaseScreenVerdict};
use specie_fold::pipeline::{canonical_batch_burn_common, make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_fold::{wrap_vk_commit_field, ReleaseWitness};
use specie_prover::bridge_release::{apply_releases_12, Release12};
use specie_prover::bridge_verify::{conformant_cfg_word, expected_nf, BatchBurnWitness, ENVELOPE_VERSION_V1};
use specie_prover::signing_domain::Network;
use specie_prover::hash::{bridge_derived_salt_12, bridge_released_coin_12};
use specie_prover::state_machine::{release_fee, AGG_LAG, MAX_RELEASE_AMOUNT};

#[path = "../../../validity/tests/common/fixture_fee.rs"]
mod fixture_fee;

/// the ASERT anchor's compact target, PARSED from the conformance KAT rather than transcribed — the same
/// source `joint_fixture_produce.rs` reads, for the same reason: no spec value is typed in a fixture.
const DIFF_KATS: &str = include_str!("../../../../conformance/difficulty_kats.json");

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
/// the lock block (lock variant)
const LOCK_H: u64 = 131;
/// the one-time leaf the LOCK input is signed at: the owner of block 130's register output
const LOCK_LEAF: u32 = 4_243;
/// the amount the lock moves into the chain's reserve (a legal a_lock: >= F_FEE + FLOOR, <= A_MAX)
const A_LOCK: u64 = 10_000_000;
/// the release block
const RELEASE_H: u64 = 132;
/// Gross burn amount in the placed record. The inclusion height determines the minted net.
const RELEASE_GROSS: u64 = 4_000_002;

/// a deterministic Word from a seed (the same shape the fold crate's own release bake uses)
fn wd(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_add(i as u32)))
}

/// everything block 132's header, body and export need from the release, gathered before the block applies
struct RelPending {
    release: WireReleaseGross,
    wit: WireBatchWitness,
    coin: Word12,
    gross: u64,
    burn_id: Word12,
    reg_root_before: Word12,
    reg_root_after: Word12,
    nul_root_before: Word12,
    nul_root_after: Word12,
    bal_before: u64,
    bal_after: u64,
    verdict: String,
    /// THE PROOF'S OWN public inputs, read off the wrapped proof rather than rebuilt from the
    /// expected release. This distinction matters: public inputs reconstructed from the
    /// release would make the comparison circular.
    burn_pi: Vec<u32>,
    /// the commitment computed from the WITNESS's verification key (`wrap_vk_commit_field` over the
    /// proof's own verifier data), kept separate from the chain's REGISTERED commitment so the two
    /// can be matched rather than assumed equal.
    witness_vk_commit: Word12,
}
/// the tip of the chain this variant is built on; the baseline's is depth-derived and not a constant
const TIP: u64 = 130;

/// the child's base fee. The fixture's own `base_fee_for_child` prices a COINBASE-ONLY parent; block 131's parent (130) carries one
/// v3 transaction, so its occupancy and load are the tx-bearing ones (the same two functions the consensus rule reads).
fn child_base_fee(parent_base_fee: u64, parent_height: u64, parent_cb_outs: u64) -> u64 {
    if parent_height == TIP {
        base_fee_next(parent_base_fee,
                      payload_vbytes(1, [(tx_wire::TX_VERSION_V3, 1usize, 1usize)], 0),
                      block_load(1, 1, 1, 0, 1, 0))
    } else if parent_height == LOCK_H {
        base_fee_next(parent_base_fee,
                      payload_vbytes(1, [(tx_wire::TX_VERSION_V2, 1usize, 1usize)], 0),
                      block_load(1, 1, 1, 1, 0, 0))
    } else {
        fixture_fee::base_fee_for_child(parent_base_fee, parent_cb_outs)
    }
}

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
#[ignore = "mines 133 blocks at the anchor difficulty (130 reused with SPECIE_REUSE_NONCES) and bakes a real wrap burn proof (SPECIE_FOLD_PROD=1); run explicitly to regenerate the release chain fixture"]
fn chain_to_height_132_is_built_and_checked_by_one_run() {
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
    // the SECOND one-time leaf, fixed before the coin it will spend exists (block 130's register output)
    let (lock_leaf_hash, lock_owner) = root_of(&c, &sk_seed, &kp_tree, LOCK_LEAF, &auth);
    assert_ne!(lock_owner, spend_owner, "the lock identity is a different owner from the register's input owner");
    // the registered chain's release-VK commitment is the REAL wrap VK commitment, as the fold crate's own release bake derives it
    let (key_bundle, _) = make_batch_burn_bundle(wd(1), wd(2), wd(3),
        &[BatchBurnWitness::new(RELEASE_GROSS, wd(4), wd(6) )]);
    let vk_commit = wrap_vk_commit_field(wrap_real_batch_burn_cached(&key_bundle).0);
    eprintln!("the real release-VK commitment is computed");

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
    // the bridge root the tip's header carries (post-registration) and the registration record for the export
    let mut tip_bridge_root: Word12 = bridge_empty;
    let mut tip_reg_js: Option<String> = None;
    // what block 131 needs from block 130 (the registry, the chain id, the nullifier root) and what it hands the export
    let mut chain_registry: Option<Registry> = None;
    let mut chain_cid: Option<Word12> = None;
    let mut chain_nul_root: Word12 = exec_empty;
    let mut lock_bridge_root: Word12 = bridge_empty;
    let mut lock_out: Option<(u64, Word12, Word12)> = None;
    let mut lock_dig: Option<Word12> = None;
    let mut lock_js_prefix: Option<String> = None;
    let mut lock_js: Option<String> = None;
    let mut chain_reg_params: Option<tx_wire::RegParams> = None;
    let mut rel_pending: Option<RelPending> = None;
    let mut release_bridge_root: Word12 = bridge_empty;
    let mut release_js: Option<String> = None;

    for h in 1..=RELEASE_H {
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
        let parent_txs_placement: u64 = if parent_height == TIP || parent_height == LOCK_H { 4 * (1 + 1) } else { 0 };
        let parent_occupancy: u64 = if parent_height == TIP {
            payload_vbytes(1, [(tx_wire::TX_VERSION_V3, 1usize, 1usize)], 0)
        } else if parent_height == LOCK_H {
            payload_vbytes(1, [(tx_wire::TX_VERSION_V2, 1usize, 1usize)], 0)
        } else {
            fixture_fee::occupancy(parent_cb_outs)
        };
        assert_eq!(parent_body.len() as u64,
                   parent_occupancy + 4 + 4 * parent_matured + parent_txs_placement,
                   "the parent body IS the occupancy metric plus the placement overhead the metric excludes");

        // **THE tip'S SPEND FEES, both halves, computed before the coinbase one of them pays.** The
        // congestion fee is BURNED; the security fee `sec_fee(height, Sigma-in)` is PAID TO THE COINBASE, so
        // `Sigma-cb = emission(h) + Sigma sec_fee` and the coinbase cannot be built until the fee this
        // block's spend will owe is known. Both halves are decided before the transaction is assembled:
        // its input is block 1's coinbase, already mined, and its 1-in/2-out shape fixes vsize at
        // VSIZE_REF. Every height below the tip carries no transaction, hence no security fee.
        let (tip_realized_fee, tip_sec_fee) = if h == tip {
            let sum_in = cb_coin[0].0;
            (
                realized_fee(child_base_fee(parent_hdr.base_fee, parent_height, parent_cb_outs),
                             vsize(tx_wire::TX_VERSION_V3, 1, 1)),
                sec_fee(h, sum_in),
            )
        } else if h == LOCK_H {
            // the lock spends block 130's register output
            let sum_in = spend_outs[0].0;
            (
                realized_fee(child_base_fee(parent_hdr.base_fee, parent_height, parent_cb_outs),
                             vsize(tx_wire::TX_VERSION_V2, 1, 1)),
                sec_fee(h, sum_in),
            )
        } else {
            (0, 0)
        };

        // the coinbase: height 1's is paid to the SIGNING identity, every other to the derived owner
        let amount = emission(h) + tip_sec_fee + if h == RELEASE_H { release_fee(h, RELEASE_GROSS) } else { 0 };
        let owner = if h == 1 { spend_owner } else { owner_at(h) };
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
            // ONE floating output (the floor exemption of a single-output tx applies); the surplus is the congestion fee, the
            // security fee AND the exact REGISTRATION_FEE (validate_bridge_register: `sum(in) - sum(out) - REGISTRATION_FEE ==
            // realized + sec`).
            assert!(in_amount > spend_fee + spend_sec_fee + REGISTRATION_FEE,
                    "the coinbase must cover the congestion fee, the security fee and the registration fee");
            let out0 = in_amount - spend_fee - spend_sec_fee - REGISTRATION_FEE;
            assert!(out0 > 0, "the single output must carry a real amount");
            assert_eq!(in_amount - out0, spend_fee + spend_sec_fee + REGISTRATION_FEE,
                       "Sigma-in minus Sigma-out must be exactly congestion + security + REGISTRATION_FEE");
            assert_eq!(cb_coin[cb_coin.len() - 1].0, emission(h) + spend_sec_fee,
                       "Sigma-cb must be emission(height) + Sigma sec_fee");

            let o0_owner = lock_owner; // block 131 spends this coin, so it must be signable
            let o0_salt = coinbase_salt_12(&c, 1_000 + h, 0);
            spend_outs = vec![(out0, o0_owner, o0_salt)];

            // the state-machine view: one input commitment deleted, ONE output commitment created
            state_txs.push(StTx {
                inputs: vec![commitment_of_12(&c, in_amount, &in_owner, &in_salt)],
                outputs: vec![commitment_of_12(&c, out0, &o0_owner, &o0_salt)],
            });

            // the five registration words, drawn from the fixture's own deterministic stream AFTER the signing identity
            // (so the identity above is unchanged); the envelope version is an ADMITTED one, read from the repo's list
            let reg_params = tx_wire::RegParams {
                burn_contract: r.word(),
                anchor_genesis: r.word(),
                recovery_rule: r.word(),
                release_vk_commit: vk_commit,
                envelope_version: ENVELOPE_VERSION_V1,
                staleness_window: { let _ = r.u32(); 100 },
            };
            let reg_words = reg_params.param_words();
            assert!(SUPPORTED_ENVELOPE_VERSIONS.contains(&ENVELOPE_VERSION_V1), "the release verifier's profile is an admitted envelope");
            assert_eq!(reg_words[specie_prover::tx_wire::pw::CFG], conformant_cfg_word(100),
                       "the registered config word is the conformant one the release gate pins");
            let cid = reg_params.chain_id(&c);
            assert_eq!(cid, specie_prover::bridge_register::chain_id_12(&c, &reg_words),
                       "the chain id is the repo's own fold over the five param words");

            // APPLY THE REGISTRATION the way production's reference path does (envelope, duplicate, fee), on the registry the
            // parent's header commits to; the burned value is what the conservation above actually leaves, not the constant
            let mut registry = Registry::default();
            let reg_root_before = registry.root(&c);
            let nul_root = Nullifier::default().root(&c);
            assert_eq!(bridge_root_12(&c, &reg_root_before, &nul_root, &exec_empty), bridge_empty,
                       "the registry this registration applies to IS the one the parent header's bridge root commits to");
            assert_eq!(w48(&bridge_empty), hdrs[hdrs.len() - 1].1.bridge_root, "the parent header carries that bridge root");
            let fee_burned = in_amount - out0 - spend_fee - spend_sec_fee;
            assert_eq!(fee_burned, REGISTRATION_FEE, "the surplus beyond the two fees is exactly the registration fee");
            apply_registrations_12(&c, &mut registry, &[Registration12 {
                chain_id: cid,
                anchor_genesis: reg_params.anchor_genesis,
                envelope_version: reg_params.envelope_version,
                fee_burned,
            }]).expect("production's registration rules must accept this registration");
            let reg_root_after = registry.root(&c);
            assert_ne!(reg_root_before, reg_root_after, "the registry must have moved");
            assert!(registry.contains(&cid), "the chain is registered");
            assert_eq!(registry.anchor(&cid), Some((reg_params.anchor_genesis, 0)), "registered with its anchor genesis, mono 0");
            assert_eq!(registry.balance(&cid), 0, "a fresh pool holds nothing");

            // the bridge-op digest of THIS block: the production fold over the block's segments (delete, insert, register),
            // cross-checked against the op-5 leaf built from the exec-root's own definition
            let segs = vec![
                Seg { op: Op::InputDelete, amount: in_amount, owner: in_owner, salt: in_salt },
                Seg { op: Op::OutputInsert, amount: out0, owner: o0_owner, salt: o0_salt },
                Seg { op: Op::BridgeRegister, amount: 0, owner: cid, salt: exec_empty },
            ];
            let bridge_op_digest = bridge_op_digest_of_slots(&c, &segs, &[], &[in_slot as u32, 0, 0]);
            let reg_leaf = exec_leaf_12_txbound(&c, OP_BRIDGE_REGISTER_INSERT, 1, 0, &hash_two_n12(&c, &cid, &cid));
            assert_eq!(bridge_op_digest, hash_two_n12(&c, &exec_empty, &reg_leaf),
                       "the circuit's bridge-op digest is the one-leaf fold of the op-5 leaf at tx_index 1");
            tip_bridge_root = bridge_root_12(&c, &reg_root_after, &nul_root, &bridge_op_digest);
            assert_ne!(tip_bridge_root, bridge_empty, "the tip's bridge root must differ from the empty one");
            chain_registry = Some(registry.clone());
            chain_cid = Some(cid);
            chain_nul_root = nul_root;
            chain_reg_params = Some(reg_params.clone());
            tip_reg_js = Some(format!(
                "{{\n    \"burn_contract\": {},\n    \"anchor_genesis\": {},\n    \"recovery_rule\": {},\n    \
                 \"release_vk_commit\": {},\n    \"config\": {},\n    \"envelope_version\": {},\n    \
                 \"staleness_window\": {},\n    \"chain_id\": {},\n    \
                 \"registry_root_before\": {},\n    \"registry_root_after\": {},\n    \"nullifier_root\": {},\n    \
                 \"bridge_op_digest\": {},\n    \"bridge_root_before\": {},\n    \"bridge_root_after\": {},\n    \
                 \"registration_fee\": {},\n    \"fee_burned\": {},\n    \"tx_index\": 1,\n    \"op_type\": {}\n  }}",
                js_u64(&limbs(&reg_params.burn_contract)), js_u64(&limbs(&reg_params.anchor_genesis)),
                js_u64(&limbs(&reg_params.recovery_rule)), js_u64(&limbs(&reg_params.release_vk_commit)),
                js_u64(&limbs(&reg_words[specie_prover::tx_wire::pw::CFG])),
                reg_params.envelope_version, reg_params.staleness_window, js_u64(&limbs(&cid)),
                js_u64(&limbs(&reg_root_before)), js_u64(&limbs(&reg_root_after)), js_u64(&limbs(&nul_root)),
                js_u64(&limbs(&bridge_op_digest)), js_u64(&limbs(&bridge_empty)), js_u64(&limbs(&tip_bridge_root)),
                REGISTRATION_FEE, fee_burned, OP_BRIDGE_REGISTER_INSERT,
            ));

            // the WIRE view, which is what the digest and the signature are over
            let mut wtx = tx_wire::WireTx {
                version: tx_wire::TX_VERSION_V3,
                // the signed ceiling covers the congestion and security halves (production's `FeeCeilingExceeded`); the
                // registration fee leaves the surplus beside them, not through the ceiling
                fee_max: spend_fee + spend_sec_fee,
                expiry_height: TIP + 10,
                inputs: vec![tx_wire::WireInput {
                    amount: in_amount,
                    owner: in_owner,
                    salt: in_salt,
                    idx: in_slot as u32,
                    sig: Vec::new(),
                }],
                outputs: vec![tx_wire::WireOutput { amount: out0, owner: o0_owner, salt: o0_salt, idx: 0 }],
                lock: None,
                reg_params: Some(reg_params.clone()),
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

        if h == LOCK_H {
            let registry = chain_registry.as_mut().expect("block 130 registered the chain");
            let cid = chain_cid.expect("the registered chain id");
            let (in_amount, in_owner, in_salt) = spend_outs[0];
            assert_eq!(in_owner, lock_owner, "the lock's input is the register's output, owned by the lock identity");
            let in_cm = commitment_of_12(&c, in_amount, &in_owner, &in_salt);
            // the state ENTERING 131 holds block 130's output (outputs enter the state at once; only a coinbase waits)
            let in_slot = slot_of(&st, &in_cm);
            let lock_fee = tip_realized_fee;
            let lock_sec = tip_sec_fee;
            assert_eq!(lock_sec, sec_fee(h, in_amount), "the security fee this block's coinbase was paid is the one the lock owes");
            assert_eq!(cb_coin[cb_coin.len() - 1].0, emission(h) + lock_sec, "Sigma-cb must be emission(height) + Sigma sec_fee");
            let a_lock = A_LOCK;
            assert!(a_lock >= F_FEE + FLOOR && a_lock <= specie_prover::hash::A_MAX, "a legal a_lock");
            assert!(in_amount > a_lock + lock_fee + lock_sec, "the input must cover the lock, the congestion fee and the security fee");
            // ONE floating change output; the lock itself is NOT an output: it credits the reserve
            let out0 = in_amount - a_lock - lock_fee - lock_sec;
            assert!(out0 > 0, "the single change output must carry a real amount");
            assert_eq!(in_amount - out0 - a_lock, lock_fee + lock_sec,
                       "Sigma-in minus Sigma-out minus a_lock must be exactly congestion + security");
            let o_owner = owner_at(1_000 + h);
            let o_salt = coinbase_salt_12(&c, 1_000 + h, 0);
            lock_out = Some((out0, o_owner, o_salt));
            state_txs.push(StTx {
                inputs: vec![in_cm],
                outputs: vec![commitment_of_12(&c, out0, &o_owner, &o_salt)],
            });
            let lf = tx_wire::LockFields {
                chain_id: cid,
                a_lock,
                mint_selector: r.u32() % 1_000_000,
                dest: r.word(),
                nonce: r.word(),
            };
            let mint = lf.mint_commitment(&c);
            assert_ne!(mint, exec_empty, "the derived mint commitment is not the zero sentinel");

            // APPLY THE LOCK to the registry block 130 produced: op-3 credits the chain's reserve, touches nothing in S
            let reg_root_before = registry.root(&c);
            let bal_before = registry.balance(&cid);
            assert_eq!(bal_before, 0, "a freshly registered pool holds nothing");
            registry.credit(&cid, a_lock).expect("the reserve credit must be accepted for a registered chain");
            let reg_root_after = registry.root(&c);
            assert_ne!(reg_root_before, reg_root_after, "the registry must have moved (the reserve is part of the leaf)");
            assert_eq!(registry.balance(&cid), a_lock, "the reserve rose by exactly a_lock");
            assert_eq!(registry.anchor(&cid).map(|a| a.1), Some(0), "the mono is untouched by a credit");

            // the bridge-op digest of THIS block: the production fold over the lock tx's segments, cross-checked against the op-3 leaf
            // built from the exec-root's own definition (pair = h2(lock_word, mint_commitment))
            let segs = vec![
                Seg { op: Op::InputDeleteLock, amount: in_amount, owner: in_owner, salt: in_salt },
                Seg { op: Op::OutputInsert, amount: out0, owner: o_owner, salt: o_salt },
                Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: exec_empty },
            ];
            let bridge_op_digest = bridge_op_digest_of_slots(&c, &segs, &[], &[in_slot as u32, 0, 0]);
            let lock_leaf = exec_leaf_12_txbound(&c, OP_BRIDGE_LOCK_RESERVE, 1, 0,
                                                 &hash_two_n12(&c, &digest_w24::lock_word(a_lock), &mint));
            assert_eq!(bridge_op_digest, hash_two_n12(&c, &exec_empty, &lock_leaf),
                       "the circuit's bridge-op digest is the one-leaf fold of the op-3 leaf at tx_index 1");
            lock_bridge_root = bridge_root_12(&c, &reg_root_after, &chain_nul_root, &bridge_op_digest);
            assert_ne!(lock_bridge_root, tip_bridge_root, "the lock block's bridge root must move");

            let mut wtx = tx_wire::WireTx {
                version: tx_wire::TX_VERSION_V2,
                fee_max: lock_fee + lock_sec,
                expiry_height: LOCK_H + 10,
                inputs: vec![tx_wire::WireInput { amount: in_amount, owner: in_owner, salt: in_salt, idx: in_slot as u32, sig: Vec::new() }],
                outputs: vec![tx_wire::WireOutput { amount: out0, owner: o_owner, salt: o_salt, idx: 0 }],
                lock: Some(lf),
                reg_params: None,
            };
            let dig = tx_wire::dig(&c, &wtx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the lock digest must compute");
            lock_dig = Some(dig);
            let sig = xmss_sig::sign(&c, &sk_seed, &kp_tree, LOCK_LEAF, &dig, &auth);
            assert_eq!(xmss_sig::leaf_of(&c, &dig, &sig), lock_leaf_hash,
                       "the leaf recovered from the lock's signature is not the leaf fixed for the lock identity");
            assert!(xmss_sig::verify(&c, &lock_owner, &dig, &sig), "production's own verifier must accept the lock's signature");
            wtx.inputs[0].sig = xmss_sig::serialize(&sig);
            assert_eq!(tx_wire::deserialize(&wtx.serialize()).ok().as_ref(), Some(&wtx),
                       "the lock tx round-trips through the production parser");
            assert_eq!(tx_wire::fee_of(&wtx).expect("fee_of"), lock_fee + lock_sec,
                       "the wire surplus (sin - sout - a_lock) is exactly congestion + security");

            let digits = digest_w24::message_digits(&c, &dig);
            let words = digest_w24::expand_seed_to_message(&c, &dig);
            lock_js_prefix = Some(format!(
                "{{\n    \"in_slot\": {},\n    \"in_amount\": {},\n    \"in_owner\": {},\n    \"in_salt\": {},\n    \
                 \"a_lock\": {},\n    \"fee\": {},\n    \"sec_fee\": {},\n    \"fee_max\": {},\n    \"expiry\": {},\n    \
                 \"chain_id\": {},\n    \"mint_selector\": {},\n    \"dest\": {},\n    \"nonce\": {},\n    \"mint_commitment\": {},\n    \
                 \"change\": {{\"amount\":{},\"owner\":{},\"salt\":{}}},\n    \
                 \"digest\": {},\n    \"leaf_index\": {},\n    \"tx_index\": 1,\n    \"op_type\": {},\n    \
                 \"state_entering\": [[{}, {}]],\n    \
                 \"registry_root_before\": {},\n    \"registry_root_after\": {},\n    \"nullifier_root\": {},\n    \
                 \"reserve_before\": {},\n    \"reserve_after\": {},\n    \
                 \"bridge_op_digest\": {},\n    \"bridge_root_before\": {},\n    \"bridge_root_after\": {},\n    \
                 \"witness\": {{\n      \"owner_root\": {},\n      \"seed\": {},\n      \"leaf\": {},\n      \"leaf_index\": {},\n      \
                 \"kp\": {},\n      \"kp_tree\": {},\n      \"digits\": {},\n      \"expansion_words\": {},\n      \
                 \"sigma\": [\n        {}\n      ],\n      \"auth\": [\n        {}\n      ]\n    }}",
                in_slot, in_amount, js_u64(&limbs(&in_owner)), js_u64(&limbs(&in_salt)),
                a_lock, lock_fee, lock_sec, lock_fee + lock_sec, LOCK_H + 10,
                js_u64(&limbs(&cid)), lf.mint_selector, js_u64(&limbs(&lf.dest)), js_u64(&limbs(&lf.nonce)), js_u64(&limbs(&mint)),
                out0, js_u64(&limbs(&o_owner)), js_u64(&limbs(&o_salt)),
                js_u64(&limbs(&dig)), LOCK_LEAF, OP_BRIDGE_LOCK_RESERVE,
                in_slot, js_u64(&limbs(&in_cm)),
                js_u64(&limbs(&reg_root_before)), js_u64(&limbs(&reg_root_after)), js_u64(&limbs(&chain_nul_root)),
                bal_before, a_lock,
                js_u64(&limbs(&bridge_op_digest)), js_u64(&limbs(&tip_bridge_root)), js_u64(&limbs(&lock_bridge_root)),
                js_u64(&limbs(&lock_owner)), js_u64(&limbs(&dig)), js_u64(&limbs(&lock_leaf_hash)), LOCK_LEAF,
                js32(&sig.wots.kp.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
                js32(&sig.kp_tree.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
                js32(&digits),
                js32(&words.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
                jwords(&sig.wots.sigma), jwords(&sig.auth),
            ));
            wire_txs.push(wtx);
        }

        if h == RELEASE_H {
            let registry = chain_registry.as_mut().expect("block 130 registered the chain");
            let cid = chain_cid.expect("the registered chain id");
            let rp = chain_reg_params.clone().expect("the registration params");
            let gross = RELEASE_GROSS;
            let net = gross - release_fee(h, gross);
            assert!(h > AGG_LAG, "a release below the aggregation lag is a ramp no-op");
            assert!(net >= FLOOR && gross <= MAX_RELEASE_AMOUNT, "a legal gross release amount");
            let dest = owner_at(1_000 + h);
            let burn_id = wd(0x7004);
            let nf = expected_nf(&c, &cid, &burn_id);
            let (bundle, _) = make_batch_burn_bundle(cid, rp.anchor_genesis, rp.burn_contract,
                &[BatchBurnWitness { gross_amount: gross, dest_owner: dest, burn_id,
            domain: Network::Regtest.domain_limbs(h),
        }]);
            let (bd, bp) = wrap_real_batch_burn_cached(&bundle);
            let burn_pi: Vec<u32> = bp.public_inputs.iter().map(|f| f.as_canonical_u32()).collect();
            assert_eq!(burn_pi.len(), specie_prover::bridge_verify::BATCH_WRAP_NUM_PIS);
            let witness_vk_commit = wrap_vk_commit_field(bd);
            assert_eq!(wrap_vk_commit_field(bd), vk_commit, "the burn's wrap VK is the one the chain registered at block 130");
            let wit = ReleaseWitness { burn_vo: bd.verifier_only.clone(), burn_proof: bp, param_words: rp.param_words().try_into().expect("five param words") }
                .to_batch_wire(1)
                .expect("the release witness serializes to its wire form");
            let release = WireReleaseGross { chain_id: cid, gross, dest, nf, idx: 0 };
            // THE PRODUCTION ACCEPT GATE: statement + witness against the registered root of trust
            let verdict = accept_batch_release_stateless(&c, &canonical_batch_burn_common(), Network::Regtest, h, &[release], &wit, &vk_commit, &rp.burn_contract, &rp.anchor_genesis);
            assert_eq!(verdict, ReleaseScreenVerdict::Foldable, "the production release accept gate must return Foldable");
            // the registry reserve and the nullifier, applied exactly as the native reference does
            let mut nullifier = Nullifier::default();
            let nul_root_before = nullifier.root(&c);
            assert_eq!(nul_root_before, chain_nul_root, "no nullifier has been consumed before the release");
            let reg_root_before = registry.root(&c);
            let bal_before = registry.balance(&cid);
            assert_eq!(bal_before, A_LOCK, "the reserve block 131's lock funded");
            apply_releases_12(&c, registry, &mut nullifier, &[Release12 { chain_id: cid, amount: gross, nf }], h)
                .expect("the native release apply must accept");
            let bal_after = registry.balance(&cid);
            assert_eq!(bal_after, A_LOCK - gross, "the reserve is debited by the GROSS amount");
            let reg_root_after = registry.root(&c);
            assert_ne!(reg_root_before, reg_root_after, "the registry must have moved");
            let nul_root_after = nullifier.root(&c);
            assert_ne!(nul_root_before, nul_root_after, "the nullifier root must have moved");
            let coin = bridge_released_coin_12(&c, net, &dest, &nf);
            assert_eq!(coin, commitment_of_12(&c, net, &dest, &bridge_derived_salt_12(&c, &nf)),
                       "the released coin is the commitment over the derived salt");
            assert!(wire_txs.is_empty(), "block 132 carries no ordinary transaction");
            rel_pending = Some(RelPending {
                release, wit, coin, gross, burn_id,
                reg_root_before, reg_root_after, nul_root_before, nul_root_after, bal_before, bal_after,
                verdict: format!("{:?}", verdict),
                burn_pi, witness_vk_commit,
            });
        }

        // ---- EXECUTE: deletes first, then matured inserts, then tx outputs -------------------------
        let journal = apply_block(
            &mut st,
            &Block { coinbase_matured: popped.clone(), txs: state_txs.clone() },
        )
        .expect("the block must apply");
        if h == RELEASE_H {
            st.create(rel_pending.as_ref().expect("the release was prepared").coin).expect("the released coin must enter S");
        }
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
            assert_eq!(wire_txs[0].outputs.len(), 1, "a v3 register has exactly one output");
            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert!(a != matured_slot, "the output slot collides with the matured insert's: writtenSlots would repeat");
            // **PLACEMENT IS OUTSIDE THE DIGEST — CHECKED, NOT ASSUMED.** If `dig` read the slot, the
            // signature produced before the patch would no longer verify, and the fixture would be
            // silently unauthorized.
            let d2 = tx_wire::dig(&c, &wire_txs[0], specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the digest must still compute");
            assert_eq!(d2, tip_dig_preplacement.expect("the pre-placement digest"),
                       "patching the output slots CHANGED dig: placement is not outside the digest");
        }

        if h == LOCK_H {
            let (amt, own, slt) = lock_out.expect("the lock's change output");
            let cm = commitment_of_12(&c, amt, &own, &slt);
            let a = slot_of(&st, &cm) as u32;
            wire_txs[0].outputs[0].idx = a;
            assert_eq!(wire_txs[0].outputs.len(), 1, "a v2 lock has exactly one output");
            assert_eq!(popped.len(), 1, "block 131 matures height 3's coinbase");
            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert!(a != matured_slot, "the output slot collides with the matured insert's: writtenSlots would repeat");
            let d2 = tx_wire::dig(&c, &wire_txs[0], specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the digest must still compute");
            assert_eq!(d2, lock_dig.expect("the lock digest"), "patching the output slot CHANGED dig: placement is not outside the digest");
            lock_js = Some(format!("{},\n    \"out_slot\": {}\n  }}", lock_js_prefix.take().expect("the lock record"), a));
        }

        if h == RELEASE_H {
            let p = rel_pending.as_mut().expect("the release was prepared");
            let slot = slot_of(&st, &p.coin) as u32;
            p.release.idx = slot;
            assert_eq!(popped.len(), 1, "block 132 matures height 4's coinbase");
            assert!(slot != slot_of(&st, &popped[0]) as u32, "the released coin's slot collides with the matured insert's");
            let segs = vec![Seg { op: Op::BridgeRelease(p.release.nf, p.gross), amount: p.gross - release_fee(h, p.gross), owner: p.release.dest,
                                  salt: bridge_derived_salt_12(&c, &p.release.nf) }];
            let bridge_op_digest = bridge_op_digest_of_slots(&c, &segs, &[], &[slot]);
            let txi = wire_txs.len() as u32;
            let leaf = exec_leaf_12_release(&c, txi, slot, p.gross, &hash_two_n12(&c, &p.coin, &p.release.nf));
            assert_eq!(bridge_op_digest, hash_two_n12(&c, &exec_empty, &leaf),
                       "the circuit's bridge-op digest is the one-leaf fold of the op-4 leaf at tx_index = txs.len()");
            release_bridge_root = bridge_root_12(&c, &p.reg_root_after, &p.nul_root_after, &bridge_op_digest);
            assert_ne!(release_bridge_root, lock_bridge_root, "the release block's bridge root must move");
            release_js = Some(format!(
                "{{\n    \"chain_id\": {},\n    \"net\": {},\n    \"gross\": {},\n    \"dest\": {},\n    \"nf\": {},\n    \"burn_id\": {},\n    \
                 \"idx\": {},\n    \"coin\": {},\n    \"derived_salt\": {},\n    \"tx_index\": {},\n    \"op_type\": {},\n    \
                 \"witness_proof_bytes\": {},\n    \"witness_vk_bytes\": {},\n    \"release_vk_commit\": {},\n    \
                     \"witness_vk_commit\": {},\n    \"burn_pi\": {},\n    \"burn_pi_len\": {},\n    \
                 \"accept_verdict\": \"{}\",\n    \"fold_prod\": {},\n    \
                 \"registry_root_before\": {},\n    \"registry_root_after\": {},\n    \"nullifier_root_before\": {},\n    \"nullifier_root_after\": {},\n    \
                 \"reserve_before\": {},\n    \"reserve_after\": {},\n    \
                 \"bridge_op_digest\": {},\n    \"bridge_root_before\": {},\n    \"bridge_root_after\": {},\n    \"coinbase_fee_component\": {}\n  }}",
                js_u64(&limbs(&p.release.chain_id)), p.gross - release_fee(h,p.gross), p.gross, js_u64(&limbs(&p.release.dest)),
                js_u64(&limbs(&p.release.nf)), js_u64(&limbs(&p.burn_id)),
                slot, js_u64(&limbs(&p.coin)), js_u64(&limbs(&bridge_derived_salt_12(&c, &p.release.nf))), txi, OP_BRIDGE_RELEASE_INSERT,
                p.wit.proof_bytes.len(), p.wit.vk_bytes.len(), js_u64(&limbs(&vk_commit)),
                js_u64(&limbs(&p.witness_vk_commit)),
                format!("[{}]", p.burn_pi.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")),
                p.burn_pi.len(),
                p.verdict, std::env::var("SPECIE_FOLD_PROD").is_ok(),
                js_u64(&limbs(&p.reg_root_before)), js_u64(&limbs(&p.reg_root_after)),
                js_u64(&limbs(&p.nul_root_before)), js_u64(&limbs(&p.nul_root_after)),
                p.bal_before, p.bal_after,
                js_u64(&limbs(&bridge_op_digest)), js_u64(&limbs(&lock_bridge_root)), js_u64(&limbs(&release_bridge_root)), release_fee(h,p.gross),
            ));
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
            if let Some(p) = &t.reg_params {
                let cid = p.chain_id(&c);
                ops.push((OP_BRIDGE_REGISTER_INSERT, (k + 1) as u32, 0, hash_two_n12(&c, &cid, &cid)));
            }
            if let Some(l) = &t.lock {
                ops.push((OP_BRIDGE_LOCK_RESERVE, (k + 1) as u32, 0,
                          hash_two_n12(&c, &digest_w24::lock_word(l.a_lock), &l.mint_commitment(&c))));
            }
        }
        let mut execution_root = exec_digest_12_txbound(&c, &ops);
        if let Some(p) = &rel_pending {
            let pair = hash_two_n12(&c, &p.coin, &p.release.nf);
            let leaf = exec_leaf_12_release(&c, wire_txs.len() as u32, p.release.idx, p.gross, &pair);
            execution_root = hash_two_n12(&c, &execution_root, &leaf);
        }
        // the empty table's fold is ZERO — CHECKED, so the genesis header's constant is justified
        // mechanically rather than by reading the function.
        assert_eq!(ops.is_empty() && rel_pending.is_none(), execution_root == exec_empty,
                   "height {h}: the op table is empty iff its fold is ZERO");
        assert_eq!(ops.is_empty() && rel_pending.is_none(), h < maturity + 1,
                   "height {h}: only {} (the matured insert) and {} (insert + spend) carry ops",
                   maturity + 1, tip);
        let (rel_stmts, rel_wits): (Vec<WireReleaseGross>, Vec<WireBatchWitness>) = match &rel_pending {
            Some(p) => (vec![p.release], vec![p.wit.clone()]),
            None => (Vec::new(), Vec::new()),
        };
        let body = serialize_producer_body_batch_v2(&[(amount, owner)], &matured_slots, &wire_txs, &rel_stmts, &rel_wits);
        let mut leaves: Vec<Vec<u8>> = vec![coinbase_leaf(&[(amount, owner)]), tx_wire::matured_leaf(&matured_slots)];  // The matured item follows the coinbase item (node/specs/BLOCK-BODY-WIRE-FORMAT.md).
        for t in &wire_txs {
            leaves.push(t.serialize());
        }
        for (rs, rw) in rel_stmts.iter().zip(rel_wits.iter()) {
            leaves.push(batch_release_leaf(rs, rw));
        }
        let payload_root = header::payload_root(&leaves);
        let base_fee = child_base_fee(parent_hdr.base_fee, parent_height, parent_cb_outs);
        if h == LOCK_H {
            assert_eq!(tip_realized_fee, realized_fee(base_fee, vsize(tx_wire::TX_VERSION_V2, 1, 1)),
                       "the lock's congestion fee is the header's own base fee priced at the v2 1-in/1-out vsize");
        }
        if h == TIP {
            assert_eq!(spend_fee, realized_fee(base_fee, vsize(tx_wire::TX_VERSION_V3, 1, 1)),
                       "the register's congestion fee is the header's own base fee priced at the v3 1-in/1-out vsize");
        }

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
            bridge_root: w48(&if h == RELEASE_H { release_bridge_root } else if h == LOCK_H { lock_bridge_root } else if h == TIP { tip_bridge_root } else { bridge_empty }),
            base_fee,
        };
        let (nonce, pow) = match reuse.as_ref().filter(|_| h < TIP).and_then(|v| v.get(h as usize)) {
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
        hdrs.push((h, hdr.clone(), hdr.id()));
        bodies.push((h, body));
    }

    // ---- WHAT THE RUN ESTABLISHES, asserted here so the export cannot be of a broken chain ---------
    assert_eq!(hdrs.len() as u64, RELEASE_H + 1, "every height from 0 to {RELEASE_H} is present");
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
    assert_eq!(cb_coin.len(), RELEASE_H as usize, "expected {} coinbase coins, got {}", RELEASE_H, cb_coin.len());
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

    // EVERY body, for Tier 3: `Chained` wants a `ValidBlock` at every height and each one reads its own
    // body plus its parent's. The heights are ASSERTED against the index rather than assumed, so a
    // misalignment surfaces here instead of as a Lean theorem about the wrong block.
    for (i, (h, _)) in bodies.iter().enumerate() {
        assert_eq!(*h, i as u64, "bodies[{i}] carries height {h}, not {i}");
    }
    assert_eq!(bodies.len(), (RELEASE_H + 1) as usize, "expected {} bodies, got {}", RELEASE_H + 1, bodies.len());
    let all_bodies: Vec<String> = bodies.iter().map(|(_, b)| format!("\"{}\"", hex(b))).collect();

    // the three exported bodies ARE heights 128, 129 and 130 — checked, because `bodies.len() - 3` is an
    // index and an off-by-one here would hand Lean the wrong block's body with nothing to notice.
    assert_eq!(bodies[bodies.len() - 3].0, RELEASE_H - 2, "the grandparent body is not height {}", RELEASE_H - 2);
    assert_eq!(bodies[bodies.len() - 2].0, RELEASE_H - 1, "the parent body is not height {}", RELEASE_H - 1);
    assert_eq!(bodies[bodies.len() - 1].0, RELEASE_H, "the tip body is not height {RELEASE_H}");

    let out = format!(
        "{{\n  \"smoke\": {},\n  \"tip_height\": {},\n  \"headers\": [\n    {}\n  ],\n  \
         \"bodies\": [\n    {}\n  ],\n  \
         \"cb_commits\": [\n    {}\n  ],\n  \
         \"grandparent_body\": \"{}\",\n  \"parent_body\": \"{}\",\n  \"tip_body\": \"{}\",\n  \
         \"spend\": {{\n    \"in_slot\": {},\n    \"in_amount\": {},\n    \"in_owner\": {},\n    \
         \"in_salt\": {},\n    \"fee\": {},\n    \"sec_fee\": {},\n    \"fee_max\": {},\n    \
         \"expiry\": {},\n    \"outputs\": [{}],\n    \
         \"digest\": {},\n    \"leaf_index\": {}\n  }},\n  \
         \"ring_entering_tip\": [\n    {}\n  ],\n  \
         \"state_entering_tip\": [[{}, {}]],\n  \"witness\": {},\n  \"register\": {},\n  \"lock\": {},\n  \"release\": {}\n}}\n",
        if smoke() { "true" } else { "false" },
        RELEASE_H,
        hdr_js.join(",\n    "),
        all_bodies.join(",\n    "),
        cb_js.join(",\n    "),
        // height 128's body: `ValidBlock` at 129 reads its PARENT's body through `parent_body`,
        // `parent_parses` and `base_fee`, so the tier that makes the tip's entering state DERIVED rather
        // than asserted needs one body more than the tip alone did.
        hex(&bodies[bodies.len() - 3].1),
        hex(&bodies[bodies.len() - 2].1),
        hex(&bodies[bodies.len() - 1].1),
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
        tip_reg_js.expect("block 130 registered a chain"),
        lock_js.expect("block 131 locked into the registered chain"),
        release_js.expect("block 132 released from the funded reserve"),
    );
    // The write path is env-overridable so the regtest produce (depth 3) lands in its own file
    // without touching the mainnet fixture; default = the mainnet chain130_vectors.json.
    let path: std::path::PathBuf = match std::env::var("SPECIE_CHAIN_VECTORS_OUT") {
        Ok(p) => p.into(),
        Err(_) => if smoke() {
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../../formal/kat/chain132_release_vectors.SMOKE.json").into()
        } else {
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../../formal/kat/chain132_release_vectors.json").into()
        },
    };
    std::fs::write(&path, out).expect("the chain fixture must be writable");
    eprintln!("wrote {} ({} headers, tip at height {RELEASE_H}, ring depth {depth})",
              path.display(), hdrs.len());
    eprintln!("  the spendable coin: slot {in_slot}, amount {in_amount}, \
               congestion fee {spend_fee}, security fee {spend_sec_fee}, ceiling {}",
              spend_fee + spend_sec_fee);
}
