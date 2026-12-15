//! Wire-level fuzz tests for the producer-body wire a node deserializes from a peer's block.
//!
//! Raw hostile bytes are fed to the tx_wire deserializers. Invariants, none needing proving:
//!   (1) an attacker-declared u32 count (n_tx, n_releases) never drives an eager allocation;
//!   (2) no random or mutated input makes a deserializer panic;
//!   (3) every accepted body re-serializes to the same bytes, and valid structures round-trip.
//! The corpus is deterministic (seeded generator), so failures reproduce.

use specie_prover::poseidon2::F;
use specie_prover::state_machine::{FLOOR, F_FEE};
use specie_prover::poseidon2_w24::Word12;
use specie_prover::tx_wire::{
    deserialize as deserialize_tx, deserialize_producer_body_with_releases,
    deserialize_producer_body_with_releases_and_witnesses, deserialize_releases,
    serialize_producer_body, serialize_producer_body_full, serialize_producer_body_with_releases, serialize_releases, LockFields,
    RegParams, WireInput, WireOutput, WireRelease, WireReleaseWitness, WireTx, MAX_RELEASE_PROOF_BYTES,
    TX_VERSION, TX_VERSION_V2, TX_VERSION_V3,
};

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn byte(&mut self) -> u8 { self.u64() as u8 }
    fn upto(&mut self, n: usize) -> usize { (self.u64() % n as u64) as usize }
    fn word(&mut self) -> Word12 { core::array::from_fn(|_| F::new(self.u64() as u32)) }
}

#[test]
fn attacker_counts_do_not_preallocate() {
    let mut hostile = u32::MAX.to_le_bytes().to_vec();
    assert!(deserialize_releases(&hostile).is_err(), "n_releases=2^32 with no data must reject (not OOM)");
    hostile.extend_from_slice(&[0u8; 16]);
    assert!(deserialize_releases(&hostile).is_err(), "still rejects, bounded");

    let mut body = 50u64.to_le_bytes().to_vec();
    body.push(0u8);
    body.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(deserialize_producer_body_with_releases(&body).is_none(), "n_tx=2^32 with no txs must reject (not OOM)");

    let mut body2 = 50u64.to_le_bytes().to_vec();
    body2.push(0u8);
    body2.extend_from_slice(&0u32.to_le_bytes());
    body2.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(deserialize_producer_body_with_releases(&body2).is_none(), "n_releases=2^32 in the body must reject (not OOM)");
    eprintln!("WIRE-FUZZ (1): attacker u32 counts (n_tx / n_releases) reject fast — no eager allocation ✓");
}

#[test]
fn hostile_bytes_never_panic_and_accepted_is_canonical() {
    let mut r = Rng(0xB0D9_C0DE_1234_5678);
    let seed = serialize_producer_body_with_releases(
        &[(50, r.word())],
        &[],
        &[WireRelease { chain_id: r.word(), net: 40_000, dest: r.word(), nf: r.word(), idx: 0 }],
    );

    let iters = 20_000;
    for it in 0..iters {
        let bytes: Vec<u8> = match it % 4 {
            0 => (0..r.upto(300)).map(|_| r.byte()).collect(),
            1 => { let mut b = seed.clone(); if !b.is_empty() { let i = r.upto(b.len()); b[i] ^= 1 << (r.upto(8)); } b }
            2 => { let mut b = seed.clone(); let i = r.upto(b.len() + 1); b.truncate(i); b }
            _ => { let mut b = seed.clone(); let i = r.upto(b.len() + 1); b.insert(i.min(b.len()), r.byte()); b }
        };
        let parsed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| deserialize_producer_body_with_releases(&bytes)))
            .unwrap_or_else(|_| panic!("PANIC in deserialize_producer_body_with_releases on iter {it}: {bytes:02x?}"));
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| deserialize_releases(&bytes)))
            .unwrap_or_else(|_| panic!("PANIC in deserialize_releases on iter {it}"));
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| specie_prover::tx_wire::deserialize(&bytes)))
            .unwrap_or_else(|_| panic!("PANIC in tx_wire::deserialize on iter {it}"));

        if let Some((emission, coinbase, txs, releases)) = parsed {
            let sum: u128 = coinbase.iter().map(|(a, _)| *a as u128).sum();
            assert_eq!(emission as u128, sum, "iter {it}: emission != Σ coinbase (should be rejected at parse)");
            let c1 = serialize_producer_body_with_releases(&coinbase, &txs, &releases);
            let (e2, cb2, tx2, rl2) = deserialize_producer_body_with_releases(&c1)
                .unwrap_or_else(|| panic!("iter {it}: the canonical serialization did NOT re-parse"));
            let c2 = serialize_producer_body_with_releases(&cb2, &tx2, &rl2);
            assert_eq!(c1, c2, "iter {it}: serialize∘parse is not idempotent (non-canonical VALUE survived)");
            let _ = (e2, releases);
        }
    }
    eprintln!("WIRE-FUZZ (2)+(3): {iters} hostile inputs — no panic; every accepted body re-serialized identically ✓");
}

fn gen_tx(r: &mut Rng, version: u8) -> WireTx {
    let n_in = 1 + r.upto(3);
    let mkin = |r: &mut Rng| WireInput { amount: (r.u64() % 1_000_000) + 1, owner: r.word(), salt: r.word(), idx: 0, sig: (0..r.upto(20)).map(|_| r.byte()).collect() };
    let inputs: Vec<WireInput> = (0..n_in).map(|_| mkin(r)).collect();
    let mkout = |r: &mut Rng| WireOutput { amount: (r.u64() % 1_000_000) + 1, owner: r.word(), salt: r.word(), idx: 0 };
    let fee = r.u64() % 100_000;
    let expiry = (r.u64() % 100_000) + 1;
    match version {
        TX_VERSION_V2 => WireTx::bridge_lock(fee, expiry, inputs, vec![mkout(r)],
            LockFields { chain_id: r.word(), a_lock: (r.u64() % 1_000_000) + F_FEE + FLOOR, mint_selector: r.u64() as u32 % 0x7f00_0001, dest: r.word(), nonce: r.word() }),
        TX_VERSION_V3 => WireTx::bridge_register(fee, expiry, inputs, (0..1).map(|_| mkout(r)).collect(),
            RegParams { burn_contract: r.word(),
                anchor_genesis: r.word(), recovery_rule: r.word(), release_vk_commit: r.word(),
                envelope_version: 1, staleness_window: (r.u64() % 1000) as u32 }),
        _ => WireTx { version: TX_VERSION, fee_max: fee, expiry_height: expiry, inputs,
            outputs: (1..=r.upto(3) + 1).map(|_| mkout(r)).collect(), lock: None, reg_params: None },
    }
}

#[test]
fn tx_codec_canonical_and_panic_free() {
    let mut r = Rng(0x7C0D_EC12_3456_789A);
    for _ in 0..3_000 {
        let v = [TX_VERSION, TX_VERSION_V2, TX_VERSION_V3][r.upto(3)];
        let tx = gen_tx(&mut r, v);
        let bytes = tx.serialize();
        let back = deserialize_tx(&bytes).expect("a valid tx must deserialize");
        assert_eq!(back.serialize(), bytes, "tx v{v} not idempotent");
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(deserialize_tx(&trailing).is_err(), "tx v{v}: a trailing byte MUST be rejected (exact encoding)");
    }
    let seed = gen_tx(&mut Rng(0xABCD), TX_VERSION_V3).serialize();
    for it in 0..20_000 {
        let bytes: Vec<u8> = match it % 4 {
            0 => (0..r.upto(400)).map(|_| r.byte()).collect(),
            1 => { let mut b = seed.clone(); if !b.is_empty() { let i = r.upto(b.len()); b[i] ^= 1 << r.upto(8); } b }
            2 => { let mut b = seed.clone(); b.truncate(r.upto(b.len() + 1)); b }
            _ => { let mut b = seed.clone(); let i = r.upto(b.len() + 1); b.insert(i.min(b.len()), r.byte()); b }
        };
        let parsed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| deserialize_tx(&bytes)))
            .unwrap_or_else(|_| panic!("PANIC in tx deserialize on iter {it}: {bytes:02x?}"));
        if let Ok(tx) = parsed {
            let s1 = tx.serialize();
            let s2 = deserialize_tx(&s1).expect("canonical tx re-parses").serialize();
            assert_eq!(s1, s2, "iter {it}: tx codec not idempotent (non-canonical acceptance)");
        }
    }
    eprintln!("WIRE-FUZZ: tx codec (v1/v2/v3) canonical + panic-free over 23k inputs ✓");
}

#[test]
fn release_section_roundtrips_and_rejects_trailing() {
    let k = specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize;
    let mut r = Rng(0x5EED_1234_ABCD_0001);
    for _ in 0..2_000 {
        let n = r.upto(6);
        let rels: Vec<WireRelease> = (0..n).map(|_| WireRelease {
            chain_id: r.word(), net: r.u64() % (u32::MAX as u64 + 1), dest: r.word(), nf: r.word(), idx: (r.u64() % (1u64 << 30)) as u32,
        }).collect();
        let bytes = serialize_releases(&rels);
        if rels.len() > k {
            assert_eq!(deserialize_releases(&bytes), Err(specie_prover::tx_wire::TxError::TooManyReleases),
                "n_releases > K must reject at parse");
            continue;
        }
        assert_eq!(deserialize_releases(&bytes).unwrap(), rels, "release round-trip");
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(deserialize_releases(&trailing).is_err(), "a trailing byte MUST be rejected (exact encoding)");
    }
    eprintln!("WIRE-FUZZ (3): release section round-trips (n<=K) + rejects trailing + rejects n>K ✓");
}

#[test]
fn release_witness_section_roundtrips_and_is_bounded() {
    let cb = (50, Word12::default());
    let rel = WireRelease { chain_id: Word12::default(), net: 25_000, dest: Word12::default(), nf: Word12::default(), idx: 0 };
    let w = WireReleaseWitness {
        proof_bytes: (0..333u32).map(|i| i as u8).collect(),
        vk_bytes: (0..77u32).map(|i| (i * 7) as u8).collect(),
        param_words: core::array::from_fn(|k| core::array::from_fn(|i| F::new((k * 12 + i) as u32))),
    };

    let body = serialize_producer_body_full(&[cb], &[], &[rel.clone()], &[w.clone()]);
    let (_e, _cb, _tx, rels, ws) = deserialize_producer_body_with_releases_and_witnesses(&body).expect("full body parses");
    assert_eq!(rels, vec![rel.clone()], "release effect round-trips");
    assert_eq!(ws, vec![w.clone()], "release witness (proof/vk/params) round-trips byte-for-byte");

    let body_no_w = serialize_producer_body_with_releases(&[cb], &[], &[rel.clone()]);
    assert!(deserialize_producer_body_with_releases_and_witnesses(&body_no_w).is_none(),
        "releases=[r] with no witness section (n_wit=0 != n_rel=1) MUST reject");
    assert!(deserialize_producer_body_with_releases(&body).is_some(), "the effect-only deser accepts a canonical 1:1 body");

    let mut hostile = serialize_producer_body_with_releases(&[cb], &[], &[rel]);
    hostile.extend_from_slice(&1u32.to_le_bytes());
    hostile.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(deserialize_producer_body_with_releases_and_witnesses(&hostile).is_none(), "an over-long proof_len with no data MUST reject (bounded, not OOM)");
    assert!(MAX_RELEASE_PROOF_BYTES < u32::MAX as usize, "the cap is a real bound below u32::MAX");

    let canon = serialize_producer_body(&[cb], &[]);
    assert_eq!(serialize_producer_body_full(&[cb], &[], &[], &[]), canon,
        "empty full body must be byte-identical to the release-free canonical body (no explicit-empty sections)");
    assert_eq!(serialize_producer_body_with_releases(&[cb], &[], &[]), canon,
        "empty releases must not emit a section");
    let mut degen_r = canon.clone(); degen_r.extend_from_slice(&0u32.to_le_bytes());
    assert!(deserialize_producer_body_with_releases_and_witnesses(&degen_r).is_none(),
        "an explicit n_releases=0 section MUST be rejected (else 3 hashes for one block)");
    let mut degen_w = serialize_producer_body_with_releases(&[cb], &[], &[rel.clone()]);
    degen_w.extend_from_slice(&0u32.to_le_bytes());
    assert!(deserialize_producer_body_with_releases_and_witnesses(&degen_w).is_none(),
        "an explicit n_witnesses=0 section MUST be rejected (malleability)");
    let wit_no_rel = serialize_producer_body_full(&[cb], &[], &[], &[w.clone()]);
    assert!(deserialize_producer_body_with_releases_and_witnesses(&wit_no_rel).is_none(),
        "witnesses=[w] with no release MUST reject (n_wit=1 != n_rel=0)");
    eprintln!("WIRE-FUZZ (4): release-witness section round-trips + 1:1 (n_wit==n_rel) + bounded + CANONICAL (degenerate/empty sections rejected) ✓");
}
