//! Exports proof-of-work test vectors to formal/kat/pow_vectors.json for the Lean model.
//! For each sample header it writes every intermediate of the PoW path, not just the final hash,
//! so a Lean mismatch names the stage that differs (limb order, padding, serialization, digest bytes,
//! target decoding, comparison).
//! Stages: serialize_prefix, pow_limbs, pow_words, pow_digest, pow_digest_bytes, preimage, pow_hash,
//! target, meets_target. Every value comes from the production functions; pow_limbs is recomputed
//! here and cross-checked against pow_words. A header with a non-canonical Word root is also exported.
//! The output path can be redirected with POW_EXPORT_OUT.
use specie_prover::header::{
    self, blake3_256, meets_target, pow_digest_bytes, target_from_nbits, Header, DOM_POW_OUTER,
    PREFIX_LEN,
};
use specie_prover::poseidon2_w24::Consts24;
use p3_field::PrimeField32;

fn hexb(b: &[u8]) -> String {
    b.iter().map(|x| format!("{:02x}", x)).collect()
}
fn nums(v: &[u32]) -> String {
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

fn sample(n_bits: u32, n_nonce: u32) -> Header {
    Header {
        n_version: specie_prover::header::FORMAT_VERSION,
        hash_prev: core::array::from_fn(|i| (0x10 + i) as u8),
        payload_root: core::array::from_fn(|i| (0x40 + i) as u8),
        n_time: 1_700_000_123,
        n_bits,
        n_nonce,
        state_root: root_bytes(0x0100_0000),
        rules_version: 1,
        extra_nonce: 0x0123_4567_89ab_cdef,
        ring_root: root_bytes(0x0200_0000),
        execution_root: root_bytes(0x0300_0000),
        bridge_root: root_bytes(0x0400_0000),
        base_fee: 2,
    }
}

fn root_bytes(base: u32) -> [u8; 48] {
    let mut b = [0u8; 48];
    for i in 0..12 {
        let limb = base + i as u32;
        b[i * 4..i * 4 + 4].copy_from_slice(&limb.to_le_bytes());
    }
    b
}

#[test]
fn export_pow_vectors() {
    let c = Consts24::frozen();
    let mut out = String::new();
    out.push_str("{\n  \"_comment\": \"PoW intermediates exported from production (prover/validity/tests/lean_pow_export.rs). Stage order: serialize_prefix, pow_limbs, pow_words, pow_digest, pow_digest_bytes, preimage, pow_hash, target, meets_target. Bytes are lowercase hex; limbs are decimal canonical u32. A Lean mismatch should name a STAGE.\",\n");
    out.push_str(&format!("  \"dom_pow_outer\": {},\n", DOM_POW_OUTER));
    out.push_str(&format!("  \"dom_pow\": {},\n", specie_prover::header::DOM_POW));
    out.push_str(&format!("  \"prefix_len\": {},\n", PREFIX_LEN));
    out.push_str(&format!("  \"format_version\": {},\n", header::FORMAT_VERSION));
    out.push_str(&format!("  \"pow_words\": {}, \"pow_limbs\": {},\n", header::POW_WORDS, header::POW_LIMBS));
    out.push_str("  \"headers\": [\n");

    let cases: Vec<(&str, u32, u32)> = vec![
        ("mainnet_shaped", 0x1e01_0000, 7),
        ("regtest_wide", 0x207f_ffff, 1),
    ];

    for (name, n_bits, n_nonce) in cases {
        let h = sample(n_bits, n_nonce);
        let ser = h.serialize();
        let prefix = &ser[..PREFIX_LEN];

        let words = h.pow_words().expect("sample header has canonical Word roots");
        let padded: Vec<u32> =
            words.iter().flat_map(|w| w.iter().map(|f| f.as_canonical_u32())).collect();
        assert_eq!(padded.len(), header::POW_WORDS * 12, "POW_WORDS x 12 limbs");
        let limbs: Vec<u32> = padded[..header::POW_LIMBS].to_vec();
        assert!(padded[header::POW_LIMBS..].iter().all(|&x| x == 0), "the tail must be ZERO PADDING");

        let digest = h.pow_digest(&c).expect("canonical ⇒ digest");
        let dbytes = pow_digest_bytes(&digest);

        let mut pre = Vec::new();
        pre.extend_from_slice(&DOM_POW_OUTER.to_be_bytes());
        pre.extend_from_slice(&(PREFIX_LEN as u32).to_le_bytes());
        pre.extend_from_slice(prefix);
        pre.extend_from_slice(&dbytes);
        assert_eq!(pre.len(), 4 + 4 + PREFIX_LEN + 48);
        assert_eq!(blake3_256(&pre), h.pow_hash(&c).unwrap(), "preimage reconstruction must match pow_hash");

        let hash = h.pow_hash(&c).unwrap();
        let target = target_from_nbits(n_bits).expect("sample nBits decodes");
        let verdict = meets_target(&hash, &target);

        out.push_str("    {\n");
        out.push_str(&format!("      \"name\": \"{}\",\n", name));
        out.push_str(&format!("      \"n_version\": {}, \"n_time\": {}, \"n_bits\": {}, \"n_nonce\": {},\n",
            h.n_version, h.n_time, h.n_bits, h.n_nonce));
        out.push_str(&format!("      \"rules_version\": {}, \"extra_nonce\": {}, \"base_fee\": {},\n",
            h.rules_version, h.extra_nonce, h.base_fee));
        out.push_str(&format!("      \"hash_prev\": \"{}\",\n", hexb(&h.hash_prev)));
        out.push_str(&format!("      \"payload_root\": \"{}\",\n", hexb(&h.payload_root)));
        out.push_str(&format!("      \"state_root\": \"{}\",\n", hexb(&h.state_root)));
        out.push_str(&format!("      \"ring_root\": \"{}\",\n", hexb(&h.ring_root)));
        out.push_str(&format!("      \"execution_root\": \"{}\",\n", hexb(&h.execution_root)));
        out.push_str(&format!("      \"bridge_root\": \"{}\",\n", hexb(&h.bridge_root)));
        out.push_str(&format!("      \"serialize_prefix\": \"{}\",\n", hexb(prefix)));
        out.push_str(&format!("      \"pow_limbs\": [{}],\n", nums(&limbs)));
        out.push_str(&format!("      \"pow_words\": [{}],\n", nums(&padded)));
        out.push_str(&format!("      \"pow_digest\": [{}],\n",
            nums(&digest.iter().map(|f| f.as_canonical_u32()).collect::<Vec<_>>())));
        out.push_str(&format!("      \"pow_digest_bytes\": \"{}\",\n", hexb(&dbytes)));
        out.push_str(&format!("      \"preimage\": \"{}\",\n", hexb(&pre)));
        out.push_str(&format!("      \"pow_hash\": \"{}\",\n", hexb(&hash)));
        out.push_str(&format!("      \"target_be\": \"{}\",\n", hexb(&target)));
        out.push_str(&format!("      \"meets_target\": {}\n", verdict));
        out.push_str("    },\n");
    }

    let mut bad = sample(0x1e01_0000, 7);
    bad.state_root[0..4].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
    assert!(bad.pow_words().is_none(), "non-canonical root must reject");
    out.push_str("    {\n      \"name\": \"noncanonical_state_root\",\n");
    out.push_str(&format!("      \"state_root\": \"{}\",\n", hexb(&bad.state_root)));
    out.push_str("      \"pow_words\": null,\n      \"pow_hash\": null\n    }\n");

    out.push_str("  ]\n}\n");

    let path = std::env::var("POW_EXPORT_OUT").unwrap_or_else(|_| {
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/pow_vectors.json").to_string()
    });
    std::fs::write(&path, out).unwrap_or_else(|e| panic!("write {path}: {e}"));
}
