//! Conformance known-answer tests for the nullifier indexed Merkle tree (def:nullifierset).
//! Checks that the committed conformance/nullifier_kats.json equals a fresh regeneration, and that
//! replaying the listed nullifier inserts on a seeded tree reproduces every root, low-leaf path and
//! new index in the file. Also checks that a replayed nullifier is rejected with the root unchanged,
//! and that the same nullifier under a different chain id is a distinct key. The C++ checker
//! state-trees/check_nullifier_kats.cpp mirrors the same file, since the splice is easy to get wrong.
use std::fs;

use specie_prover::nullifier_w24::{kat_json, leaf_hash, nf_key, Leaf, Nullifier};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use p3_field::{AbstractField, PrimeField32};

fn hexw(w: &Word12) -> String {
    w.iter().map(|l| format!("{:08x}", l.as_canonical_u32())).collect()
}
fn word_from_hex(s: &str) -> Word12 {
    assert_eq!(s.len(), 96);
    core::array::from_fn(|i| F::from_canonical_u32(u32::from_str_radix(&s[i * 8..i * 8 + 8], 16).unwrap()))
}

#[test]
fn nullifier_kats_match_and_reconstruct() {
    let c = Consts24::frozen();
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/nullifier_kats.json");
    let on_disk = fs::read_to_string(path).expect("read nullifier_kats.json");

    assert_eq!(on_disk, kat_json(&c, &export_spec_version()), "nullifier_kats.json drift — regenerate via gen_conformance");

    let j: serde_json::Value = serde_json::from_str(&on_disk).unwrap();
    assert_eq!(j["genesis_root_is_not_r_genesis"], serde_json::json!(true));
    assert_ne!(j["genesis_root"], j["r_genesis"], "seeded nullifier root must not equal R_genesis");

    let mut t = Nullifier::seeded();
    assert_eq!(hexw(&t.root(&c)), j["genesis_root"].as_str().unwrap());
    assert_eq!(hexw(&leaf_hash(&c, &t.leaves[&0])), j["sentinel_leaf"].as_str().unwrap());

    let chain_id = word_from_hex(j["chain_id"].as_str().unwrap());
    for vec in j["vectors"].as_array().unwrap() {
        let nf = word_from_hex(vec["nf"].as_str().unwrap());
        assert_eq!(hexw(&nf_key(&c, &chain_id, &nf)), vec["v"].as_str().unwrap(), "key mismatch");
        let pre = t.root(&c);
        assert_eq!(hexw(&pre), vec["pre_root"].as_str().unwrap());
        let low_idx = vec["low_leaf"]["index"].as_u64().unwrap();
        let low_leaf = Leaf {
            v: word_from_hex(vec["low_leaf"]["v"].as_str().unwrap()),
            next_index: vec["low_leaf"]["next_index"].as_u64().unwrap(),
            next_value: word_from_hex(vec["low_leaf"]["next_value"].as_str().unwrap()),
        };
        assert_eq!(hexw(&leaf_hash(&c, &t.leaves[&low_idx])), hexw(&leaf_hash(&c, &low_leaf)), "low leaf mismatch");
        let jpath: Vec<Word12> =
            vec["low_leaf_path"].as_array().unwrap().iter().map(|s| word_from_hex(s.as_str().unwrap())).collect();
        assert_eq!(t.path(&c, low_idx).iter().map(hexw).collect::<Vec<_>>(),
                   jpath.iter().map(hexw).collect::<Vec<_>>(), "low-leaf path mismatch");
        let recomputed = Nullifier::root_from_path(&c, low_idx, &leaf_hash(&c, &low_leaf), &jpath);
        assert_eq!(hexw(&recomputed), hexw(&pre), "low-leaf path does not recompute pre_root");

        let ni = t.insert(&c, &chain_id, &nf).expect("valid insert");
        assert_eq!(ni, vec["new_index"].as_u64().unwrap(), "new index mismatch");
        assert_eq!(hexw(&t.root(&c)), vec["post_root"].as_str().unwrap(), "post_root mismatch");
    }

    let before = t.root(&c);
    let rnf = word_from_hex(j["replay"]["nf"].as_str().unwrap());
    assert!(t.insert(&c, &chain_id, &rnf).is_err(), "replay must reject");
    assert_eq!(hexw(&t.root(&c)), hexw(&before), "replay must not change the root");
    assert_eq!(j["replay"]["rejects"], serde_json::json!(true));

    let chain_id_b = word_from_hex(j["chain_id_b"].as_str().unwrap());
    let sep = &j["chain_separation"];
    assert_eq!(hexw(&nf_key(&c, &chain_id_b, &rnf)), sep["v"].as_str().unwrap(), "chain-separated key");
    let sni = t.insert(&c, &chain_id_b, &rnf).expect("chain-separated nf is a distinct key");
    assert_eq!(sni, sep["new_index"].as_u64().unwrap());
    assert_eq!(hexw(&t.root(&c)), sep["post_root"].as_str().unwrap(), "chain_separation post_root");
}

fn export_spec_version() -> String {
    let p = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/VERSION");
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(p).unwrap()).unwrap();
    v["spec_version"].as_str().unwrap().to_string()
}
