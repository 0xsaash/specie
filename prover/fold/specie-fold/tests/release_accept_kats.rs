//! Consumer of `node/test/fixtures/release_accept.json`, the pinned vectors for the node gate
//! `specie_accept_batch_release_stateless`. The node is the primary consumer; this test keeps the
//! vectors from drifting into a self-consistent but wrong state.
//!   Structural arm (any FRI): schema, codes, word sizes and batch counts; every code is in the
//!   export's range; the `malformed` row's proof is truncated; below-floor net is under FLOOR;
//!   the amount rows break their limits. Two accepted rows cover b_cnt=1 and b_cnt=3.
//!   Reproduction arm (needs SPECIE_FOLD_PROD=1): rebuilds each row and checks that
//!   `accept_batch_release_stateless` returns the pinned code. The pinned proofs are prod-FRI.

use serde_json::Value;

fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0, "odd-length hex");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect()
}

fn kat() -> Value {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../node/test/fixtures/release_accept.json");
    serde_json::from_str(&std::fs::read_to_string(path).expect("read node/test/fixtures/release_accept.json"))
        .expect("parse release_accept.json")
}

#[test]
fn release_accept_kats_wellformed() {
    let js = kat();
    let vecs = js["vectors"].as_array().expect("vectors");
    assert!(
        vecs.len() == 9 || vecs.len() == 11,
        "expect 9 base rows or 11 rows (with padded_proof + non_canonical_proof_field), got {}",
        vecs.len()
    );
    let floor = js["floor"].as_u64().expect("floor");
    let by = |n: &str| vecs.iter().find(|v| v["name"] == n).unwrap_or_else(|| panic!("missing row {n}"));

    for v in vecs {
        let name = v["name"].as_str().unwrap();
        let code = v["expected_code"].as_u64().unwrap();
        assert!(
            matches!(code, 0 | 1 | 3 | 4 | 5 | 6 | 7 | 9),
            "row {name}: code {code} outside the export range"
        );
        let b_cnt = v["b_cnt"].as_u64().unwrap() as usize;
        assert!((1..=specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize).contains(&b_cnt));
        assert_eq!(
            unhex(v["releases_bytes"].as_str().unwrap()).len(),
            4 + b_cnt * 156,
            "row {name}: releases_bytes length"
        );
        for k in ["chain_id", "dest", "nf", "reg_vk_commit", "reg_burn_contract", "reg_anchor"] {
            assert_eq!(unhex(v[k].as_str().unwrap()).len(), 48, "row {name}: {k} must be 48 B");
        }
        assert_eq!(
            unhex(v["param_words"].as_str().unwrap()).len(),
            specie_prover::tx_wire::pw::COUNT * 48,
            "row {name}: param_words must be 5 x 48 B"
        );
        assert!(!v["proof_bytes"].as_str().unwrap().is_empty());
        assert!(!v["vk_bytes"].as_str().unwrap().is_empty());
    }

    let mut codes: Vec<u64> = vecs.iter().map(|v| v["expected_code"].as_u64().unwrap()).collect();
    codes.sort_unstable();
    let expected_codes = if vecs.len() == 11 {
        vec![0, 0, 1, 1, 1, 3, 4, 5, 6, 7, 9]
    } else {
        vec![0, 0, 1, 3, 4, 5, 6, 7, 9]
    };
    assert_eq!(codes, expected_codes);
    if vecs.len() == 11 {
        let fold_len = unhex(by("foldable")["proof_bytes"].as_str().unwrap()).len();
        assert_eq!(unhex(by("padded_proof")["proof_bytes"].as_str().unwrap()).len(), fold_len + 1);
        let nc = unhex(by("non_canonical_proof_field")["proof_bytes"].as_str().unwrap());
        let limb = u32::from_le_bytes(nc[0..4].try_into().unwrap());
        assert!(limb >= specie_prover::tx_wire::P, "non_canonical_proof_field limb must be >= P");
    }

    assert_eq!(by("foldable_multi_b3")["b_cnt"].as_u64().unwrap(), 3);
    let low_h = by("below_floor")["height"].as_u64().unwrap();
    let low_gross = by("below_floor")["gross"].as_u64().unwrap();
    assert!(low_gross - specie_prover::state_machine::release_fee(low_h, low_gross) < floor);
    assert!(by("foldable")["gross"].as_u64().unwrap() >= floor);
    assert!(
        unhex(by("malformed")["proof_bytes"].as_str().unwrap()).len()
            < unhex(by("foldable")["proof_bytes"].as_str().unwrap()).len()
    );
    assert!(by("amount_range")["gross"].as_u64().unwrap() > u32::MAX as u64);
    assert!(by("amount_limit_exceeded")["gross"].as_u64().unwrap() > specie_prover::state_machine::MAX_RELEASE_AMOUNT);
    assert!(by("foldable")["gross"].as_u64().unwrap() <= specie_prover::state_machine::MAX_RELEASE_AMOUNT);
    assert!(js["prod_fri"].as_bool().expect("prod_fri"));
}

#[test]
fn release_accept_kats_reproduce_prod() {
    if std::env::var("SPECIE_FOLD_PROD").is_err() {
        eprintln!("SKIP release_accept_kats_reproduce_prod: needs SPECIE_FOLD_PROD=1");
        return;
    }
    use specie_fold::pipeline::canonical_batch_burn_common;
    use specie_fold::screen::accept_batch_release_stateless;
    use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
    use specie_prover::signing_domain::Network;
    use specie_prover::tx_wire::{word_from_bytes_checked_12, WireBatchWitness, WireReleaseGross};

    let c = Consts24::frozen();
    let common = canonical_batch_burn_common();
    let word = |s: &str| -> Word12 {
        let a: [u8; 48] = unhex(s).try_into().expect("48-byte word");
        word_from_bytes_checked_12(&a).expect("canonical word")
    };
    let js = kat();
    for v in js["vectors"].as_array().unwrap() {
        let name = v["name"].as_str().unwrap();
        let height = v["height"].as_u64().unwrap();
        let pw_bytes = unhex(v["param_words"].as_str().unwrap());
        let mut params = [ZERO12; specie_prover::tx_wire::pw::COUNT];
        for (i, p) in params.iter_mut().enumerate() {
            let a: [u8; 48] = pw_bytes[i * 48..(i + 1) * 48].try_into().unwrap();
            *p = word_from_bytes_checked_12(&a).expect("canonical param word");
        }
        let rb = unhex(v["releases_bytes"].as_str().unwrap());
        let n_rel = u32::from_le_bytes(rb[0..4].try_into().unwrap()) as usize;
        let mut rels = Vec::with_capacity(n_rel);
        for k in 0..n_rel {
            let off = 4 + k * 156;
            rels.push(WireReleaseGross {
                chain_id: word_from_bytes_checked_12(rb[off..off + 48].try_into().unwrap()).unwrap(),
                gross: u64::from_le_bytes(rb[off + 48..off + 56].try_into().unwrap()),
                dest: word_from_bytes_checked_12(rb[off + 56..off + 104].try_into().unwrap()).unwrap(),
                nf: word_from_bytes_checked_12(rb[off + 104..off + 152].try_into().unwrap()).unwrap(),
                idx: u32::from_le_bytes(rb[off + 152..off + 156].try_into().unwrap()),
            });
        }
        let wit = WireBatchWitness {
            b_cnt: n_rel as u32,
            proof_bytes: unhex(v["proof_bytes"].as_str().unwrap()),
            vk_bytes: unhex(v["vk_bytes"].as_str().unwrap()),
            param_words: params,
        };
        let got = accept_batch_release_stateless(
            &c,
            &common,
            Network::Regtest,
            height,
            &rels,
            &wit,
            &word(v["reg_vk_commit"].as_str().unwrap()),
            &word(v["reg_burn_contract"].as_str().unwrap()),
            &word(v["reg_anchor"].as_str().unwrap()),
        )
        .code() as u64;
        let want = v["expected_code"].as_u64().unwrap();
        assert_eq!(got, want, "row {name}: accept_batch_release_stateless returned {got}, pinned {want}");
    }
}
