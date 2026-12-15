//! Exports the production-decoded fields of every `tx_kats.json` vector for the Lean `dig` harness.
//!
//! The decode is `tx_wire::deserialize` itself, so no second hand-written decoder exists. `dig`
//! ignores input and output `idx`, signatures, the last output's amount and a v3's `reg_params`,
//! so a misdecode of those would go unnoticed; this file only re-emits what production decoded.
//! The test also checks that each vector round-trips to the same bytes.
//!
//! Derived words (`LockFields::mint_commitment`, `RegParams::param_words`) are exported so Lean can
//! recompute and compare them. Production's `dig` is also checked against each vector's `txid`,
//! which confirms the limb convention (12 limbs, 8 big-endian hex digits each).

use std::fs;

use serde_json::Value;

use p3_field::PrimeField32;

use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_wire::{self, deserialize, dig};

fn conf(name: &str) -> String {
    fs::read_to_string(format!("{}/../../conformance/{}", env!("CARGO_MANIFEST_DIR"), name)).unwrap()
}

fn word_hex12(w: &Word12) -> String {
    w.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect()
}

fn limbs(w: &Word12) -> Vec<u32> { w.iter().map(|f| f.as_canonical_u32()).collect() }

fn json_limbs(w: &Word12) -> String {
    format!("[{}]", limbs(w).iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
}

#[test]
fn export_lean_dig_fields() {
    let c = Consts24::frozen();
    let v: Value = serde_json::from_str(&conf("tx_kats.json")).unwrap();
    let vectors = v["vectors"].as_array().unwrap();
    assert!(!vectors.is_empty(), "no vectors to export");

    let mut out = format!(
        "{{\n  \"dom_digest\": {},\n  \"dom_bridge_mint\": {},\n  \"dom_chain_id\": {},\n  \"vectors\": [\n",
        specie_prover::digest_w24::DOM_DIGEST,
        specie_prover::hash::DOM_BRIDGE_MINT,
        specie_prover::bridge_register::DOM_CHAIN_ID);

    for (vi, vec_entry) in vectors.iter().enumerate() {
        let name = vec_entry["name"].as_str().unwrap();
        let ser_hex = vec_entry["serialized_hex"].as_str().unwrap();
        let kat_txid = vec_entry["txid"].as_str().unwrap();

        let bytes = hex::decode(ser_hex).expect("serialized_hex is hex");

        let tx = deserialize(&bytes).unwrap_or_else(|e| panic!("vector {name}: production decode failed: {e:?}"));

        assert_eq!(tx_wire::hex(&tx.serialize()), ser_hex, "vector {name}: re-serialize must reproduce the bytes");

        let prod = dig(&c, &tx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap_or_else(|e| panic!("vector {name}: production dig failed: {e:?}"));
        assert_eq!(word_hex12(&prod).to_lowercase(), kat_txid.to_lowercase(), "vector {name}: production dig vs KAT txid");

        let mut entry = String::new();
        entry.push_str(&format!("    {{\n      \"name\": \"{name}\",\n      \"version\": {},\n", tx.version));
        entry.push_str(&format!("      \"fee_max\": {},\n      \"expiry_height\": {},\n", tx.fee_max, tx.expiry_height));
        entry.push_str(&format!("      \"txid_limbs\": {},\n", json_limbs(&prod)));

        entry.push_str("      \"inputs\": [\n");
        for (i, inp) in tx.inputs.iter().enumerate() {
            entry.push_str(&format!(
                "        {{ \"amount\": {}, \"owner\": {}, \"salt\": {}, \"idx\": {}, \"sig_len\": {} }}{}\n",
                inp.amount, json_limbs(&inp.owner), json_limbs(&inp.salt), inp.idx, inp.sig.len(),
                if i + 1 == tx.inputs.len() { "" } else { "," }));
        }
        entry.push_str("      ],\n      \"outputs\": [\n");
        for (i, o) in tx.outputs.iter().enumerate() {
            entry.push_str(&format!(
                "        {{ \"amount\": {}, \"owner\": {}, \"salt\": {}, \"idx\": {} }}{}\n",
                o.amount, json_limbs(&o.owner), json_limbs(&o.salt), o.idx,
                if i + 1 == tx.outputs.len() { "" } else { "," }));
        }
        entry.push_str("      ],\n");

        match &tx.lock {
            Some(l) => {
                let mc = l.mint_commitment(&c);
                entry.push_str(&format!(
                    "      \"lock\": {{ \"a_lock\": {}, \"mint_selector\": {}, \"chain_id\": {}, \"dest\": {}, \"nonce\": {}, \"mint_commitment\": {} }},\n",
                    l.a_lock, l.mint_selector, json_limbs(&l.chain_id), json_limbs(&l.dest), json_limbs(&l.nonce), json_limbs(&mc)));
            }
            None => entry.push_str("      \"lock\": null,\n"),
        }

        match &tx.reg_params {
            Some(p) => {
                let pw = p.param_words();
                assert_eq!(
                    pw.len(), specie_prover::tx_wire::pw::COUNT,
                    "vector {name}: enc(params) arity must match pw::COUNT — the Lean RegParams has one \
                     field per Word"
                );
                let cid = specie_prover::bridge_register::chain_id_12(&c, &pw);
                entry.push_str("      \"reg\": { \"param_words\": [");
                entry.push_str(&pw.iter().map(json_limbs).collect::<Vec<_>>().join(","));
                entry.push_str(&format!("], \"chain_id\": {} }}\n", json_limbs(&cid)));
            }
            None => entry.push_str("      \"reg\": null\n"),
        }

        entry.push_str(&format!("    }}{}\n", if vi + 1 == vectors.len() { "" } else { "," }));
        out.push_str(&entry);
    }
    out.push_str("  ],\n");

    let opening = specie_prover::tx_wire::LockFields {
        chain_id: tx_wire::wd(0x33),
        a_lock: 31_337,
        mint_selector: 2_130_706_432,
        dest: tx_wire::wd(0x44),
        nonce: tx_wire::wd(0x55),
    };
    let mc2 = opening.mint_commitment(&c);
    let params2 = specie_prover::tx_wire::RegParams {
        burn_contract: tx_wire::wd(0x63),
        anchor_genesis: tx_wire::wd(0x64),
        recovery_rule: tx_wire::wd(0x65),
        release_vk_commit: tx_wire::wd(0x66),
        envelope_version: specie_prover::bridge_verify::ENVELOPE_VERSION_V1,
        staleness_window: 4095,
    };
    let pw2 = params2.param_words();
    assert_eq!(pw2.len(), specie_prover::tx_wire::pw::COUNT, "enc(params) arity must match pw::COUNT");
    let cid2 = specie_prover::bridge_register::chain_id_12(&c, &pw2);
    let wl = tx_wire::worked_example_bridge_lock().lock.unwrap();
    assert_ne!(mc2, wl.mint_commitment(&c), "the second opening reproduces the first's mint commitment");
    let wr = tx_wire::worked_example_bridge_register().reg_params.unwrap();
    assert_ne!(cid2, specie_prover::bridge_register::chain_id_12(&c, &wr.param_words()),
               "the second parameter set reproduces the first's chain id");
    assert_ne!(opening.mint_selector, wl.mint_selector, "the second opening must exercise a different mint selector");
    assert_ne!(params2.recovery_rule, wr.recovery_rule, "the second params must exercise a recovery rule");
    out.push_str(&format!(
        "  \"extra_bridge\": {{\n    \"opening\": {{ \"chain_id\": {}, \"mint_selector\": {}, \"dest\": {}, \"nonce\": {}, \"a_lock\": {}, \"mint_commitment\": {} }},\n    \"reg\": {{ \"param_words\": [{}], \"chain_id\": {} }}\n  }}\n}}\n",
        json_limbs(&opening.chain_id), opening.mint_selector, json_limbs(&opening.dest),
        json_limbs(&opening.nonce), opening.a_lock, json_limbs(&mc2),
        pw2.iter().map(json_limbs).collect::<Vec<_>>().join(","), json_limbs(&cid2)));

    let dest = format!("{}/../../formal/kat/tx_fields.json", env!("CARGO_MANIFEST_DIR"));
    fs::create_dir_all(format!("{}/../../formal/kat", env!("CARGO_MANIFEST_DIR"))).unwrap();
    fs::write(&dest, &out).unwrap();
    eprintln!("exported {} vectors to {dest}", vectors.len());
}
