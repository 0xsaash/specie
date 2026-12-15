//! Conformance-export tests for the prover crate.
//! The crate consumes the versioned export in `conformance/` (the same files the node vendors)
//! and re-verifies each vector against the reference implementation: headers, payload roots,
//! difficulty, signatures, wallet KDF and recovery, reject registry, execution root, journal,
//! occupancy, history accumulator, fee model, and boundary cases.
//! Drift between the export and the implementation is caught here; drift between the export and
//! the spec table is caught by the CI regenerate-and-diff. The export is produced by
//! `cargo run --bin gen_conformance`.

use std::fs;

use p3_field::PrimeField32;
use serde_json::Value;
use sha2::{Digest, Sha256};

use specie_prover::header::{self, payload_root, Header, HEADER_LEN};
use specie_prover::state_machine::{
    EMISSION_INITIAL, F_FEE, FLOOR, HALVING_INTERVAL, MAX_INPUTS, MAX_OUTPUTS,
};
use specie_prover::poseidon2::Consts;

fn fixture(name: &str) -> String {
    let p = format!("{}/../../node/test/fixtures/{}", env!("CARGO_MANIFEST_DIR"), name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {p}: {e}"))
}

fn conf(name: &str) -> String {
    let p = format!("{}/../../conformance/{}", env!("CARGO_MANIFEST_DIR"), name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {p}: {e}"))
}

// spec: def:pow
#[test]
fn v3_conformance_header_kats() {
    let v: Value = serde_json::from_str(&conf("header_kats.json")).unwrap();
    let vectors = v["vectors"].as_array().unwrap();
    assert!(vectors.len() >= 4, "spec requires >= 4 header vectors");
    let mut rejects = 0usize;
    let mut non_genesis = 0usize;
    for vec in vectors {
        let name = vec["name"].as_str().unwrap();
        let expect = vec["expect"].as_str().unwrap_or("ok");
        let bytes = hex::decode(vec["header_hex"].as_str().unwrap()).unwrap();
        assert_eq!(bytes.len(), HEADER_LEN, "{name}: header is HEADER_LEN bytes");
        let arr: [u8; HEADER_LEN] = bytes.clone().try_into().unwrap();
        let h = Header::deserialize(&arr);
        assert_eq!(h.serialize().to_vec(), bytes, "{name}: serialize is a round-trip");
        let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
        if expect == "reject_noncanonical" {
            rejects += 1;
            assert!(h.pow_words().is_none(), "{name}: pow_words must return None (limb >= p)");
            assert!(h.pow_digest(&c24).is_none(), "{name}: pow_digest must return None");
            assert!(h.pow_hash(&c24).is_none(), "{name}: pow_hash must return None");
            assert_eq!(vec["identifier"].as_str().unwrap(), "NONE", "{name}: a rejected header has no identifier");
            assert_eq!(vec["pow_digest"].as_str().unwrap(), "NONE", "{name}: a rejected header has no pow_digest");
            continue;
        }
        assert_eq!(expect, "ok", "{name}: unknown expect tag '{expect}'");
        if h.hash_prev != [0; 32] && h.n_nonce != 0 {
            non_genesis += 1;
        }
        assert_eq!(header::hex(&h.id()), vec["identifier"].as_str().unwrap(), "{name}: identifier");
        let pd = header::pow_digest_bytes(&h.pow_digest(&c24).expect("canonical Word-root limbs"));
        assert_eq!(header::hex(&pd), vec["pow_digest"].as_str().unwrap(), "{name}: pow_digest (def:powdigest)");
        assert_eq!(h.pow_hash(&c24).unwrap(), h.id(), "{name}: identifier = combiner pow_hash (def:pow)");
        let mut s = Sha256::new();
        s.update(h.prefix());
        let ph: [u8; 32] = s.finalize().into();
        assert_eq!(header::hex(&ph), vec["prefix_sha256"].as_str().unwrap(), "{name}: prefix [0,PREFIX_LEN) serialization cross-check");
        let t = header::target_from_nbits(h.n_bits).expect("nBits decodes");
        assert_eq!(header::hex(&t), vec["decoded_target"].as_str().unwrap(), "{name}: decoded target");
        assert_eq!(header::nbits_from_target(&t), h.n_bits, "{name}: nBits round-trips (GetCompact∘SetCompact)");
    }
    assert!(rejects >= 1, "the export must carry at least one reject_noncanonical vector (gap 2)");
    assert!(non_genesis >= 1, "the export must carry a non-genesis PoW parity vector");
}

#[test]
fn v3_conformance_payload_kats() {
    let v: Value = serde_json::from_str(&conf("payload_kats.json")).unwrap();
    let vectors = v["vectors"].as_array().unwrap();
    assert!(vectors.len() >= 5, "need empty/single/balanced/odd-split coverage");
    for vec in vectors {
        let n = vec["n_leaves"].as_u64().unwrap() as usize;
        let leaves: Vec<Vec<u8>> = (0..n).map(|i| vec![(i + 1) as u8; 32]).collect();
        assert_eq!(
            header::hex(&payload_root(&leaves)),
            vec["root"].as_str().unwrap(),
            "payloadRoot n_leaves={n} reproduces"
        );
    }
}

#[test]
fn v3_conformance_difficulty_kats() {
    use specie_prover::difficulty::asert_nbits;
    use specie_prover::header::target_from_nbits;
    let v: Value = serde_json::from_str(&conf("difficulty_kats.json")).unwrap();
    let anchor_nb = u32::from_str_radix(
        v["anchor"]["target_nbits"].as_str().unwrap().trim_start_matches("0x"), 16).unwrap();
    let max = target_from_nbits(anchor_nb).unwrap();
    let anchor_h = v["anchor"]["height"].as_u64().unwrap();
    let anchor_t = v["anchor"]["time"].as_i64().unwrap();
    assert_eq!(anchor_h, 1, "spec v0.17 ASERT anchor height is 1");
    let vectors = v["vectors"].as_array().unwrap();
    let names: Vec<&str> = vectors.iter().map(|x| x["name"].as_str().unwrap()).collect();
    for required in ["shifts7_last_non_overflowing", "shifts8_first_overflow", "shifts9_overflow",
                     "shifts20_overflow", "neg_shifts20_deep", "dt_zero_equals_max",
                     "slow_clamped_to_max"] {
        assert!(names.contains(&required),
            "difficulty_kats.json is missing `{required}` — the wrap/clamp region is unexercised, which a \
             bare length check cannot detect (export {} vectors)", vectors.len());
    }
    for vec in vectors {
        let name = vec["name"].as_str().unwrap();
        let h = vec["height"].as_u64().unwrap();
        let pt = vec["parent_time"].as_i64().unwrap();
        let want = u32::from_str_radix(vec["nbits"].as_str().unwrap().trim_start_matches("0x"), 16).unwrap();
        assert_eq!(asert_nbits(anchor_h, anchor_t, &max, h, pt, &max), want, "ASERT nBits reproduces ({name})");
        if name.starts_with("on_schedule") {
            assert_eq!(want, anchor_nb, "on-schedule nBits == anchor (exponent 0): {name}");
        }
    }

    let dec = v["nbits_decode"]["vectors"].as_array().unwrap();
    let dec_names: Vec<&str> = dec.iter().map(|x| x["name"].as_str().unwrap()).collect();
    for required in ["exp0_decodes_zero_target", "exp1_target_one", "exp2_shift_eight",
                     "exp32_cut_inclusive_top", "exp33_above_core_band",
                     "exp33_mant_min_core_accepts", "exp33_mant_max_core_accepts",
                     "exp34_mant_min_core_accepts", "sign_bit_rejected"] {
        assert!(dec_names.contains(&required),
            "difficulty_kats.json.nbits_decode is missing `{required}` — the exponent band or a rejection \
             is unexercised (export {} decode rows)", dec.len());
    }
    for vec in dec {
        let name = vec["name"].as_str().unwrap();
        let nb = u32::from_str_radix(vec["nbits"].as_str().unwrap().trim_start_matches("0x"), 16).unwrap();
        match vec["target"].as_str() {
            Some(want_hex) => {
                let got = target_from_nbits(nb).unwrap_or_else(|| {
                    panic!("nbits_decode `{name}`: 0x{nb:08x} must DECODE, the export gives a target")
                });
                assert_eq!(header::hex(&got), want_hex, "nbits_decode target reproduces ({name})");
            }
            None => {
                assert_eq!(vec["rejected"].as_bool(), Some(true),
                    "nbits_decode `{name}` has a null target but is not marked `rejected`");
                assert!(target_from_nbits(nb).is_none(),
                    "nbits_decode `{name}`: 0x{nb:08x} must be REFUSED by the decode");
            }
        }
    }
}

#[test]
fn v3_conformance_payload_body() {
    use specie_prover::state_machine::EMISSION_INITIAL;
    use specie_prover::tx_wire::{self, coinbase_leaf, worked_example};
    let v: Value = serde_json::from_str(&conf("payload_kats.json")).unwrap();
    let b = &v["body_vector"];
    let owner = tx_wire::wd(0x99);
    let d0 = coinbase_leaf(&[(EMISSION_INITIAL, owner)]);
    let dm = tx_wire::matured_leaf(&[]);
    let d1 = worked_example().serialize();
    let leaves = b["leaves_hex"].as_array().unwrap();
    assert_eq!(tx_wire::hex(&d0), leaves[0].as_str().unwrap(), "coinbase leaf d0 bytes");
    assert_eq!(tx_wire::hex(&dm), leaves[1].as_str().unwrap(), "matured leaf bytes");
    assert_eq!(tx_wire::hex(&d1), leaves[2].as_str().unwrap(), "tx leaf bytes");
    assert_eq!(header::hex(&payload_root(&[d0, dm, d1])), b["root"].as_str().unwrap(), "body payloadRoot");
}

#[test]
fn v3_conformance_payload_body_release() {
    use specie_prover::state_machine::EMISSION_INITIAL;
    use specie_prover::tx_wire::{self, coinbase_leaf, release_leaf, worked_example, WireRelease, WireReleaseWitness};
    let v: Value = serde_json::from_str(&conf("payload_kats.json")).unwrap();
    let b = &v["body_vector_release"];
    let d0 = coinbase_leaf(&[(EMISSION_INITIAL, tx_wire::wd(0x99))]);
    let dm = tx_wire::matured_leaf(&[]);
    let d1 = worked_example().serialize();
    let rel = WireRelease { chain_id: tx_wire::wd(0x10), net: 1_000, dest: tx_wire::wd(0x11), nf: tx_wire::wd(0x12), idx: 0 };
    let wit = WireReleaseWitness { proof_bytes: vec![0u8; 8], vk_bytes: vec![0u8; 8], param_words: core::array::from_fn(|_| tx_wire::wd(0x77)) };
    let d3 = release_leaf(&rel, &wit);
    let leaves = b["leaves_hex"].as_array().unwrap();
    assert_eq!(tx_wire::hex(&d0), leaves[0].as_str().unwrap(), "coinbase leaf d0");
    assert_eq!(tx_wire::hex(&dm), leaves[1].as_str().unwrap(), "matured leaf d1");
    assert_eq!(tx_wire::hex(&d1), leaves[2].as_str().unwrap(), "tx leaf d2");
    assert_eq!(tx_wire::hex(&d3), leaves[3].as_str().unwrap(), "release leaf d3");
    assert_eq!(header::hex(&payload_root(&[d0, dm, d1, d3])), b["root"].as_str().unwrap(), "release body payloadRoot");
}


#[test]
fn v3_conformance_signature_kats() {
    use specie_prover::digest_w24 as digest;
    use specie_prover::poseidon2::F;
    use specie_prover::poseidon2_w24::{Consts24, Word12};
    use specie_prover::wots_w24::{self as wots, Signature};
    let wh = |w: &Word12| -> String { w.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect() };

    let c = Consts24::frozen();
    let signatures: Value = serde_json::from_str(&conf("xmss_signature_kats.json")).unwrap();
    let v = &signatures["wots_leaf"];
    let vec = &v["vector"];

    let sk: [Word12; wots::CHAINS] =
        core::array::from_fn(|i| core::array::from_fn(|j| F::new((i as u32) * 131 + (j as u32) * 17 + 1)));
    let kp: wots::KpSeed = core::array::from_fn(|i| F::new((i as u32) * 7 + 3));
    let kpr = wots::keygen(&c, sk, kp);
    let owner = kpr.owner;
    let msg: Word12 = core::array::from_fn(|i| F::new((i as u32) * 13 + 7));

    assert_eq!(wh(&owner), vec["owner"].as_str().unwrap(), "owner (WOTS+ pubkey compression)");
    assert_eq!(wh(&msg), vec["message"].as_str().unwrap(), "message (dig(tx) Word12)");

    let digits = digest::message_digits(&c, &msg);
    let sig_struct = wots::sign(&c, &kpr, &digits);
    let mut sig: Vec<u8> = Vec::with_capacity(wots::CHAINS * 48 + wots::KP * 4);
    for s in &sig_struct.sigma { for f in s { sig.extend_from_slice(&f.as_canonical_u32().to_le_bytes()); } }
    for k in &sig_struct.kp { sig.extend_from_slice(&k.as_canonical_u32().to_le_bytes()); }
    assert_eq!(hex::encode(&sig), vec["sig_wire_hex"].as_str().unwrap(), "6404-byte WOTS+ wire signature");
    assert_eq!(sig.len(), wots::CHAINS * 48 + wots::KP * 4, "wire length 6404");
    assert_eq!(vec["sig_words"].as_u64().unwrap(), wots::CHAINS as u64);

    let verify_bytes = |owner: &Word12, msg: &Word12, bytes: &[u8]| -> bool {
        if bytes.len() != wots::CHAINS * 48 + wots::KP * 4 { return false; }
        let sigma: [Word12; wots::CHAINS] = core::array::from_fn(|i| {
            core::array::from_fn(|j| {
                let o = i * 48 + j * 4;
                F::new(u32::from_le_bytes(bytes[o..o + 4].try_into().unwrap()))
            })
        });
        let kp: wots::KpSeed = core::array::from_fn(|i| {
            let o = wots::CHAINS * 48 + i * 4;
            F::new(u32::from_le_bytes(bytes[o..o + 4].try_into().unwrap()))
        });
        wots::verify(&c, owner, &Signature { sigma, kp }, &digest::message_digits(&c, msg))
    };

    assert!(verify_bytes(&owner, &msg, &sig), "honest signature verifies");
    assert!(vec["verify"].as_bool().unwrap());

    let names: Vec<&str> = v["negatives"].as_array().unwrap().iter().map(|n| n["name"].as_str().unwrap()).collect();
    assert_eq!(names, ["flip_sig_byte_500", "wrong_owner", "wrong_message", "tamper_kp_seed", "truncated_sig"]);
    { let mut s = sig.clone(); s[500] ^= 1; assert!(!verify_bytes(&owner, &msg, &s), "flip_sig_byte_500"); }
    { let mut o = owner; o[0] += F::new(1); assert!(!verify_bytes(&o, &msg, &sig), "wrong_owner (compression binding)"); }
    { let mut m = msg; m[0] += F::new(1); assert!(!verify_bytes(&owner, &m, &sig), "wrong_message"); }
    { let mut s = sig.clone(); s[wots::CHAINS * 48] ^= 1; assert!(!verify_bytes(&owner, &msg, &s), "tamper_kp_seed"); }
    { let s = &sig[..sig.len() - 1]; assert!(!verify_bytes(&owner, &msg, s), "truncated_sig"); }
}

#[test]
fn v3_conformance_wallet_kats() {
    use specie_prover::poseidon2::F;
    use specie_prover::poseidon2_w24::{Consts24, Word12};
    use specie_prover::sig::{SigScheme as _, WotsScheme};
    use specie_prover::{tx_wire::word_to_bytes_12, wallet_kdf};
    let wh = |w: &Word12| -> String { w.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect() };

    let c = Consts24::frozen();
    let v: Value = serde_json::from_str(&conf("wallet_kats.json")).unwrap();
    let vec = &v["vector"];

    let bip39: [u8; 64] = [0x11u8; 64];
    let (acct, change, idx) = (vec["account"].as_u64().unwrap() as u32,
        vec["change"].as_u64().unwrap() as u32, vec["address_index"].as_u64().unwrap() as u32);
    let addr_seed = wallet_kdf::derive_address_seed(&c, &bip39, acct, change, idx);
    assert_eq!(hex::encode(addr_seed), vec["address_seed_hex"].as_str().unwrap(), "address_seed");

    let mut signer = wallet_kdf::xmss_signer_from_seed(&c, &addr_seed);
    assert_eq!(wh(&signer.root), vec["owner"].as_str().unwrap(), "owner (the address) = the XMSS root");
    let (_sk_seed, kp_tree) = wallet_kdf::expand_seed_xmss(&c, &addr_seed);
    let kp_hex: String = kp_tree.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect();
    assert_eq!(kp_hex, vec["kp_tree"].as_str().unwrap(), "kp_tree");

    let msg: Word12 = core::array::from_fn(|i| F::new((i as u32) * 13 + 7));
    assert_eq!(wh(&msg), vec["message"].as_str().unwrap(), "message");

    let leaf_index = signer.leaf_idx as u32;
    assert_eq!(leaf_index as u64, vec["leaf_index"].as_u64().unwrap(), "leaf_index");
    let auth = signer.current_auth().to_vec();
    let digits = specie_prover::digest_w24::message_digits(&c, &msg);
    let inner = signer.sign(&digits);
    let xsig = specie_prover::xmss_sig::XmssSignature {
        wots: specie_prover::wots_w24::Signature {
            sigma: inner.sigma,
            kp: specie_prover::xmss_w24::wots_kp_for_leaf(&c, &kp_tree, leaf_index),
        },
        auth,
        leaf_index,
        kp_tree,
    };
    let leafkp: String = xsig.wots.kp.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect();
    assert_eq!(leafkp, vec["kp_seed_leaf"].as_str().unwrap(), "kp_seed_leaf = wots_kp_for_leaf(kp_tree, 0)");
    assert_eq!(
        wh(&specie_prover::xmss_sig::leaf_of(&c, &msg, &xsig)),
        vec["leaf_pk"].as_str().unwrap(),
        "leaf_pk — what the WOTS layer verifies to, BELOW the address"
    );

    let sig = specie_prover::xmss_sig::serialize(&xsig);
    assert_eq!(hex::encode(&sig), vec["sig_wire_hex"].as_str().unwrap(), "wallet-derived wire signature");
    assert!(
        specie_prover::xmss_sig::verify(&c, &signer.root, &msg, &xsig),
        "the wallet signature verifies against the derived ROOT"
    );
    assert!(vec["verify"].as_bool().unwrap());
    let _ = WotsScheme::to_bytes;

    let salt = wallet_kdf::derive_salt(&c, &addr_seed, leaf_index);
    assert_eq!(wh(&salt), vec["output_salt"].as_str().unwrap(), "own-output commitment salt");

    let nonce = wallet_kdf::derive_bridge_nonce(&c, &addr_seed, leaf_index);
    assert_eq!(wh(&nonce), vec["nonce_word"].as_str().unwrap(), "bridge-out deterministic nonce");

    let rsalt = wallet_kdf::derive_recipient_salt(&c, &addr_seed, leaf_index, 0);
    assert_eq!(wh(&rsalt), vec["recipient_salt"].as_str().unwrap(), "recipient-output sender-side salt");

    let addr = wallet_kdf::encode_address(&signer.root, wallet_kdf::HRP_MAINNET);
    assert_eq!(addr, vec["address"].as_str().unwrap(), "bech32m mainnet address");
    assert_eq!(wallet_kdf::encode_address(&signer.root, wallet_kdf::HRP_TESTNET),
        vec["address_testnet"].as_str().unwrap(), "bech32m testnet address");
    assert_eq!(wallet_kdf::encode_address(&signer.root, wallet_kdf::HRP_REGTEST),
        vec["address_regtest"].as_str().unwrap(), "bech32m regtest address (the node)");
    assert_eq!(wallet_kdf::decode_address(&addr).unwrap().1, signer.root, "address decodes back to owner");
    let salt_next = wallet_kdf::derive_salt(&c, &wallet_kdf::derive_address_seed(&c, &bip39, acct, change, idx + 1), leaf_index);
    assert_ne!(word_to_bytes_12(&salt), word_to_bytes_12(&salt_next), "salt is unique per address");

    assert_eq!(addr_seed, wallet_kdf::derive_address_seed(&c, &bip39, acct, change, idx), "deterministic");
    let owner_change = wallet_kdf::xmss_root_from_seed(&c, &wallet_kdf::derive_address_seed(&c, &bip39, acct, 1, idx));
    let owner_next = wallet_kdf::xmss_root_from_seed(&c, &wallet_kdf::derive_address_seed(&c, &bip39, acct, change, idx + 1));
    assert_ne!(word_to_bytes_12(&signer.root), word_to_bytes_12(&owner_change), "change branch differs");
    assert_ne!(word_to_bytes_12(&signer.root), word_to_bytes_12(&owner_next), "next index differs");

    let rb_cin = specie_prover::hash::commitment_of_12(
        &c, 60_000, &specie_prover::tx_wire::wd(0x10), &specie_prover::tx_wire::wd(0x20));
    let rb_v1 = wallet_kdf::encode_replay_blob(
        specie_prover::signing_domain::Network::Mainnet.network_id(),
        specie_prover::signing_domain::Network::Mainnet.fork_id_at(0),
        100, specie_prover::tx_wire::WORKED_EXAMPLE_EXPIRY, None, &[rb_cin], &[(specie_prover::tx_wire::wd(0x30), rsalt), (signer.root, salt)], &[9_950]);
    assert_eq!(hex::encode(&rb_v1), vec["replay_blob_hex"].as_str().unwrap(), "v1 replay_blob reproduces");
    let lock = specie_prover::tx_wire::LockFields {
        chain_id: specie_prover::tx_wire::wd(0x77), a_lock: 250_000,
        mint_selector: 7, dest: specie_prover::tx_wire::wd(0x88), nonce: specie_prover::tx_wire::wd(0x99),
    };
    let rb_v2 = wallet_kdf::encode_replay_blob(specie_prover::signing_domain::Network::Mainnet.network_id(), specie_prover::signing_domain::Network::Mainnet.fork_id_at(0), 100, specie_prover::tx_wire::WORKED_EXAMPLE_EXPIRY, Some(&lock), &[rb_cin], &[(signer.root, salt)], &[]);
    assert_eq!(hex::encode(&rb_v2), vec["replay_blob_bridge_lock_hex"].as_str().unwrap(), "v2 replay_blob reproduces");
    let net = specie_prover::signing_domain::Network::Mainnet;
    assert_eq!(rb_v1[0], 1, "v1 ver byte");
    assert_eq!(rb_v2[0], 2, "v2 ver byte");
    for (rb, lbl) in [(&rb_v1, "v1"), (&rb_v2, "v2")] {
        assert_eq!(&rb[1..5], &net.network_id().to_le_bytes()[..], "{lbl} network_id at offset 1");
        assert_eq!(&rb[5..9], &net.fork_id_at(0).to_le_bytes()[..], "{lbl} fork_id at offset 5");
    }
    assert_eq!(&rb_v2[9..17], &100u64.to_le_bytes()[..], "fee_max rides after the signing-domain pair (offset 9)");
    assert_eq!(&rb_v2[17..25], &specie_prover::tx_wire::WORKED_EXAMPLE_EXPIRY.to_le_bytes()[..], "expiry_height rides right after fee_max (offset 17)");
    let cid: Vec<u8> = lock.chain_id.iter().flat_map(|l| l.as_canonical_u32().to_le_bytes()).collect();
    assert_eq!(&rb_v2[25..25 + 48], &cid[..], "v2 chain_id rides at offset 25 (after ver+pair+fee_max+expiry)");
    assert_eq!(rb_v2[25 + 48 + 8 + 4 + 48 + 48], 1u8, "v2 n_in = 1 begins after the 156-byte lock blob");

    let cov = &v["coordinate_coverage"];
    let addrs = cov["addresses"].as_array().unwrap();
    assert_eq!(addrs.len(), 3, "coverage pins index>0, a larger index, and change=1");
    let owner_1 = wallet_kdf::xmss_root_from_seed(&c, &wallet_kdf::derive_address_seed(&c, &bip39, 0, 0, 1));
    let by = |a: u64, ch: u64, i: u64| addrs.iter().find(|e| e["account"] == a && e["change"] == ch && e["index"] == i).unwrap();
    assert_eq!(wh(&owner_1), by(0, 0, 1)["owner"].as_str().unwrap(), "address_index=1 owner reproduces");
    let mut owners: Vec<&str> = addrs.iter().map(|e| e["owner"].as_str().unwrap()).collect();
    owners.push(vec["owner"].as_str().unwrap());
    let uniq: std::collections::HashSet<&str> = owners.iter().copied().collect();
    assert_eq!(uniq.len(), owners.len(), "each coordinate yields a distinct owner (index/change are load-bearing)");
    let leaf = &cov["leaf"];
    assert_eq!(leaf["leaf_index"].as_u64().unwrap(), 5, "leaf coverage is at leaf 5");
    let cov_sig = hex::decode(leaf["sig_wire_hex"].as_str().unwrap()).unwrap();
    assert_eq!(cov_sig.len(), 7192, "leaf sig is the full XMSS wire");
    assert_eq!(&cov_sig[7172..7176], &[5u8, 0, 0, 0], "leaf_index wire field (offset 7172) = 5 LE");
}

#[test]
fn v3_conformance_reject_registry_kats() {
    use specie_prover::state_machine::{
        block_reject_name, reject_reason_name, BLOCK_REJECTS, REJECT_REASONS,
    };
    let v: Value = serde_json::from_str(&conf("consensus_constants.json")).unwrap();

    assert_eq!(v["aggregate_consensus"]["agg_lag"].as_u64().unwrap(), specie_prover::state_machine::AGG_LAG, "agg_lag single-source: export == lib const");

    let rr = v["reject_reasons"].as_array().expect("reject_reasons is an array");
    assert_eq!(rr.len(), REJECT_REASONS.len(), "reject_reasons count == lib REJECT_REASONS");
    assert_eq!(rr.len(), 31, "31 tx-level reasons (append-only; bump deliberately — appended BridgeLockUnregisteredChain; the placement-slot rule appended the 4 placement reasons)");
    for (i, r) in REJECT_REASONS.iter().enumerate() {
        assert_eq!(rr[i]["ordinal"].as_u64().unwrap(), i as u64, "reject_reasons[{i}] ordinal is its position");
        assert_eq!(rr[i]["name"].as_str().unwrap(), reject_reason_name(r), "reject_reasons[{i}] name matches the enum");
    }
    assert_eq!(rr[0]["name"].as_str().unwrap(), "None", "ordinal 0 is None");
    assert_eq!(rr[5]["name"].as_str().unwrap(), "UnknownInput", "ordinal 5 is UnknownInput (spec's name for the engine's InputNotInState)");
    assert_eq!(rr[23]["name"].as_str().unwrap(), "UnsupportedTxVersion", "ordinal 23 is UnsupportedTxVersion");
    assert_eq!(rr[24]["name"].as_str().unwrap(), "ExpiredTx", "ordinal 24 (tx expiry; the pre-tail — reasons 25/26 were appended after)");

    let br = v["block_rejects"].as_array().expect("block_rejects is an array");
    assert_eq!(br.len(), BLOCK_REJECTS.len(), "block_rejects count == lib BLOCK_REJECTS");
    assert_eq!(br.len(), 14, "14 block-level reasons (append-only; appended BaseFeeWrong, appended ReleaseBeforeAggLag, appended ReleaseAtRampHeight — the payloadRoot-commitment flip); the placement-slot rule appended MaturedCountMismatch/ExecRootMismatch/BodyMalformed; appended BridgeTxNotLast (spec rule:bridgeposition, ordinal 13)");
    assert_eq!(br[13]["name"].as_str().unwrap(), "BridgeTxNotLast", "ordinal 13 is BridgeTxNotLast (; the position half of rule:bridgeposition)");
    assert_eq!(br[8]["name"].as_str().unwrap(), "ReleaseBeforeAggLag", "ordinal 8 still the RETIRED ReleaseBeforeAggLag");
    assert_eq!(br[11]["name"].as_str().unwrap(), "ExecRootMismatch", "ordinal 11 unchanged by the append");
    assert_eq!(br[12]["name"].as_str().unwrap(), "BodyMalformed", "ordinal 12 unchanged by the append");
    for (i, b) in BLOCK_REJECTS.iter().enumerate() {
        assert_eq!(br[i]["ordinal"].as_u64().unwrap(), i as u64, "block_rejects[{i}] ordinal is its position");
        assert_eq!(br[i]["name"].as_str().unwrap(), block_reject_name(b), "block_rejects[{i}] name matches the enum");
    }
    assert!(br.iter().any(|e| e["name"] == "TxInvalid"), "block_rejects carries a bare TxInvalid");
    assert!(!br.iter().any(|e| e["name"].as_str().unwrap().contains('(')), "no block reject name carries a Debug payload");
}

#[test]
fn v3_conformance_wallet_recovery_kats() {
    use specie_prover::poseidon2_w24::{Consts24, Word12};
    use specie_prover::wallet_kdf;
    let wh = |w: &Word12| -> String { w.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect() };
    let c = Consts24::frozen();
    let bip39: [u8; 64] = [0x11u8; 64];
    let wallet: Value = serde_json::from_str(&conf("wallet_kats.json")).unwrap();
    let v = &wallet["recovery"];
    assert_eq!(v["rules_version"].as_u64().unwrap(), specie_prover::header::RULES_VERSION as u64);
    let vectors = v["vectors"].as_array().unwrap();

    let mut owner_cache: std::collections::HashMap<(u32, u32, u32), Word12> = std::collections::HashMap::new();
    for vec in vectors {
        for o in vec["chain_outputs"].as_array().unwrap() {
            let (a, b, i) = (o["account"].as_u64().unwrap() as u32,
                o["change"].as_u64().unwrap() as u32, o["index"].as_u64().unwrap() as u32);
            let owner = *owner_cache.entry((a, b, i)).or_insert_with(|| {
                wallet_kdf::xmss_root_from_seed(&c, &wallet_kdf::derive_address_seed(&c, &bip39, a, b, i))
            });
            assert_eq!(wh(&owner), o["owner"].as_str().unwrap(), "owner for {a}/{b}/{i}");
        }
    }
    let by_name = |n: &str| vectors.iter().find(|x| x["name"] == n).unwrap();
    let has = |vec: &Value, a: u64, b: u64, i: u64| vec["expected"]["spendable"].as_array().unwrap().iter()
        .any(|s| s["account"] == a && s["change"] == b && s["index"] == i);

    let comb = by_name("combined");
    assert_eq!(comb["expected"]["balance"].as_u64().unwrap(), 63_000_000);
    assert_eq!(comb["expected"]["immature"].as_u64().unwrap(), 50_000_000);
    assert_eq!(comb["expected"]["scanned_highest_index"]["0/0"].as_u64().unwrap(), 3);
    assert_eq!(comb["expected"]["scanned_highest_index"]["0/1"].as_u64().unwrap(), 0);
    assert!(has(comb, 0, 0, 0) && has(comb, 0, 0, 3) && has(comb, 0, 1, 0), "mature coins + both branches");
    assert!(!has(comb, 0, 0, 1) && !has(comb, 0, 0, 2), "spent + immature excluded from spendable");

    assert_eq!(v["params"]["gap_limit"].as_u64().unwrap(), 1, "gap limit is 1 (dense allocation)");

    let gap = by_name("hole_stops_scan");
    assert_eq!(gap["expected"]["balance"].as_u64().unwrap(), 1_000_000);
    assert_eq!(gap["expected"]["scanned_highest_index"]["0/0"].as_u64().unwrap(), 0);
    assert!(has(gap, 0, 0, 0) && !has(gap, 0, 0, 25), "idx 25 (behind the hole at idx 1) orphaned");

    let sig = by_name("signed_continues_scan");
    assert_eq!(sig["expected"]["balance"].as_u64().unwrap(), 6_000_000);
    assert_eq!(sig["expected"]["scanned_highest_index"]["0/0"].as_u64().unwrap(), 2);
    assert!(has(sig, 0, 0, 2), "idx 2 discovered — the spent idx 1 did not stop the scan");
    assert!(!has(sig, 0, 0, 1), "idx 1 is spent: it touches, but holds no spendable coin");

    let q = by_name("restore_quarantine");
    assert_eq!(q["expected"]["balance"].as_u64().unwrap(), 12_000_000, "discovery/balance unchanged by quarantine");
    assert!(has(q, 0, 0, 0) && has(q, 0, 0, 1), "both coins discovered (funds-discovery is not filtered by quarantine)");
    let quarantined = |a: u64, b: u64, i: u64| q["expected"]["quarantined"].as_array().unwrap().iter().any(|e|
        e["account"].as_u64() == Some(a) && e["change"].as_u64() == Some(b) && e["index"].as_u64() == Some(i));
    assert!(quarantined(0, 0, 1), "(0,0,1) has a mempool spend -> MUST be quarantined");
    assert!(!quarantined(0, 0, 0), "(0,0,0) is clean -> signable");
    assert_eq!(q["mempool_spends"].as_array().unwrap().len(), 1);
    assert_eq!(q["expected"]["quarantined"].as_array().unwrap().len(), 1);
}

#[test]
fn v3_conformance_execution_kats() {
    use specie_prover::exec_root::exec_root_w24::{exec_digest_12_txbound, exec_leaf_12_txbound};
    use specie_prover::exec_root::{OP_COINBASE_INSERT, OP_INPUT_DELETE, OP_OUTPUT_INSERT};
    use specie_prover::poseidon2::F;
    use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
    let c24 = Consts24::frozen();
    let cw = |t: u32| -> Word12 { core::array::from_fn(|i| F::new(t.wrapping_mul(2654435761).wrapping_add(i as u32))) };
    let ops: Vec<(u32, u32, u32, Word12)> = vec![
        (OP_COINBASE_INSERT, 0, 7, cw(1)),
        (OP_INPUT_DELETE,    1, 3, cw(2)),
        (OP_OUTPUT_INSERT,   1, 9, cw(3)),
    ];
    let wh = |w: &Word12| -> String { w.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect() };
    let v: Value = serde_json::from_str(&conf("execution_kats.json")).unwrap();
    let exp_ops = v["ops"].as_array().unwrap();
    assert_eq!(exp_ops.len(), ops.len());
    for ((op_type, tx_index, ix, com), e) in ops.iter().zip(exp_ops) {
        assert_eq!(*op_type as u64, e["op_type"].as_u64().unwrap());
        assert_eq!(*tx_index as u64, e["tx_index"].as_u64().unwrap(), "op tx_index (boundary-aware)");
        assert_eq!(*ix as u64, e["index"].as_u64().unwrap(), "op placement slot");
        assert_eq!(wh(com), e["commitment"].as_str().unwrap());
        assert_eq!(wh(&exec_leaf_12_txbound(&c24, *op_type, *tx_index, *ix, com)), e["leaf"].as_str().unwrap(), "op leaf");
    }
    let correct = exec_digest_12_txbound(&c24, &ops);
    assert_eq!(wh(&correct), v["execution_root"].as_str().unwrap(), "executionRoot (MD-fold)");
    let ops_alt: Vec<(u32, u32, u32, Word12)> = ops.iter().map(|(t, ti, ix, com)| (*t, *ti, *ix + 1, *com)).collect();
    let alt = exec_digest_12_txbound(&c24, &ops_alt);
    assert_eq!(wh(&alt), v["execution_root_alt_placement"].as_str().unwrap(), "executionRoot at the alternate placement");
    assert_ne!(alt, correct, "placement must change the executionRoot");
    assert_eq!(wh(&exec_digest_12_txbound(&c24, &[])), v["empty_block_check"]["executionRoot_empty"].as_str().unwrap(), "empty executionRoot pinned");
    assert_eq!(wh(&ZERO12), v["empty_block_check"]["executionRoot_empty"].as_str().unwrap(), "empty executionRoot == ZERO12");

    use specie_prover::exec_root::OP_BRIDGE_LOCK_RESERVE;
    use specie_prover::hash::mint_commitment_12;
    let mtx = &v["bridge_lock_multitx_block"];
    let bb_mint = mint_commitment_12(&c24, 7, &cw(1), &cw(10), &cw(11));
    let bb_pair = specie_prover::poseidon2_w24::hash_two_n12(
        &c24,
        &specie_prover::digest_w24::lock_word(
            specie_prover::state_machine::MIN_LOCK_AMOUNT,
        ),
        &bb_mint,
    );
    let interleaved: Vec<(u32, u32, u32, Word12)> = vec![
        (OP_INPUT_DELETE, 1, 4, cw(30)), (OP_OUTPUT_INSERT, 1, 12, cw(31)), (OP_BRIDGE_LOCK_RESERVE, 1, 0, bb_pair),
        (OP_INPUT_DELETE, 2, 5, cw(32)), (OP_OUTPUT_INSERT, 2, 13, cw(33)),
    ];
    let trailing: Vec<(u32, u32, u32, Word12)> = vec![
        (OP_INPUT_DELETE, 1, 4, cw(30)), (OP_OUTPUT_INSERT, 1, 12, cw(31)),
        (OP_INPUT_DELETE, 2, 5, cw(32)), (OP_OUTPUT_INSERT, 2, 13, cw(33)), (OP_BRIDGE_LOCK_RESERVE, 2, 0, bb_pair),
    ];
    let mtx_ops = mtx["ops"].as_array().unwrap();
    for ((op_type, tx_index, ix, com), e) in interleaved.iter().zip(mtx_ops) {
        assert_eq!(*op_type as u64, e["op_type"].as_u64().unwrap(), "mtx op_type");
        assert_eq!(*tx_index as u64, e["tx_index"].as_u64().unwrap(), "mtx tx_index (interleaved position)");
        assert_eq!(*ix as u64, e["index"].as_u64().unwrap(), "mtx placement slot");
        assert_eq!(wh(&exec_leaf_12_txbound(&c24, *op_type, *tx_index, *ix, com)), e["leaf"].as_str().unwrap(), "mtx op leaf");
    }
    let mtx_root = exec_digest_12_txbound(&c24, &interleaved);
    let mtx_wrong = exec_digest_12_txbound(&c24, &trailing);
    assert_eq!(wh(&mtx_root), mtx["execution_root"].as_str().unwrap(), "mtx interleaved executionRoot");
    assert_eq!(wh(&mtx_wrong), mtx["wrong_trailing_root"].as_str().unwrap(), "mtx trailing root (negative control)");
    assert_ne!(mtx_root, mtx_wrong, "interleaved and trailing lock orders MUST differ (else the KAT is vacuous)");

    // spec: def:execroot
    let rp = &v["bridge_release_gross_rounding_pair"];
    let rel_pair = specie_prover::poseidon2_w24::hash_two_n12(&c24, &cw(20), &cw(21));
    let la = specie_prover::exec_root::exec_root_w24::exec_leaf_12_release(&c24, 1, 11, rp["gross_a"].as_u64().unwrap(), &rel_pair);
    let lb = specie_prover::exec_root::exec_root_w24::exec_leaf_12_release(&c24, 1, 11, rp["gross_b"].as_u64().unwrap(), &rel_pair);
    assert_eq!(wh(&la), rp["leaf_a"].as_str().unwrap(), "op-4 release leaf_a (gross 21,249)");
    assert_eq!(wh(&lb), rp["leaf_b"].as_str().unwrap(), "op-4 release leaf_b (gross 21,250)");
    assert_ne!(la, lb, "op-4 execution leaves for 21,249 vs 21,250 MUST differ");
}

#[test]
fn v3_conformance_constants_match_impl() {
    let v: Value = serde_json::from_str(&conf("consensus_constants.json")).unwrap();
    assert_eq!(v["f_fee_units"].as_u64().unwrap(), F_FEE);
    assert_eq!(v["floor_units"].as_u64().unwrap(), FLOOR);
    assert_eq!(v["emission_initial_units"].as_u64().unwrap(), EMISSION_INITIAL);
    assert_eq!(v["halving_interval_blocks"].as_u64().unwrap(), HALVING_INTERVAL);
    assert_eq!(v["max_inputs"].as_u64().unwrap(), MAX_INPUTS as u64);
    assert_eq!(v["max_outputs"].as_u64().unwrap(), MAX_OUTPUTS as u64);
    assert_eq!(v["ring_slots"].as_u64().unwrap(), 128);
    assert_eq!(v["coinbase_maturity_blocks"].as_u64().unwrap(), 128);
    assert_eq!(v["tree_depth"].as_u64().unwrap(), specie_prover::indexed_tree_w24::DEPTH as u64);
    assert_eq!(v["capacity"].as_u64().unwrap(), specie_prover::indexed_tree_w24::CAPACITY);
    // spec: def:powdigest
    assert_eq!(v["header_bytes"].as_u64().unwrap(), specie_prover::header::HEADER_LEN as u64);
    assert_eq!(v["header_bytes"].as_u64().unwrap(), 292);
    assert_eq!(v["prefix_bytes"].as_u64().unwrap(), specie_prover::header::PREFIX_LEN as u64);
    assert_eq!(v["prefix_bytes"].as_u64().unwrap(), 292);
    assert_eq!(v["pow_dom"].as_u64().unwrap(), specie_prover::header::DOM_POW as u64);
    assert_eq!(v["pow_dom"].as_u64().unwrap(), 0x5350_5057);
    assert_eq!(v["pow_words"].as_u64().unwrap(), specie_prover::header::POW_WORDS as u64);
    assert_eq!(v["pow_limbs"].as_u64().unwrap(), specie_prover::header::POW_LIMBS as u64);
    assert_eq!(v["pow_digest_bytes"].as_u64().unwrap(), specie_prover::header::POW_DIGEST_LEN as u64);
    let fm = &v["fee_model"];
    assert_eq!(fm["vsize_ref"].as_u64().unwrap(), specie_prover::state_machine::VSIZE_REF);
    assert_eq!(fm["base_fee_genesis"].as_u64().unwrap(), specie_prover::state_machine::BASE_FEE_GENESIS);
    assert_eq!(fm["base_fee_max_change_denom"].as_u64().unwrap(), 8);
    assert_eq!(fm["target_payload_bytes"].as_u64().unwrap(), specie_prover::state_machine::TARGET_PAYLOAD);
    assert_eq!(fm["sec_fee_bps_terminal"].as_u64().unwrap(), 20);

    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let rg = specie_prover::indexed_tree_w24::IndexedTree::new(c24.clone()).root();
    let rg_hex: String = rg.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect();
    assert_eq!(v["r_genesis"].as_str().unwrap(), rg_hex, "R_genesis export matches the width-24 indexed-tree engine");

    let ver: Value = serde_json::from_str(&conf("VERSION")).unwrap();
    assert_eq!(ver["spec_version"].as_str().unwrap(), v["spec_version"].as_str().unwrap(), "export VERSION tracks the constants export's spec version");
    assert!(ver["spec_version"].as_str().unwrap().split('.').count() == 2, "spec_version is major.minor");
    assert_eq!(ver["rules_version"].as_u64().unwrap(), specie_prover::header::RULES_VERSION as u64, "export tracks the header model's RULES_VERSION (1 = the launch rule set, explicit placement). \
         A failure here after the pre-launch correction to 1 means the conformance export is STALE and awaits \
         coordinated regeneration");
}

#[test]
fn v3_conformance_state_root_trip() {
    let v: Value = serde_json::from_str(&conf("state_kats.json")).unwrap();
    let trip = &v["root_trip"];
    assert_eq!(trip["r0"], trip["r2"], "disconnect restores the prior root");
    assert!(trip["r2_equals_r0"].as_bool().unwrap());
    assert_eq!(v["r_genesis"], trip["r0"], "the trip starts at R_genesis");
}

#[test]
fn v3_conformance_journal_kats() {
    use specie_prover::indexed_tree_w24::{self as itw, Event, Block, State, Tx};
    use specie_prover::poseidon2::F;
    use specie_prover::poseidon2_w24::{Consts24, Word12};
    use specie_prover::hash::commitment_of_12;
    use p3_field::AbstractField;
    let v: Value = serde_json::from_str(&fixture("journal.json")).unwrap();
    let c = Consts24::frozen();
    let wh = |w: &Word12| -> String { w.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect() };
    let mk = |n: u32| { let mut owner = Word12::default(); owner[0] = F::new(n); commitment_of_12(&c, 1, &owner, &Word12::default()) };
    let (a, b, cc, d, e) = (mk(1), mk(2), mk(3), mk(4), mk(5));

    let mut s = State::new(c.clone());
    for x in [a, b, cc] { s.create(x).unwrap(); }
    let r0 = wh(&s.root());
    assert_eq!(v["s0"]["r0"].as_str().unwrap(), r0, "r0");
    let blk = Block { coinbase_matured: vec![], txs: vec![Tx { inputs: vec![a, cc], outputs: vec![d, e] }] };
    let journal = itw::apply_block(&mut s, &blk).unwrap();
    assert_eq!(v["block"]["r1"].as_str().unwrap(), wh(&s.root()), "r1");

    let mut jw: Vec<u8> = (journal.len() as u32).to_le_bytes().to_vec();
    for en in &journal {
        let (ev, idx) = match en.event { Event::Fresh(i) => (0u8, i), Event::Recycled(i) => (1u8, i), Event::Freed(i) => (2u8, i) };
        jw.push(ev);
        jw.extend_from_slice(&idx.to_le_bytes());
        for f in &en.commitment { jw.extend_from_slice(&f.as_canonical_u32().to_le_bytes()); }
    }
    assert_eq!(v["journal_hex"].as_str().unwrap(), hex::encode(&jw), "journal 2a wire encoding");

    itw::revert_block(&mut s, &journal);
    assert_eq!(wh(&s.root()), r0, "LedgerJournal revert restores r0 exactly");
    assert!(v["revert_restores_r0"].as_bool().unwrap());
    assert!(!v["negative_effects_buffer_revert"]["equals_r0"].as_bool().unwrap(),
            "the v3 effects-buffer revert is WRONG under the ledger model (must differ from r0)");

    let mut w = State::new(c.clone());
    for x in [a, b, cc] { w.create(x).unwrap(); }
    itw::apply_block(&mut w, &blk).unwrap();
    w.spend(e).unwrap(); w.spend(d).unwrap(); w.create(cc).unwrap(); w.create(a).unwrap();
    assert_eq!(v["negative_effects_buffer_revert"]["wrong_revert_root"].as_str().unwrap(), wh(&w.root()),
               "wrong_revert_root (the negative-control constant) must track the engine");
    assert_ne!(wh(&w.root()), r0, "the negative control must still differ from r0");
}

// spec: rule:basefee
#[test]
fn v3_conformance_occupancy_kats() {
    use specie_prover::state_machine::{block_load, payload_vbytes};
    let v: Value = serde_json::from_str(&conf("occupancy_kats.json")).unwrap();
    let num = |s: &str| -> u64 { s.parse().unwrap() };
    let vecs = v["vectors"].as_array().unwrap();
    assert!(vecs.len() >= 15, "need coinbase/v1/v2/v3/release/matured/mixed coverage");
    let (mut saw_v2, mut saw_v3, mut saw_rel, mut saw_mat, mut saw_cb2) = (false, false, false, false, false);
    for vec in vecs {
        let name = vec["name"].as_str().unwrap();
        let cb = num(vec["coinbase_outputs"].as_str().unwrap());
        let rel = num(vec["releases"].as_str().unwrap());
        let mat = num(vec["matured"].as_str().unwrap());
        let txs: Vec<(u8, usize, usize)> = vec["txs"].as_str().unwrap().split(',').filter(|s| !s.is_empty()).map(|s| {
            let p: Vec<u64> = s.split(':').map(|x| x.parse().unwrap()).collect();
            (p[0] as u8, p[1] as usize, p[2] as usize)
        }).collect();
        let (tin, tout) = txs.iter().fold((0u64, 0u64), |(i, o), t| (i + t.1 as u64, o + t.2 as u64));
        let (v2, v3) = txs.iter().fold((0u64, 0u64), |(a, b), t| (a + (t.0 == 2) as u64, b + (t.0 == 3) as u64));
        saw_v2 |= v2 > 0; saw_v3 |= v3 > 0; saw_rel |= rel > 0; saw_mat |= mat > 0; saw_cb2 |= cb == 2;
        assert_eq!(payload_vbytes(cb, txs.iter().copied(), rel), num(vec["payload_vbytes"].as_str().unwrap()), "payload_vbytes {name}");
        assert_eq!(block_load(cb, tin, tout, v2, v3, rel), num(vec["load"].as_str().unwrap()), "block_load {name}");
    }
    assert!(saw_v2 && saw_v3 && saw_rel && saw_mat && saw_cb2, "shape coverage: v2/v3/release/matured/2-coinbase");
}

#[test]
fn v3_conformance_history_accumulator_kats() {
    use specie_prover::history_w24::{leaf, prove, Frontier, MemStore, HIST_MAX_HEIGHT, HIST_PEAKS, HistError};
    use specie_prover::poseidon2_w24::{hexw, Consts24, Word12, ZERO12};
    let c = Consts24::frozen();
    let v: Value = serde_json::from_str(&conf("history_accumulator_kats.json")).unwrap();
    assert_eq!(v["hist_peaks"].as_u64().unwrap() as usize, HIST_PEAKS);
    assert_eq!(v["hist_max_height"].as_u64().unwrap(), HIST_MAX_HEIGHT);
    let hex32 = |s: &str| -> [u8; 32] { let mut b = [0u8; 32]; for i in 0..32 { b[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap(); } b };
    let ids: Vec<[u8; 32]> = v["leaf_ids"].as_array().unwrap().iter().map(|s| hex32(s.as_str().unwrap())).collect();
    let steps = v["steps"].as_array().unwrap();
    assert_eq!(ids.len(), 40); assert_eq!(steps.len(), 40);
    let mut f = Frontier::empty();
    let mut store = MemStore::new();
    let mut at: std::collections::BTreeMap<u64, (Frontier, MemStore)> = Default::default();
    for (k, st) in steps.iter().enumerate() {
        let l = leaf(&c, &ids[k]);
        f.append(&c, &l).unwrap();
        store.push(&c, l);
        assert_eq!(st["count"].as_u64().unwrap(), f.count, "step {k} count");
        let peaks: Vec<String> = st["peaks"].as_array().unwrap().iter().map(|p| p.as_str().unwrap().to_string()).collect();
        for i in 0..HIST_PEAKS { assert_eq!(peaks[i], hexw(&f.peaks[i]), "step {k} slot {i}"); }
        assert_eq!(st["root"].as_str().unwrap(), hexw(&f.root(&c)), "step {k} root");
        at.insert(f.count, (f.clone(), store.clone()));
    }
    for r in v["receipts"].as_array().unwrap() {
        let (n, h) = (r["against_count"].as_u64().unwrap(), r["height"].as_u64().unwrap());
        let (fr, st) = &at[&n];
        let (slot, start) = fr.covering_peak(h).unwrap();
        assert_eq!(slot as u64, r["peak_slot"].as_u64().unwrap(), "receipt n={n} h={h} slot");
        assert_eq!(start, r["interval_start"].as_u64().unwrap(), "receipt n={n} h={h} interval start");
        let p = prove(st, h).unwrap();
        let want: Vec<String> = r["path"].as_array().unwrap().iter().map(|x| x.as_str().unwrap().to_string()).collect();
        assert_eq!(p.path.iter().map(hexw).collect::<Vec<_>>(), want, "receipt n={n} h={h} path");
        fr.verify_leaf_at(&c, h, &leaf(&c, &ids[h as usize]), &p.path).unwrap();
        if h + 1 < n { assert_eq!(fr.verify_leaf_at(&c, h, &leaf(&c, &ids[(n - 1) as usize]), &p.path), Err(HistError::PeakMismatch)); }
    }
    let cap = &v["capacity"];
    let synth = |count: u64| Frontier { peaks: core::array::from_fn(|i| if (count >> i) & 1 == 1 { leaf(&c, &ids_synth(i as u64)) } else { ZERO12 }), count };
    fn ids_synth(i: u64) -> [u8; 32] { let mut b = [0u8; 32]; b[..8].copy_from_slice(&i.to_le_bytes()); b[31] = 0xA5; b }
    let mut fc = synth(cap["entering_count"].as_u64().unwrap());
    assert_eq!(fc.count, HIST_MAX_HEIGHT);
    assert_eq!(hexw(&fc.root(&c)), cap["entering_root"].as_str().unwrap());
    fc.append(&c, &leaf(&c, &hex32(cap["appended_leaf_id"].as_str().unwrap()))).unwrap();
    assert_eq!(fc.count, cap["exit_count"].as_u64().unwrap());
    assert_eq!(hexw(&fc.root(&c)), cap["exit_root"].as_str().unwrap());
    assert_eq!(fc.append(&c, &ZERO12), Err(HistError::OutOfRange), "count 2^24−1 must be rejected");
    let _: Word12 = ZERO12;
}

#[test]
fn v3_conformance_fee_model_kats() {
    use specie_prover::state_machine::{base_fee_next, sec_fee};
    let v: Value = serde_json::from_str(&conf("fee_model_kats.json")).unwrap();
    let num = |s: &str| -> u64 { s.parse().unwrap() };
    let bfn = v["base_fee_next"].as_array().unwrap();
    let bnames: Vec<&str> = bfn.iter().map(|x| x["name"].as_str().unwrap()).collect();
    for required in ["cap_full_at_cap_holds", "cap_crossing_saturates", "cap_u64_parent_clamps_down",
                     "cap_decrease_recovers", "genesis_floor_empty"] {
        assert!(bnames.contains(&required),
            "fee_model_kats.json is missing `{required}` — the BASE_FEE_MAX ceiling region is unexercised \
             (export {} rows)", bfn.len());
    }
    for vec in bfn {
        let name = vec["name"].as_str().unwrap();
        let got = base_fee_next(
            num(vec["b"].as_str().unwrap()),
            num(vec["payload_len"].as_str().unwrap()),
            num(vec["load"].as_str().unwrap()),
        );
        assert_eq!(got, num(vec["next"].as_str().unwrap()), "base_fee_next {name}");
    }
    let scf = v["sec_fee"].as_array().unwrap();
    assert!(scf.len() >= 4, "need zero-epoch + active-epoch coverage");
    let mut epochs = std::collections::BTreeSet::new();
    for vec in scf {
        let name = vec["name"].as_str().unwrap();
        let h = num(vec["height"].as_str().unwrap());
        let got = sec_fee(h, num(vec["sum_in"].as_str().unwrap()));
        assert_eq!(got, num(vec["sec"].as_str().unwrap()), "sec_fee {name}");
        epochs.insert(h / specie_prover::state_machine::HALVING_INTERVAL);
    }
    for k in 0..=12u64 {
        assert!(epochs.contains(&k), "sec_fee KAT must cover epoch {k} (exhaustive per-epoch)");
    }
}

#[test]
fn v3_conformance_parse_boundary_kats() {
    use specie_prover::tx_wire::{deserialize_producer_body_batch_v2 as parse_body, serialize_producer_body_batch_v2};
    let v: Value = serde_json::from_str(&conf("parse_boundary_kats.json")).unwrap();
    let vecs = v["vectors"].as_array().unwrap();
    let (mut n_acc, mut n_rej) = (0, 0);
    for vec in vecs {
        let name = vec["name"].as_str().unwrap();
        let body = hex::decode(vec["body_hex"].as_str().unwrap()).unwrap();
        let want_accept = vec["accept"].as_bool().unwrap();
        match parse_body(&body) {
            Some((_e, cb, matured, txs, rel, wit)) => {
                assert!(want_accept, "{name}: tx_wire ACCEPTED but the corpus records reject");
                let dig = header::hex(Sha256::digest(serialize_producer_body_batch_v2(&cb, &matured, &txs, &rel, &wit)).as_slice());
                assert_eq!(dig, vec["parse_digest"].as_str().unwrap(), "{name}: parse_digest (structural) mismatch");
                n_acc += 1;
            }
            None => {
                assert!(!want_accept, "{name}: tx_wire REJECTED but the corpus records accept");
                n_rej += 1;
            }
        }
    }
    assert!(n_acc >= 2 && n_rej >= 4, "corpus must exercise both decisions (got {n_acc} accept / {n_rej} reject)");
    for m2 in ["emission_mismatch", "huge_n_tx", "spurious_empty_section", "truncated", "trailing"] {
        let c = vecs.iter().find(|x| x["name"] == m2).unwrap_or_else(|| panic!("case `{m2}` present"));
        assert!(!c["accept"].as_bool().unwrap(), "hardening `{m2}` MUST reject");
    }
}

#[test]
fn coinbase_value_boundaries() {
    use specie_prover::state_machine::{emission, F_FEE};
    let cases = [
        ("genesis_flat", 1, 0, 0, 50000000, 50000000, true),
        ("halving_1", 210000, 0, 0, 25000000, 25000000, true),
        ("epoch6_with_sec_fee", 1260000, 400, 0, 781250, 781650, true),
        ("under_claim", 1, 0, 0, 50000000, 49999999, false),
        ("over_claim_old_e_plus_surplus", 1, 0, 0, 50000000, 50000002, false),
        ("genesis_with_sec_fee", 1, 400, 0, 50000000, 50000400, true),
        ("genesis_sec_fee_omitted", 1, 400, 0, 50000000, 50000000, false),
        ("genesis_sec_fee_double_counted", 1, 400, 0, 50000000, 50000800, false),
        ("genesis_burned_realized_double_counted", 1, 400, 0, 50000000, 50000893, false),
        ("one_release", 1, 0, 1, 50000000, 50000002, true),
        ("release_fee_omitted", 1, 0, 1, 50000000, 50000000, false),
        ("release_fee_double_paid", 1, 0, 1, 50000000, 50000004, false),
        ("fee_claimed_with_no_release", 1, 0, 0, 50000000, 50000002, false),
        ("three_releases", 1, 0, 3, 50000000, 50000006, true),
        ("mixed_sec_and_release", 1, 400, 2, 50000000, 50000404, true),
        ("mixed_release_part_dropped", 1, 400, 2, 50000000, 50000402, false),
    ];
    for (name, height, sec_fees, releases, reward, coinbase_sum, accepted) in cases {
        assert_eq!(emission(height), reward, "{name}: emission");
        let identity = coinbase_sum == emission(height) + sec_fees + releases*F_FEE;
        assert_eq!(identity, accepted, "{name}: coinbase identity");
    }
}

#[test]
fn emission_supply_boundaries() {
    use specie_prover::state_machine::{emission, HALVING_INTERVAL, EMISSION_INITIAL};
    let issued = |frontier: u64| -> u64 {
        let (mut total, mut h) = (0u64, 1u64);
        while h <= frontier {
            let end = ((h / HALVING_INTERVAL + 1) * HALVING_INTERVAL - 1).min(frontier);
            total += (end-h+1)*emission(h);
            h = end+1;
        }
        total
    };
    assert_eq!(EMISSION_INITIAL, 50_000_000);
    assert_eq!(HALVING_INTERVAL, 210_000);
    for (h, units) in [
        (0, 50000000),
        (1, 50000000),
        (209999, 50000000),
        (210000, 25000000),
        (210001, 25000000),
        (419999, 25000000),
        (420000, 12500000),
        (1260000, 781250),
        (5459999, 1),
        (5460000, 0),
    ] { assert_eq!(emission(h), units, "emission({h})"); }
    for (frontier, units) in [
        (1, 50000000),
        (2, 100000000),
        (210000, 10499975000000),
        (420000, 15749962500000),
        (840000, 19687453125000),
        (13440000, 20999947480000),
    ] { assert_eq!(issued(frontier), units, "issued({frontier})"); }
    assert_eq!(issued(64*HALVING_INTERVAL), 20_999_947_480_000);
}

#[test]
fn capacity_class_boundaries() {
    use specie_prover::state_machine::{block_capacity_class, block_capacity_load, block_capacity_segs, block_load, block_segment_count};
    let cases = [
        ("empty_coinbase_only", 1, 0, 0, 0, 0, 0, 0, Some(128)),
        ("small_1tx", 1, 1, 1, 0, 0, 0, 0, Some(128)),
        ("sig_heavy_32in_1out", 1, 32, 1, 0, 0, 0, 0, Some(128)),
        ("class128_sig_boundary", 1, 128, 1, 0, 0, 0, 0, Some(128)),
        ("class256_just_over_128", 1, 129, 1, 0, 0, 0, 0, Some(256)),
        ("output_heavy_fanout", 1, 1, 1000, 0, 0, 0, 0, Some(128)),
        ("v2_bridge_lock_tx", 1, 1, 0, 1, 0, 0, 0, Some(128)),
        ("v3_bridge_register_tx", 1, 1, 1, 0, 1, 0, 0, Some(128)),
        ("no_v3_at_8c_reclasses", 1, 1, 1022, 0, 0, 0, 0, Some(256)),
        ("v3_register_tips_class", 1, 1, 1022, 0, 1, 0, 0, Some(256)),
        ("top_512_sigs", 1, 512, 1, 0, 0, 0, 0, Some(512)),
        ("one_sig_over_top_invalid", 1, 513, 1, 0, 0, 0, 0, None),
        ("removed_1024_class_invalid", 1, 1024, 1, 0, 0, 0, 0, None),
        ("over_top_sig_heavy", 1, 1984, 62, 0, 0, 0, 0, None),
        ("class128_seg_fits_8c_minus_1", 1, 1, 1021, 0, 0, 0, 0, Some(128)),
        ("class128_seg_8c_reclass_to_256", 1, 1, 1022, 0, 0, 0, 0, Some(256)),
        ("class128_seg_8c_plus_1_reclass_to_256", 1, 1, 1023, 0, 0, 0, 0, Some(256)),
        ("class128_matured_tips_to_256", 1, 1, 1021, 0, 0, 1, 0, Some(256)),
        ("class128_release_tips_to_256", 1, 1, 1021, 0, 0, 0, 1, Some(256)),
        ("class256_seg_fits_8c_minus_1", 1, 1, 2045, 0, 0, 0, 0, Some(256)),
        ("class256_seg_8c_reclass_to_512", 1, 1, 2046, 0, 0, 0, 0, Some(512)),
        ("class256_seg_8c_plus_1_reclass_to_512", 1, 1, 2047, 0, 0, 0, 0, Some(512)),
        ("class256_matured_tips_to_512", 1, 1, 2045, 0, 0, 1, 0, Some(512)),
        ("class256_release_tips_to_512", 1, 1, 2045, 0, 0, 0, 1, Some(512)),
        ("class512_seg_fits_8c_minus_1", 1, 1, 4093, 0, 0, 0, 0, Some(512)),
        ("class512_seg_8c_over_top_invalid", 1, 1, 4094, 0, 0, 0, 0, None),
        ("class512_seg_8c_plus_1_over_top_invalid", 1, 1, 4095, 0, 0, 0, 0, None),
        ("class512_matured_over_top_invalid", 1, 1, 4093, 0, 0, 1, 0, None),
        ("class512_release_over_top_invalid", 1, 1, 4093, 0, 0, 0, 1, None),
    ];
    for (name, cb, tin, tout, v2, v3, matured, releases, pinned_class) in cases {
        let segs: u64 = cb+tin+tout+v2+v3+releases;
        let fee_load = tin.max(segs.div_ceil(8));
        let capacity_segs = segs+matured;
        let capacity_load = tin.max((capacity_segs+1).div_ceil(8));
        let expected_class = [128,256,512].into_iter().find(|&cls| cls >= capacity_load);
        assert_eq!(expected_class, pinned_class, "{name}: boundary case changed");
        assert_eq!(block_segment_count(cb,tin,tout,v2,v3,releases), segs, "{name}: fee segments");
        assert_eq!(block_load(cb,tin,tout,v2,v3,releases), fee_load, "{name}: fee load");
        assert_eq!(block_capacity_segs(cb,tin,tout,v2,v3,matured,releases), capacity_segs, "{name}: capacity segments");
        assert_eq!(block_capacity_load(cb,tin,tout,v2,v3,matured,releases), capacity_load, "{name}: capacity load");
        assert_eq!(block_capacity_class(capacity_load), expected_class, "{name}: capacity class");
    }
}
