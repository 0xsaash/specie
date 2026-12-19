//! Generator for the aggregate known-answer tests (KATs) used by the C ABI harness and the node.
//! Builds the deterministic classed production fold fixture (full class ladder, small class-128
//! two-block aggregate), records the return codes of specie_verify_aggregate and the history
//! receipt verifier on valid and corrupted inputs, and writes vk.bin, aggregate.bin,
//! live_aggregate.bin and vectors.json under conformance/<network>/aggregate_kats/, plus
//! fold/cbind/kat_fixture.h (scalar fields as C arrays). Run with SPECIE_FOLD_PROD=1 so the fold
//! uses the production FRI parameters; RING_DEPTH selects the network. It stops unless
//! sha256(vk.bin) equals the digest in the pinned fold_vk.json, so run gen_fold_vk first.

use sha2::{Digest, Sha256};
use specie_fold::testkit::build_live_genesis_fixture;
use specie_fold::*;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn sha256_hex(b: &[u8]) -> String {
    hex(&Sha256::digest(b))
}
fn c_array(name: &str, b: &[u8]) -> String {
    let body: Vec<String> = b.iter().map(|x| format!("0x{x:02x}")).collect();
    format!("static const uint8_t {name}[{}] = {{{}}};\n", b.len(), body.join(","))
}

fn main() {
    let prod = std::env::var("SPECIE_FOLD_PROD").as_deref() == Ok("1");
    let (blowup, queries, pow) = specie_fold::fri_params();
    let ring_depth: usize = std::env::var("RING_DEPTH").ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(specie_prover::ring_w24::RING_DEPTH);
    let is_mainnet = ring_depth == specie_prover::ring_w24::RING_DEPTH;
    let net_sub = if is_mainnet { "mainnet/" } else { "regtest/" };
    println!("gen_aggregate_kats: classed fold, FRI 2^{blowup}/{queries}q/pow{pow} ({}); ring_depth {ring_depth} ({})",
        if prod { "PRODUCTION" } else { "dev — pass SPECIE_FOLD_PROD=1 for the production pin" },
        if is_mainnet { "mainnet" } else { "regtest → conformance/regtest/" });

    let f = build_aggregate_kat_fixture_classed_depth(ring_depth);

    let vk_sha = sha256_hex(&f.vk_bytes);
    let fold_vk_path = format!("{}/../../../conformance/{net_sub}fold_vk.json", env!("CARGO_MANIFEST_DIR"));
    let pinned = std::fs::read_to_string(&fold_vk_path)
        .unwrap_or_else(|_| panic!("read {fold_vk_path} — run gen_fold_vk at this ring_depth first"));
    let pin_digest = pinned
        .split("\"fold_vk_sha256\"").nth(1).and_then(|s| s.split('"').nth(1))
        .expect("parse fold_vk_sha256 from fold_vk.json");
    if vk_sha != pin_digest {
        eprintln!("STOP: classed fixture vk sha256 {vk_sha} != pinned fold_vk.json digest {pin_digest}");
        eprintln!("  The classed fold VK depends on something the fixture builds differently from");
        eprintln!("  `gen_fold_vk --full` (the class set order / a class sample / the work wrap).");
        std::process::exit(2);
    }
    println!("VK MATCH: classed fixture vk sha256 == pinned fold_vk.json ({vk_sha})");

    let call = |vk: &[u8], hdr: &[u8; specie_prover::header::HEADER_LEN], height: u64, cw: &[u8; 32], agg: &[u8]| unsafe {
        specie_verify_aggregate(
            vk.as_ptr(), vk.len(), hdr.as_ptr(), height, cw.as_ptr(),
            f.genesis_root.as_ptr(), f.genesis_id.as_ptr(),
            agg.as_ptr(), agg.len(),
        )
    };

    let rc_valid = call(&f.vk_bytes, &f.tip_header, f.height, &f.cum_work_be, &f.agg);
    assert_eq!(rc_valid, 0, "the KAT fixture must be valid — refusing to persist a broken fixture");
    let flip_offset = f.agg.len() / 2;
    assert!(flip_offset >= AGG_HEADER_LEN);
    let mut agg_flip = f.agg.clone();
    agg_flip[flip_offset] ^= 1;
    let rc_flip = call(&f.vk_bytes, &f.tip_header, f.height, &f.cum_work_be, &agg_flip);
    let mut hdr_bad = f.tip_header;
    hdr_bad[specie_prover::header::off::STATE_ROOT] ^= 1;
    let rc_root = call(&f.vk_bytes, &hdr_bad, f.height, &f.cum_work_be, &f.agg);
    let rc_height = call(&f.vk_bytes, &f.tip_header, f.height + 1, &f.cum_work_be, &f.agg);
    let rc_vk = call(&f.vk_bytes[..f.vk_bytes.len() / 2], &f.tip_header, f.height, &f.cum_work_be, &f.agg);
    let mut agg_magic = f.agg.clone();
    agg_magic[0] ^= 1;
    let rc_magic = call(&f.vk_bytes, &f.tip_header, f.height, &f.cum_work_be, &agg_magic);
    let mut agg_padded = f.agg.clone();
    agg_padded.push(0);
    let rc_padded = call(&f.vk_bytes, &f.tip_header, f.height, &f.cum_work_be, &agg_padded);
    assert_ne!(rc_padded, 0, "padded aggregate must be rejected");
    let mut agg_non_canon = f.agg.clone();
    {
        let p = specie_prover::tx_wire::P;
        let v = u32::from_le_bytes(agg_non_canon[AGG_HEADER_LEN..AGG_HEADER_LEN + 4].try_into().unwrap());
        assert!(v < p, "aggregate first cap limb must be canonical");
        agg_non_canon[AGG_HEADER_LEN..AGG_HEADER_LEN + 4].copy_from_slice(&(v + p).to_le_bytes());
    }
    let rc_non_canon = call(&f.vk_bytes, &f.tip_header, f.height, &f.cum_work_be, &agg_non_canon);
    assert_ne!(rc_non_canon, 0, "non-canonical v+p aggregate field limb must be rejected");

    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let mut store = specie_prover::history_w24::MemStore::new();
    store.push(&c24, specie_prover::history_w24::leaf(&c24, &f.genesis_id));
    for h in &f.headers[1..] { store.push(&c24, specie_prover::history_w24::leaf(&c24, &specie_prover::header::Header::deserialize(h).id())); }
    let path_hex = |h: u64| -> String {
        let p = specie_prover::history_w24::prove(&store, h).expect("receipt");
        hex(&p.path.iter().flat_map(|w| specie_fold::pipeline::word_bytes12_kb(w)).collect::<Vec<u8>>())
    };
    let (rb1_path, rtip_path) = (path_hex(1), path_hex(f.height));
    assert_eq!(rb1_path.len(), 96, "block 1's receipt has exactly one sibling (the genesis leaf) at count 3");
    assert_eq!(rtip_path.len(), 0, "the tip's receipt is the empty path at count 3");
    let rcall = |claim_h: u64, claim: &[u8; specie_prover::header::HEADER_LEN], path_hex: &str| -> i32 {
        let pb: Vec<u8> = (0..path_hex.len()).step_by(2).map(|i| u8::from_str_radix(&path_hex[i..i + 2], 16).unwrap()).collect();
        let mut out = [0u8; 32];
        let rc = unsafe {
            specie_verify_history_receipt(
                f.vk_bytes.as_ptr(), f.vk_bytes.len(), f.tip_header.as_ptr(), f.height, f.cum_work_be.as_ptr(), f.genesis_root.as_ptr(), f.genesis_id.as_ptr(),
                f.agg.as_ptr(), f.agg.len(), claim_h, claim.as_ptr(), if pb.is_empty() { core::ptr::null() } else { pb.as_ptr() }, pb.len() / 48, out.as_mut_ptr(),
            )
        };
        if rc == 0 { assert_eq!(out, specie_prover::header::Header::deserialize(claim).id(), "out_id32 == the claimed header's id"); }
        rc
    };
    let rc_rb1 = rcall(1, &f.headers[1], &rb1_path);
    let rc_rtip = rcall(f.height, &f.tip_header, &rtip_path);
    assert_eq!((rc_rb1, rc_rtip), (0, 0), "the receipt fixture must verify — refusing to persist a broken fixture");
    let rc_r7 = rcall(f.height + 1, &f.tip_header, &rb1_path);
    let rc_r8 = rcall(1, &f.headers[1], "");
    let rc_r9 = rcall(1, &f.tip_header, &rb1_path);

    let lg = specie_fold::network_pins::live_genesis_id(!is_mainnet);
    let lf = build_live_genesis_fixture(if prod { 0 } else { 1 }, ring_depth, lg, 2);
    assert_eq!(sha256_hex(&lf.vk_bytes), vk_sha, "the live-genesis fixture's FoldProver VK must be the pinned fold VK");
    let live_agg = lf.step_aggs.last().unwrap().clone();
    let live_tip = lf.headers[1];
    let live_rc = unsafe {
        specie_verify_aggregate(f.vk_bytes.as_ptr(), f.vk_bytes.len(), live_tip.as_ptr(), 2, lf.cum_work_be.as_ptr(),
            lf.genesis_root.as_ptr(), lg.as_ptr(), live_agg.as_ptr(), live_agg.len())
    };
    assert_eq!(live_rc, 0, "the live-genesis aggregate must verify against the node pins — refusing to persist a broken fixture");
    let mut lstore = specie_prover::history_w24::MemStore::new();
    lstore.push(&c24, specie_prover::history_w24::leaf(&c24, &lg));
    for h in &lf.headers { lstore.push(&c24, specie_prover::history_w24::leaf(&c24, &specie_prover::header::Header::deserialize(h).id())); }
    let lpath = |h: u64| -> String {
        let p = specie_prover::history_w24::prove(&lstore, h).expect("live receipt");
        hex(&p.path.iter().flat_map(|w| specie_fold::pipeline::word_bytes12_kb(w)).collect::<Vec<u8>>())
    };
    let (lb1_path, ltip_path) = (lpath(1), lpath(2));
    assert_eq!((lb1_path.len(), ltip_path.len()), (96, 0));
    let lrcall = |claim_h: u64, claim: &[u8; specie_prover::header::HEADER_LEN], path_hex: &str| -> i32 {
        let pb: Vec<u8> = (0..path_hex.len()).step_by(2).map(|i| u8::from_str_radix(&path_hex[i..i + 2], 16).unwrap()).collect();
        let mut out = [0u8; 32];
        let rc = unsafe {
            specie_verify_history_receipt(f.vk_bytes.as_ptr(), f.vk_bytes.len(), live_tip.as_ptr(), 2, lf.cum_work_be.as_ptr(),
                lf.genesis_root.as_ptr(), lg.as_ptr(), live_agg.as_ptr(), live_agg.len(), claim_h, claim.as_ptr(),
                if pb.is_empty() { core::ptr::null() } else { pb.as_ptr() }, pb.len() / 48, out.as_mut_ptr())
        };
        if rc == 0 { assert_eq!(out, specie_prover::header::Header::deserialize(claim).id()); }
        rc
    };
    let (live_rc_b1, live_rc_tip) = (lrcall(1, &lf.headers[0], &lb1_path), lrcall(2, &live_tip, &ltip_path));
    assert_eq!((live_rc_b1, live_rc_tip), (0, 0), "live-genesis receipts must verify");

    let dir = format!("{}/../../../conformance/{net_sub}aggregate_kats", env!("CARGO_MANIFEST_DIR"));
    let dir = dir.as_str();
    std::fs::create_dir_all(dir).expect("mkdir aggregate_kats");
    std::fs::write(format!("{dir}/live_aggregate.bin"), &live_agg).expect("write live_aggregate.bin");
    let live_agg_sha = sha256_hex(&live_agg);
    std::fs::write(format!("{dir}/vk.bin"), &f.vk_bytes).expect("write vk.bin");
    std::fs::write(format!("{dir}/aggregate.bin"), &f.agg).expect("write aggregate.bin");

    let agg_sha = sha256_hex(&f.agg);
    let json = format!(
        r#"{{
  "header_hex": "{header_hex}",
  "height": {height},
  "cum_work_be_hex": "{cum_hex}",
  "genesis_root_hex": "{groot_hex}",
  "genesis_id_hex": "{gid_hex}",
  "vk_sha256": "{vk_sha}",
  "aggregate_sha256": "{agg_sha}",
  "flip_offset": {flip_offset},
  "expect_valid_rc": {rc_valid},
  "receipt_b1_header_hex": "{rb1_header_hex}",
  "receipt_b1_path_hex": "{rb1_path}",
  "receipt_tip_path_hex": "{rtip_path}",
  "receipt_rc_valid": {rc_rb1},
  "receipt_rc_height_ge_count": {rc_r7},
  "receipt_rc_empty_path": {rc_r8},
  "receipt_rc_wrong_header": {rc_r9},
  "live_genesis_id_hex": "{live_gid_hex}",
  "live_header_hex": "{live_header_hex}",
  "live_b1_header_hex": "{live_b1_hex}",
  "live_height": 2,
  "live_cum_work_be_hex": "{live_cum_hex}",
  "live_aggregate_sha256": "{live_agg_sha}",
  "live_receipt_b1_path_hex": "{lb1_path}",
  "live_receipt_tip_path_hex": "{ltip_path}",
  "live_rc_valid": {live_rc},
  "live_receipt_rc_b1": {live_rc_b1},
  "live_receipt_rc_tip": {live_rc_tip},
  "cases": [
    {{"name": "valid", "mutate": "none", "rc": {rc_valid}}},
    {{"name": "flipped_agg_byte", "mutate": "agg[{flip_offset}]^=1", "rc": {rc_flip}}},
    {{"name": "wrong_stateroot", "mutate": "header stateRoot[0]^=1 (byte 80)", "rc": {rc_root}}},
    {{"name": "wrong_height", "mutate": "height+=1", "rc": {rc_height}}},
    {{"name": "truncated_vk", "mutate": "vk[..len/2]", "rc": {rc_vk}}},
    {{"name": "bad_magic", "mutate": "agg[0]^=1", "rc": {rc_magic}}},
    {{"name": "padded_agg", "mutate": "agg.push(0)", "rc": {rc_padded}}},
    {{"name": "non_canonical_agg_field", "mutate": "u32le(agg[5..9])+=P", "rc": {rc_non_canon}}}
  ]
}}
"#,
        header_hex = hex(&f.tip_header),
        rb1_header_hex = hex(&f.headers[1]),
        live_gid_hex = hex(&lg), live_header_hex = hex(&live_tip), live_b1_hex = hex(&lf.headers[0]), live_cum_hex = hex(&lf.cum_work_be),
        height = f.height,
        cum_hex = hex(&f.cum_work_be),
        groot_hex = hex(&f.genesis_root),
        gid_hex = hex(&f.genesis_id),
    );
    std::fs::write(format!("{dir}/vectors.json"), &json).expect("write vectors.json");

    let mut h = String::new();
    h.push_str("/* generated by specie-fold gen_aggregate_kats — do not edit.\n");
    h.push_str(" * The aggregate-KAT scalar fixture for fold/cbind/verify_kat.c (vk.bin/aggregate.bin\n");
    h.push_str(&format!(
        " * are read from conformance/{net_sub}aggregate_kats/). {} fixture (pre-audit). */\n",
        if prod { "PRODUCTION" } else { "PROVISIONAL dev" }
    ));
    h.push_str("#ifndef KAT_FIXTURE_H\n#define KAT_FIXTURE_H\n#include <stdint.h>\n#include <stddef.h>\n");
    h.push_str(&c_array("KAT_HEADER", &f.tip_header));
    h.push_str(&c_array("KAT_CUM_WORK_BE", &f.cum_work_be));
    h.push_str(&c_array("KAT_GENESIS_ROOT", &f.genesis_root));
    h.push_str(&c_array("KAT_GENESIS_ID", &f.genesis_id));
    h.push_str(&format!("static const uint64_t KAT_HEIGHT = {}ULL;\n", f.height));
    h.push_str(&format!("static const size_t KAT_FLIP_OFFSET = {flip_offset};\n"));
    h.push_str(&format!("#define KAT_RC_VALID {rc_valid}\n"));
    h.push_str(&format!("#define KAT_RC_FLIPPED_AGG {rc_flip}\n"));
    h.push_str(&format!("#define KAT_RC_WRONG_HEIGHT {rc_height}\n"));
    h.push_str(&c_array("KAT_RECEIPT_B1_HEADER", &f.headers[1]));
    let rb1_bytes: Vec<u8> = (0..rb1_path.len()).step_by(2).map(|i| u8::from_str_radix(&rb1_path[i..i + 2], 16).unwrap()).collect();
    h.push_str(&c_array("KAT_RECEIPT_B1_PATH", &rb1_bytes));
    h.push_str(&format!("static const size_t KAT_RECEIPT_B1_PATH_LEN = {};\n", rb1_bytes.len() / 48));
    h.push_str(&format!("#define KAT_RECEIPT_RC_VALID {rc_rb1}\n"));
    h.push_str(&format!("#define KAT_RECEIPT_RC_TIP_EMPTY_PATH {rc_rtip}\n"));
    h.push_str(&format!("#define KAT_RECEIPT_RC_HEIGHT_GE_COUNT {rc_r7}\n"));
    h.push_str(&format!("#define KAT_RECEIPT_RC_EMPTY_PATH {rc_r8}\n"));
    h.push_str(&format!("#define KAT_RECEIPT_RC_WRONG_HEADER {rc_r9}\n"));
    h.push_str("#endif /* KAT_FIXTURE_H */\n");
    let cbind_sub = if is_mainnet { "" } else { "regtest/" };
    let cbind = format!("{}/../cbind/{cbind_sub}", env!("CARGO_MANIFEST_DIR"));
    std::fs::create_dir_all(&cbind).expect("mkdir cbind");
    std::fs::write(format!("{cbind}/kat_fixture.h"), &h).expect("write kat_fixture.h");

    println!("vk.bin              {} bytes  sha256 {vk_sha}", f.vk_bytes.len());
    println!("aggregate.bin       {} bytes  sha256 {agg_sha}", f.agg.len());
    println!("flip_offset         {flip_offset}");
    println!("rc: valid={rc_valid} flipped_agg={rc_flip} wrong_stateroot={rc_root} wrong_height={rc_height} truncated_vk={rc_vk} bad_magic={rc_magic}");
    println!("receipt rc: b1={rc_rb1} tip(empty path)={rc_rtip} height>=count={rc_r7} empty_path={rc_r8} wrong_header={rc_r9}");
    println!("live_aggregate.bin  {} bytes  sha256 {live_agg_sha}  (genesis id {}; rc valid={live_rc} receipts b1={live_rc_b1} tip={live_rc_tip})", live_agg.len(), hex(&lg));
    println!("wrote {dir}/{{vk.bin,aggregate.bin,vectors.json}} and {cbind}/kat_fixture.h");
}
