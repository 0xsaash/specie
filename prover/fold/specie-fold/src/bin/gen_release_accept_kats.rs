//! Generator for node/test/fixtures/release_accept.json, the node's gate for
//! specie_accept_batch_release_stateless.
//! Emits one accepted case (b_cnt=1), one three-release case, and one case per reject code.
//! Each is a full C ABI input set: release records, batch witness, and the three registered
//! root-of-trust words the node takes from its registration record. The verdict of each is
//! recorded from accept_batch_release_stateless, and the generator stops if a verdict differs
//! from the intended code.
//! Run with SPECIE_FOLD_PROD=1 cargo run --release --bin gen_release_accept_kats: a dev-FRI run
//! checks schema and logic only, and its proofs do not verify on a production-FRI node.

use specie_fold::pipeline::{
    batch_release_preproc_commitment, canonical_batch_burn_common, make_batch_burn_bundle,
    wrap_real_batch_burn_cached,
};
use specie_fold::screen::accept_batch_release_stateless;
use specie_fold::*;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::signing_domain::Network;
use specie_prover::bridge_verify::{expected_nf, BatchBurnWitness};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{F_FEE, FLOOR, HALVING_INTERVAL, MAX_RELEASE_AMOUNT};
use specie_prover::tx_wire::{word_to_bytes_12, WireBatchWitness, WireReleaseGross};

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_add(i as u32)))
}
fn hx(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}
fn wh(word: &Word12) -> String {
    hx(&word_to_bytes_12(word))
}
fn pwh(pw: &[Word12; 5]) -> String {
    let mut s = String::new();
    for p in pw {
        s.push_str(&wh(p));
    }
    s
}
fn encode_releases_raw(rels: &[WireReleaseGross]) -> Vec<u8> {
    let mut o = Vec::with_capacity(4 + rels.len() * 156);
    o.extend_from_slice(&(rels.len() as u32).to_le_bytes());
    for r in rels {
        o.extend_from_slice(&word_to_bytes_12(&r.chain_id));
        o.extend_from_slice(&r.gross.to_le_bytes());
        o.extend_from_slice(&word_to_bytes_12(&r.dest));
        o.extend_from_slice(&word_to_bytes_12(&r.nf));
        o.extend_from_slice(&r.idx.to_le_bytes());
    }
    o
}

struct Fixture {
    height: u64,
    rels: Vec<WireReleaseGross>,
    wire_w: WireBatchWitness,
    vk_commit: Word12,
    burn_contract: Word12,
    anchor: Word12,
}

fn bake_batch(c: &Consts24, height: u64, grosses: &[u64], seed: u32) -> Fixture {
    let _guard = TraceDomainGuard::set(Network::Regtest, height);
    let burn_contract = w(0x0009 + seed);
    let anchor = w(0x0011 + seed);
    let sample_cid = w(0x01 + seed);
    let sample_bid = w(0x06 + seed);
    let (sample_bundle, _) = make_batch_burn_bundle(
        sample_cid,
        w(0x02 + seed),
        w(0x03 + seed),
        &[BatchBurnWitness::new(1, w(0x04 + seed), sample_bid )],
    );
    let (sample_vd, _) = wrap_real_batch_burn_cached(&sample_bundle);
    let vk_commit = wrap_vk_commit_field(&sample_vd);

    let param_words: [Word12; 5] = [
        burn_contract,
        anchor,
        w(0xA4 + seed),
        vk_commit,
        specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let chain_id = chain_id_12(c, &param_words);

    let mut items = Vec::with_capacity(grosses.len());
    let mut rels = Vec::with_capacity(grosses.len());
    for (j, &gross) in grosses.iter().enumerate() {
        let dest = w(0x2000 + seed + (j as u32) * 16);
        let burn_id = w(0x7004 + seed + (j as u32) * 16);
        let nf = expected_nf(c, &chain_id, &burn_id);
        items.push(BatchBurnWitness { gross_amount: gross, dest_owner: dest, burn_id,
            domain: Network::Regtest.domain_limbs(height),
        });
        rels.push(WireReleaseGross { chain_id, gross, dest, nf, idx: 0 });
    }
    let (bundle, _) = make_batch_burn_bundle(chain_id, anchor, burn_contract, &items);
    let (bd, bp) = wrap_real_batch_burn_cached(&bundle);
    let wire_w = ReleaseWitness { burn_vo: bd.verifier_only.clone(), burn_proof: bp, param_words }
        .to_batch_wire(grosses.len() as u32)
        .expect("batch release witness serializes to wire");
    Fixture { height, rels, wire_w, vk_commit, burn_contract, anchor }
}

fn main() {
    let c = Consts24::frozen();
    let common = canonical_batch_burn_common();
    let fri = specie_fold::config::fri_params();
    let prod = std::env::var("SPECIE_FOLD_PROD").is_ok();
    eprintln!(
        "gen_release_accept_kats: FRI={fri:?} prod_env={prod} (bake at SPECIE_FOLD_PROD=1 for a node-consumable KAT)"
    );

    let era0_h = 100u64;
    let era6_h = 6 * HALVING_INTERVAL + 100;

    let honest = bake_batch(&c, era0_h, &[40_000], 0x000);
    let multi_b3 = bake_batch(&c, era6_h, &[21_249, 21_250, 50_000], 0x080);
    let low = bake_batch(&c, era0_h, &[FLOOR + 1], 0x100);

    let redirect = {
        let mut r = honest.rels.clone();
        r[0].dest = w(0x9999);
        r
    };
    let huge = {
        let mut r = honest.rels.clone();
        r[0].gross = (u32::MAX as u64) + 1;
        r
    };
    let over_cap = {
        let mut r = honest.rels.clone();
        r[0].gross = MAX_RELEASE_AMOUNT + 1;
        r
    };
    let bad_pw = {
        let mut wt = honest.wire_w.clone();
        wt.param_words[specie_prover::tx_wire::pw::RELEASE_VK_COMMIT] = w(0xBAD5);
        wt
    };
    let bad_vk = {
        let mut wt = honest.wire_w.clone();
        let m = wt.vk_bytes.len() / 2;
        wt.vk_bytes[m] ^= 0x01;
        wt
    };
    let malformed = {
        let mut wt = honest.wire_w.clone();
        wt.proof_bytes.truncate(wt.proof_bytes.len() / 2);
        wt
    };
    let padded_proof = {
        let mut wt = honest.wire_w.clone();
        wt.proof_bytes.push(0);
        wt
    };
    let non_canon_proof = {
        let mut wt = honest.wire_w.clone();
        let p = specie_prover::tx_wire::P;
        let v = u32::from_le_bytes(wt.proof_bytes[0..4].try_into().unwrap());
        assert!(v < p, "release proof first cap limb must be canonical");
        wt.proof_bytes[0..4].copy_from_slice(&(v + p).to_le_bytes());
        wt
    };

    let rows: Vec<(&str, u64, &[WireReleaseGross], &WireBatchWitness, &Fixture, u8)> = vec![
        ("foldable", honest.height, &honest.rels, &honest.wire_w, &honest, 0),
        ("foldable_multi_b3", multi_b3.height, &multi_b3.rels, &multi_b3.wire_w, &multi_b3, 0),
        ("malformed", honest.height, &honest.rels, &malformed, &honest, 1),
        ("padded_proof", honest.height, &honest.rels, &padded_proof, &honest, 1),
        ("non_canonical_proof_field", honest.height, &honest.rels, &non_canon_proof, &honest, 1),
        ("param_mismatch", honest.height, &honest.rels, &bad_pw, &honest, 3),
        ("proof_or_vk_rejected", honest.height, &honest.rels, &bad_vk, &honest, 4),
        ("pi_unbound", honest.height, &redirect, &honest.wire_w, &honest, 5),
        ("amount_range", honest.height, &huge, &honest.wire_w, &honest, 6),
        ("below_floor", low.height, &low.rels, &low.wire_w, &low, 7),
        ("amount_limit_exceeded", honest.height, &over_cap, &honest.wire_w, &honest, 9),
    ];

    let mut objs = Vec::new();
    for (name, height, rels, wt, f, want) in &rows {
        let got = accept_batch_release_stateless(
            &c,
            &common,
            Network::Regtest,
            *height,
            rels,
            wt,
            &f.vk_commit,
            &f.burn_contract,
            &f.anchor,
        )
        .code();
        assert_eq!(
            got, *want,
            "row {name}: accept verdict {got} != expected {want} — refusing to pin a wrong code"
        );
        let rels_bytes = encode_releases_raw(rels);
        objs.push(format!(
            "    {{\n      \"name\": \"{name}\",\n      \"expected_code\": {want},\n      \"height\": {height},\n      \"b_cnt\": {b_cnt},\n      \"releases_bytes\": \"{rb}\",\n      \"chain_id\": \"{cid}\",\n      \"gross\": {gross},\n      \"dest\": \"{dest}\",\n      \"nf\": \"{nf}\",\n      \"param_words\": \"{pw}\",\n      \"reg_vk_commit\": \"{rvk}\",\n      \"reg_burn_contract\": \"{rbc}\",\n      \"reg_anchor\": \"{rah}\",\n      \"proof_bytes\": \"{pb}\",\n      \"vk_bytes\": \"{vb}\"\n    }}",
            name = name,
            want = want,
            height = height,
            b_cnt = rels.len(),
            rb = hx(&rels_bytes),
            cid = wh(&rels[0].chain_id),
            gross = rels[0].gross,
            dest = wh(&rels[0].dest),
            nf = wh(&rels[0].nf),
            pw = pwh(&wt.param_words),
            rvk = wh(&f.vk_commit),
            rbc = wh(&f.burn_contract),
            rah = wh(&f.anchor),
            pb = hx(&wt.proof_bytes),
            vb = hx(&wt.vk_bytes),
        ));
    }

    let fri_note = if prod {
        format!(
            "PRODUCTION FRI (rate {}/{}q/pow{})",
            specie_fold::fri_params().0,
            specie_fold::fri_params().1,
            specie_fold::fri_params().2,
        )
    } else {
        "DEV FRI (schema/logic smoke only — NOT node-consumable)".to_string()
    };
    let d_release = {
        use p3_field::PrimeField32;
        batch_release_preproc_commitment()
            .iter()
            .map(|l| l.as_canonical_u32().to_string())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let json = format!(
        "{{\n  \"_comment\": \"Specie batched release-ACCEPT KATs (57-PI BatchBurnAttestAir). Each row is a full specie_accept_batch_release_stateless input set (height + WireReleaseGross[] + WireBatchWitness + registered trust Words); expected_code is GROUND TRUTH from accept_batch_release_stateless (0 Foldable/accept; 1 Malformed, 3 ParamMismatch, 4 ProofOrVkRejected, 5 PiUnbound, 6 AmountRange, 7 BelowFloor, 9 AmountLimitExceeded). Proof bytes baked at {fri_note}.\",\n  \"prod_fri\": {prod},\n  \"fri_params\": \"{fri:?}\",\n  \"f_fee\": {f_fee},\n  \"floor\": {floor},\n  \"_d_release_note\": \"the DESIGNATED preprocessed-table commitment the 57-PI batch release wrapper's public inputs [49,57) must equal.\",\n  \"d_release\": [{d_release}],\n  \"vectors\": [\n{rows_joined}\n  ]\n}}\n",
        fri_note = fri_note,
        prod = prod,
        fri = fri,
        f_fee = F_FEE,
        floor = FLOOR,
        d_release = d_release,
        rows_joined = objs.join(",\n"),
    );

    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../node/test/fixtures/release_accept.json");
    std::fs::write(path, &json).expect("write node/test/fixtures/release_accept.json");
    eprintln!("wrote {} ({} vectors, {} bytes)", path, rows.len(), json.len());
}
