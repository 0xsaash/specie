//! Generator for the fold verification-key pin conformance/<network>/fold_vk.{json,bin}.
//! Derives the classed fold circuit's cyclic fixed point (class multiplexer with the per-class
//! wrap verifier keys baked in as constants) and records the digest of its verifier data.
//! Usage: gen_fold_vk [--full] [--bridge]. --full bakes the full SIG_CLASSES ladder (default is the
//! fast two-class set); --bridge only measures the fold degree with the bridge weld active.
//! SPECIE_FOLD_PROD=1 selects the production FRI parameters; the production pin is
//! SPECIE_FOLD_PROD=1 with --full. RING_DEPTH selects the coinbase-ring depth; the mainnet depth
//! writes conformance/mainnet/ and any other depth writes conformance/regtest/.

use specie_fold::*;

fn main() {
    let full = std::env::args().any(|a| a == "--full");
    let classes: &[usize] = if full { &SIG_CLASSES } else { &SIG_CLASSES_FAST };
    let (blowup, queries, pow) = specie_fold::fri_params();
    let prod = std::env::var("SPECIE_FOLD_PROD").as_deref() == Ok("1");
    let ring_depth: usize = std::env::var("RING_DEPTH").ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(specie_prover::ring_w24::RING_DEPTH);
    assert!(ring_depth >= 1, "ring_depth must be ≥ 1 (depth-0 is a degenerate 1-slot ring)");
    let is_mainnet = ring_depth == specie_prover::ring_w24::RING_DEPTH;
    println!(
        "gen_fold_vk: classes {classes:?} ({}); FRI blowup 2^{blowup}/{queries}q/pow{pow} ({}); ring_depth {ring_depth} ({})",
        if full { "--full ladder" } else { "fast set" },
        if prod { "PRODUCTION" } else { "dev" },
        if is_mainnet { "mainnet" } else { "regtest → conformance/regtest/" }
    );

    let mut class_commons = Vec::with_capacity(classes.len());
    let mut block_wrap_vds = Vec::with_capacity(classes.len());
    let mut canonical_preproc: Vec<[p3_koala_bear::KoalaBear; 8]> = Vec::with_capacity(classes.len());
    for &segs in classes {
        let (blocks, _g, _t) = make_real_wots_chain24_ntx(1, class_ntx(segs));
        canonical_preproc.push(blocks[0].proof.commitments.preprocessed.into());
        let (d, _p) = wrap_wots_class(segs, &blocks[0]);
        println!("  class {segs:>5}: wrap 2^{}", d.common.degree_bits());
        class_commons.push(d.common.clone());
        block_wrap_vds.push(d.verifier_only.clone());
    }
    let work_bundle = make_work24_bundle(HP_NBITS);
    let (work_data, _work_proof) = wrap_real_work24(&work_bundle);
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let sample_leaf: specie_prover::poseidon2_w24::Word12 = core::array::from_fn(|i| specie_prover::poseidon2::F::new(i as u32 + 1));
    let ring0 = specie_prover::ring_w24::CoinbaseRing::new_with_depth(c24.clone(), ring_depth);
    let (ring_bundle, _q) = specie_fold::prove::ring_wrap_bundle(&c24, &ring0, core::slice::from_ref(&sample_leaf), 0);
    let ring_canonical_preproc: [p3_koala_bear::KoalaBear; 8] = ring_bundle.proof.commitments.preprocessed.into();
    let (ring_data, _rs) = wrap_real_ring24(&ring_bundle);
    let class_set = ClassSet { block_wrap_vds, work_wrap_vd: work_data.verifier_only.clone(), ring_wrap_vd: ring_data.verifier_only.clone(), canonical_preproc, ring_canonical_preproc };

    let bridge_flag = std::env::args().any(|a| a == "--bridge");
    if bridge_flag {
        use specie_fold::canonicity::BridgeClassedInputs;
        let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
        let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
        let uniform = specie_fold::pipeline::bridge_block_compressed_circuit();
        let bridge = BridgeClassedInputs {
            agg_common: &uniform.data.common,
            agg_vd: &uniform.data.verifier_only,
            reg_genesis,
            null_genesis,
        };
        let t = std::time::Instant::now();
        let (cyc_none, _t) = derive_fold_fixed_point_classed(&class_commons, &work_data.common, &ring_data.common, &class_set, ring_depth, None);
        let none_build = t.elapsed();
        let t = std::time::Instant::now();
        let (cyc_some, _t) = derive_fold_fixed_point_classed(&class_commons, &work_data.common, &ring_data.common, &class_set, ring_depth, Some(&bridge));
        let some_build = t.elapsed();
        println!("\n===== INCREMENT-3 FOLD DEGREE MEASUREMENT ({} ladder) =====", if full { "full" } else { "fast" });
        println!("  None (v1 fold):     2^{}  ({} gates, build {none_build:?})", cyc_none.common.degree_bits(), cyc_none.common.gates.len());
        println!("  Some (bridge weld): 2^{}  ({} gates, build {some_build:?})", cyc_some.common.degree_bits(), cyc_some.common.gates.len());
        let deg_crossed = cyc_some.common.degree_bits() > cyc_none.common.degree_bits();
        println!("  degree boundary crossed: {}  ({})", deg_crossed, if deg_crossed { "fold-step prove ~2x" } else { "same size class ⇒ modest gate increase only" });
        return;
    }

    use specie_fold::canonicity::BridgeClassedInputs;
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let uniform = specie_fold::pipeline::bridge_block_compressed_circuit();
    let bridge = BridgeClassedInputs {
        agg_common: &uniform.data.common,
        agg_vd: &uniform.data.verifier_only,
        reg_genesis,
        null_genesis,
    };
    let (cyc, _tgts) = derive_fold_fixed_point_classed(&class_commons, &work_data.common, &ring_data.common, &class_set, ring_depth, Some(&bridge));
    let digest = fold_vk_digest(&cyc);
    let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    let vk_blob = fold_verifier_bytes(&cyc);
    let vk_bytes = vk_blob.len();

    let status = if prod && full {
        format!(
            "PRODUCTION (full SIG_CLASSES ladder + production FRI rate {}/{}q/pow{})",
            specie_fold::fri_params().0, specie_fold::fri_params().1, specie_fold::fri_params().2,
        )
    } else {
        "PROVISIONAL (re-pin with SPECIE_FOLD_PROD=1 gen_fold_vk --full for the production VK)".to_string()
    };
    let json = format!(
        r#"{{
  "status": "{sstat}",
  "fold_vk_sha256": "{hex}",
  "classes": {classes:?},
  "fri": {{ "log_blowup": {blowup}, "num_queries": {queries}, "pow_bits": {pow} }},
  "outer_fri": {{ "rate_bits": {orate}, "num_query_rounds": {oqueries}, "pow_bits": {opow}, "cap_height": {ocap} }},
  "degree_bits": {degree_bits},
  "num_public_inputs": {num_pis},
  "recursion_config": "standard_recursion_config_kb ({nwires}w/{nrouted}rw/{nchal}ch/sec{secbits})",
  "generator": "specie-fold gen_fold_vk"
}}
"#,
        sstat = if prod && full { "production" } else { "provisional" },
        degree_bits = cyc.common.degree_bits(),
        num_pis = cyc.common.num_public_inputs,
        orate = cyc.common.config.fri_config.rate_bits,
        oqueries = cyc.common.config.fri_config.num_query_rounds,
        opow = cyc.common.config.fri_config.proof_of_work_bits,
        ocap = cyc.common.config.fri_config.cap_height,
        nwires = cyc.common.config.num_wires,
        nrouted = cyc.common.config.num_routed_wires,
        nchal = cyc.common.config.num_challenges,
        secbits = cyc.common.config.security_bits,
    );

    let network = if is_mainnet { "mainnet" } else { "regtest" };
    let base = format!("{}/../../../conformance/{network}/", env!("CARGO_MANIFEST_DIR"));
    std::fs::create_dir_all(&base).expect("create network conformance directory");
    std::fs::write(format!("{base}fold_vk.json"), &json).expect("write fold_vk.json");
    std::fs::write(format!("{base}fold_vk.bin"), &vk_blob).expect("write fold_vk.bin");

    println!("status              = {status}");
    println!("fold_vk_sha256      = {hex}");
    println!("classes             = {classes:?}");
    println!("degree_bits         = {}", cyc.common.degree_bits());
    println!("num_public_inputs   = {}", cyc.common.num_public_inputs);
    println!("verifier bytes      = {vk_bytes}");
    println!("wrote {base}fold_vk.json + fold_vk.bin");
}
