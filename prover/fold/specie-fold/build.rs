// Build script for specie-fold.
// Sets the cdylib macOS install_name to @rpath/libspecie_fold.dylib so the node finds it by rpath.
// Generates $OUT_DIR/aggregate_kat_fixture.rs from the regtest and mainnet aggregate KAT
// directories (vectors.json, vk.bin, aggregate.bin and the optional live-genesis files), so no
// header, genesis id or receipt path is hand-copied and a re-bake cannot leave stale values.
// Also emits SPECIE_FOLD_SAMPLE_CACHE_BUILD_ID, a hash of all prover sources, vendored code,
// conformance data, build settings and the compiler, so a cached phase-1 sample is never reused
// across a code change.
use std::path::Path;

fn json_str(js: &str, key: &str) -> String {
    let k = format!("\"{key}\"");
    let p = js.find(&k).unwrap_or_else(|| panic!("vectors.json: key {key} missing"));
    let colon = js[p..].find(':').unwrap() + p;
    let rest = js[colon + 1..].trim_start();
    if let Some(r) = rest.strip_prefix('"') {
        r[..r.find('"').unwrap()].to_string()
    } else {
        rest[..rest.find(|c: char| !c.is_ascii_digit()).unwrap()].to_string()
    }
}

fn json_str_opt(js: &str, key: &str) -> String {
    if js.contains(&format!("\"{key}\"")) { json_str(js, key) } else { String::new() }
}

fn fixture_mod(name: &str, dir: &Path) -> String {
    let vectors = dir.join("vectors.json");
    println!("cargo:rerun-if-changed={}", vectors.display());
    println!("cargo:rerun-if-changed={}", dir.join("vk.bin").display());
    println!("cargo:rerun-if-changed={}", dir.join("aggregate.bin").display());
    let js = std::fs::read_to_string(&vectors).unwrap_or_else(|e| panic!("read {}: {e}", vectors.display()));
    let live = js.contains("\"live_genesis_id_hex\"") && dir.join("live_aggregate.bin").exists();
    println!("cargo:rerun-if-changed={}", dir.join("live_aggregate.bin").display());
    format!(
        "pub mod {name} {{\n\
         \x20   pub const VK: &[u8] = include_bytes!({vk:?});\n\
         \x20   pub const AGG: &[u8] = include_bytes!({agg:?});\n\
         \x20   pub const HEADER_HEX: &str = {h:?};\n\
         \x20   pub const CUM_HEX: &str = {c:?};\n\
         \x20   pub const GROOT_HEX: &str = {g:?};\n\
         \x20   pub const GID_HEX: &str = {i:?};\n\
         \x20   pub const HEIGHT: u64 = {ht};\n\
         \x20   pub const FLIP_OFFSET: usize = {fo};\n\
         \x20   pub const VK_SHA256_HEX: &str = {vs:?};\n\
         \x20   pub const AGG_SHA256_HEX: &str = {as_:?};\n\
         \x20   pub const RECEIPT_B1_HEADER_HEX: &str = {rbh:?};\n\
         \x20   pub const RECEIPT_B1_PATH_HEX: &str = {rbp:?};\n\
         \x20   pub const RECEIPT_TIP_PATH_HEX: &str = {rtp:?};\n\
         \x20   pub const RECEIPT_PRESENT: bool = {rp};\n\
         \x20   pub const LIVE_PRESENT: bool = {lp};\n\
         \x20   pub const LIVE_AGG: &[u8] = {lagg};\n\
         \x20   pub const LIVE_GID_HEX: &str = {lgid:?};\n\
         \x20   pub const LIVE_HEADER_HEX: &str = {lh:?};\n\
         \x20   pub const LIVE_B1_HEADER_HEX: &str = {lb1:?};\n\
         \x20   pub const LIVE_CUM_HEX: &str = {lc:?};\n\
         \x20   pub const LIVE_AGG_SHA256_HEX: &str = {ls:?};\n\
         \x20   pub const LIVE_RECEIPT_B1_PATH_HEX: &str = {lrb:?};\n\
         \x20   pub const LIVE_RECEIPT_TIP_PATH_HEX: &str = {lrt:?};\n\
         }}\n",
        vk = dir.join("vk.bin").display().to_string(),
        agg = dir.join("aggregate.bin").display().to_string(),
        h = json_str(&js, "header_hex"), c = json_str(&js, "cum_work_be_hex"),
        g = json_str(&js, "genesis_root_hex"), i = json_str(&js, "genesis_id_hex"),
        ht = json_str(&js, "height"), fo = json_str(&js, "flip_offset"),
        vs = json_str(&js, "vk_sha256"), as_ = json_str(&js, "aggregate_sha256"),
        rbh = json_str_opt(&js, "receipt_b1_header_hex"), rbp = json_str_opt(&js, "receipt_b1_path_hex"),
        rtp = json_str_opt(&js, "receipt_tip_path_hex"), rp = js.contains("\"receipt_b1_header_hex\""),
        lp = live, lagg = if live { format!("include_bytes!({:?})", dir.join("live_aggregate.bin").display().to_string()) } else { "&[]".to_string() },
        lgid = json_str_opt(&js, "live_genesis_id_hex"), lh = json_str_opt(&js, "live_header_hex"), lb1 = json_str_opt(&js, "live_b1_header_hex"),
        lc = json_str_opt(&js, "live_cum_work_be_hex"), ls = json_str_opt(&js, "live_aggregate_sha256"),
        lrb = json_str_opt(&js, "live_receipt_b1_path_hex"), lrt = json_str_opt(&js, "live_receipt_tip_path_hex"),
    )
}

fn class_cache_build_id(manifest: &Path) {
    use sha2::{Digest, Sha256};
    use std::collections::BTreeSet;
    fn visit(path: &Path, found: &mut BTreeSet<std::path::PathBuf>, seen: &mut BTreeSet<std::path::PathBuf>) {
        if !path.exists() { return; }
        if path.is_dir() {
            if matches!(path.file_name().and_then(|v| v.to_str()), Some("target" | ".git" | "__pycache__")) { return; }
            if !seen.insert(path.canonicalize().unwrap()) { return; }
            for entry in std::fs::read_dir(path).unwrap() { visit(&entry.unwrap().path(), found, seen); }
        } else {
            found.insert(path.canonicalize().unwrap());
        }
    }
    let root = manifest.join("../../..").canonicalize().unwrap();
    let mut paths = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for relative in ["prover/fold/specie-fold/src", "prover/fold/specie-fold/build.rs", "prover/fold/specie-fold/Cargo.toml",
        "prover/fold/Cargo.toml", "prover/fold/Cargo.lock", "prover/fold/vendor", "prover/validity/src",
        "prover/validity/vendor", "prover/validity/Cargo.toml", "prover/validity/Cargo.lock", "conformance",
        ".cargo/config.toml", "prover/.cargo/config.toml", "prover/fold/.cargo/config.toml", "prover/validity/.cargo/config.toml"] {
        visit(&root.join(relative), &mut paths, &mut seen);
    }
    let mut hash = Sha256::new();
    hash.update(b"specie-fold-samples-v2\0");
    for path in paths {
        println!("cargo:rerun-if-changed={}", path.display());
        let name = path.strip_prefix(&root).expect("build input outside repository").to_string_lossy();
        let bytes = std::fs::read(&path).unwrap();
        hash.update((name.len() as u64).to_le_bytes()); hash.update(name.as_bytes());
        hash.update((bytes.len() as u64).to_le_bytes()); hash.update(bytes);
    }
    let mut settings: Vec<_> = std::env::vars().filter(|(k, _)| k.starts_with("CARGO_FEATURE_") || k.starts_with("CARGO_CFG_")
        || matches!(k.as_str(), "CARGO_ENCODED_RUSTFLAGS" | "RUSTC" | "RUSTC_WRAPPER" | "RUSTC_WORKSPACE_WRAPPER" | "PROFILE" | "OPT_LEVEL" | "DEBUG" | "CC" | "CXX" | "CFLAGS" | "CXXFLAGS" | "CPPFLAGS" | "AR" | "LD")).collect();
    settings.sort();
    for (key, value) in settings { hash.update(key.as_bytes()); hash.update([0]); hash.update(value.as_bytes()); hash.update([0]); }
    let compiler = std::process::Command::new(std::env::var_os("RUSTC").unwrap()).arg("-vV").output().unwrap();
    assert!(compiler.status.success()); hash.update(compiler.stdout);
    println!("cargo:rustc-env=SPECIE_FOLD_SAMPLE_CACHE_BUILD_ID={:x}", hash.finalize());
}

fn main() {
    class_cache_build_id(Path::new(&std::env::var("CARGO_MANIFEST_DIR").unwrap()));
    let target_os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if target_os == "macos" {
        println!("cargo:rustc-cdylib-link-arg=-Wl,-install_name,@rpath/libspecie_fold.dylib");
    }
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let conf = Path::new(&manifest).join("../../../conformance");
    let out = Path::new(&std::env::var("OUT_DIR").unwrap()).join("aggregate_kat_fixture.rs");
    let src = format!(
        "// GENERATED by build.rs from conformance/{{mainnet,regtest}}/aggregate_kats/vectors.json — do not edit.\n{}{}",
        fixture_mod("regtest", &conf.join("regtest/aggregate_kats")),
        fixture_mod("mainnet", &conf.join("mainnet/aggregate_kats")),
    );
    std::fs::write(&out, src).unwrap();
}
