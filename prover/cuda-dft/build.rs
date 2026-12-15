// Build script: compiles the CUDA kernels (Poseidon2 Merkle) into a static library and links cudart.
// Runs only when a consumer enables its `gpu` feature (this crate is an optional dependency),
// so a default CPU build never invokes nvcc.
// Environment overrides:
//   SPECIE_CUDA_HOME   CUDA toolkit root (default /usr/local/cuda, else CUDA_PATH/CUDA_HOME)
//   SPECIE_NVCC        nvcc binary (default <cuda_home>/bin/nvcc, else nvcc on PATH)
//   SPECIE_CUDA_ARCH   target SM arch (default sm_90, Hopper; e.g. sm_120 for RTX 50xx)
use std::env;
use std::path::Path;
use std::process::Command;

fn main() {
    let out = env::var("OUT_DIR").unwrap();

    let cuda_home = env::var("SPECIE_CUDA_HOME")
        .or_else(|_| env::var("CUDA_PATH"))
        .or_else(|_| env::var("CUDA_HOME"))
        .unwrap_or_else(|_| "/usr/local/cuda".to_string());
    let nvcc = env::var("SPECIE_NVCC").unwrap_or_else(|_| {
        let candidate = format!("{}/bin/nvcc", cuda_home);
        if Path::new(&candidate).exists() { candidate } else { "nvcc".to_string() }
    });
    let arch = env::var("SPECIE_CUDA_ARCH").unwrap_or_else(|_| "sm_90".to_string());

    let lib = format!("{}/libgpuntt.a", out);
    let mut objs = Vec::new();
    for src in ["cuda/merkle_lib.cu"] {
        let stem = src.rsplit('/').next().unwrap().trim_end_matches(".cu");
        let obj = format!("{}/{}.o", out, stem);
        let st = Command::new(&nvcc)
            .args(["-O3", &format!("-arch={}", arch), "-Xcompiler", "-fPIC", "-c", src, "-o", &obj])
            .status()
            .unwrap_or_else(|e| panic!("failed to run nvcc ({}): {}", nvcc, e));
        assert!(st.success(), "nvcc failed on {}", src);
        objs.push(obj);
        println!("cargo:rerun-if-changed={}", src);
    }
    let mut ar = Command::new("ar");
    ar.args(["crus", &lib]);
    for o in &objs {
        ar.arg(o);
    }
    assert!(ar.status().expect("ar").success());

    println!("cargo:rustc-link-search=native={}", out);
    println!("cargo:rustc-link-lib=static=gpuntt");
    println!("cargo:rustc-link-search=native={}/lib64", cuda_home);
    println!("cargo:rustc-link-lib=dylib=cudart");
    println!("cargo:rerun-if-changed=cuda/gen_consts_m.h");
    println!("cargo:rerun-if-env-changed=SPECIE_CUDA_HOME");
    println!("cargo:rerun-if-env-changed=SPECIE_NVCC");
    println!("cargo:rerun-if-env-changed=SPECIE_CUDA_ARCH");
}
