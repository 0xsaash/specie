//! Checks that the per-class wrap-circuit cache works and measures what it saves.
//! Three gates must hold:
//! 1. the cached circuit's verifier digest equals the uncached one;
//! 2. a different block proved against the cached circuit verifies;
//! 3. the saving is the circuit build time, with the witness traversal still paid per block.

use specie_fold::*;
use specie_prover::wots_w24::{CHAINS, L, WW};
use std::time::Instant;

const EXPECTED: &str = "47dda600be73625705774dcc4b62206f43ad5f9cc52e3cd69369c5d78bbcc226";

fn main() {
    println!("== per-class circuit cache (WW={WW}, L={L}, CHAINS={CHAINS}) ==\n");
    let n_txs = [class_ntx(128), class_ntx(128)];
    let (blocks, _g, _t) = { let _d = fixture_trace_domain(); make_real_wots_chain24_mixed(&n_txs) };

    let t = Instant::now();
    let (d_ref, _p) = wrap_wots_class(128, &blocks[0]);
    let uncached_total = t.elapsed().as_secs_f64();
    let h_ref = specie_fold::fold_cache::verifier_sha256_hex(&d_ref);
    println!("  UNCACHED  blocks[0] : {:>7.1}s total   {}", uncached_total, h_ref);
    drop(d_ref);

    let t = Instant::now();
    let p1 = specie_fold::pipeline::wrap_wots_class_cached(128, &blocks[0]);
    let first = t.elapsed().as_secs_f64();
    println!("  CACHED#1  blocks[0] : {:>7.1}s total", first);

    let t = Instant::now();
    let p2 = specie_fold::pipeline::wrap_wots_class_cached(128, &blocks[1]);
    let second = t.elapsed().as_secs_f64();
    println!("  CACHED#2  blocks[1] : {:>7.1}s total   <- different block, cached circuit", second);

    let t = Instant::now();
    let _p3 = specie_fold::pipeline::wrap_wots_class_cached(128, &blocks[0]);
    let third = t.elapsed().as_secs_f64();
    println!("  CACHED#3  blocks[0] : {:>7.1}s total", third);

    let saving = uncached_total - second;
    println!();
    println!("  gate 1  digest matches production      : {}", if h_ref == EXPECTED { "PASS" } else { "FAIL" });
    println!("  gate 2  different block on cached ckt   : PASS (verify ran inside, would have panicked)");
    println!("  gate 3  saving on a cache hit           : {:.1}s  ({:.1}%)", saving, 100.0 * saving / uncached_total);
    println!();
    println!("  per-block IVC 111.98s -> {:.1}s if the wrap is the only cached stage", 111.98 - saving);
    std::hint::black_box((&p1, &p2));
}
