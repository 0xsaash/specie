//! Checks whether the per-class block-wrap circuit can be cached, and how much memory it takes.
//! About 29% of the per-block IVC cost is spent rebuilding a circuit whose shape appears to depend
//! only on its size class. Two things must hold before a cache is sound:
//! (i) the circuit is bundle-independent: three class-128 builds (same bundle twice as a
//! determinism control, then a different block of the class) give equal verifier digests;
//! (ii) it fits: resident-set growth per circuit decides how many classes can be held.
//! Needs only the wrap builds, not the fold prover bake.

use specie_fold::*;
use specie_prover::wots_w24::{CHAINS, L, WW};
use std::time::Instant;

fn rss_gb() -> f64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmRSS:"))
                .and_then(|l| l.split_whitespace().nth(1))
                .and_then(|v| v.parse::<f64>().ok())
        })
        .map(|kb| kb / 1024.0 / 1024.0)
        .unwrap_or(f64::NAN)
}

fn main() {
    println!("== block-wrap cacheability + resident size (WW={WW}, L={L}, CHAINS={CHAINS}) ==\n");

    let n_txs = [class_ntx(128), class_ntx(128)];
    let t = Instant::now();
    let (blocks, _genesis, _tip) = {
        let _dom = fixture_trace_domain();
        make_real_wots_chain24_mixed(&n_txs)
    };
    println!("  block-gen (2 blocks)   : {:>8.2}s   rss {:.1} GB", t.elapsed().as_secs_f64(), rss_gb());
    println!("  the two blocks are DIFFERENT members of the same class (128)\n");

    let mut digests: Vec<(String, String)> = Vec::new();
    let base_rss = rss_gb();

    let t = Instant::now();
    let (da, _pa) = wrap_wots_class(128, &blocks[0]);
    let ra = rss_gb();
    println!("  build A (blocks[0])    : {:>8.2}s   2^{}   rss {:.1} GB  (+{:.1})",
             t.elapsed().as_secs_f64(), da.common.degree_bits(), ra, ra - base_rss);
    digests.push(("A blocks[0]".into(), specie_fold::fold_cache::verifier_sha256_hex(&da)));

    let t = Instant::now();
    let (db, _pb) = wrap_wots_class(128, &blocks[0]);
    let rb = rss_gb();
    println!("  build B (blocks[0])    : {:>8.2}s   2^{}   rss {:.1} GB  (+{:.1})",
             t.elapsed().as_secs_f64(), db.common.degree_bits(), rb, rb - ra);
    digests.push(("B blocks[0]".into(), specie_fold::fold_cache::verifier_sha256_hex(&db)));

    let t = Instant::now();
    let (dc, _pc) = wrap_wots_class(128, &blocks[1]);
    let rc = rss_gb();
    println!("  build C (blocks[1])    : {:>8.2}s   2^{}   rss {:.1} GB  (+{:.1})",
             t.elapsed().as_secs_f64(), dc.common.degree_bits(), rc, rc - rb);
    digests.push(("C blocks[1]".into(), specie_fold::fold_cache::verifier_sha256_hex(&dc)));

    println!("\n  ── verifier digests ──");
    for (label, h) in &digests {
        println!("    {:<14} {}", label, h);
    }

    let det = digests[0].1 == digests[1].1;
    let indep = digests[0].1 == digests[2].1;
    println!();
    println!("  determinism control (A == B)       : {}", if det { "PASS" } else { "FAIL" });
    println!("  bundle-independence (A == C)       : {}", if indep { "PASS" } else { "FAIL" });
    println!();
    if det && indep {
        println!("  VERDICT: the class-128 wrap circuit is BUNDLE-INDEPENDENT and cacheable.");
        println!("           A per-class cache is sound; the ~33s per-block rebuild is removable.");
    } else if det && !indep {
        println!("  VERDICT: deterministic but NOT bundle-independent -- something in the bundle");
        println!("           leaks into the circuit. A per-class cache would be UNSOUND as-is.");
    } else {
        println!("  VERDICT: not even deterministic for a fixed bundle. Investigate before caching.");
    }
    println!();
    println!("  resident cost of holding 3 wrap circuits: {:.1} GB total, ~{:.1} GB each",
             rc - base_rss, (rc - base_rss) / 3.0);
    println!("  `fold_cache` documents the fold prover key at ~40 GB; compare with the host's RAM.");
    std::hint::black_box((&da, &db, &dc));
}
