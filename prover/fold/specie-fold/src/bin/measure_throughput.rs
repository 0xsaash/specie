//! Throughput probe for sizing a proving service: proves K full blocks concurrently and reports
//! aggregate wall-clock time and tx/s.
//! Each block proof already uses rayon across all cores, so K>1 oversubscribes the machine; the
//! probe shows whether extra concurrency buys throughput (memory-bandwidth headroom) or saturates.
//! The block class is the largest class of the consensus ladder.
//! Env: K = number of concurrent blocks (default 1).
//! Run: `SPECIE_FOLD_PROD=1 K=4 measure_throughput`.

use specie_fold::*;
use std::time::Instant;

fn main() {
    let k: usize = std::env::var("K").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let ntx = class_ntx(SIG_CLASSES[SIG_CLASSES.len() - 1]);
    let (b, q, p) = specie_fold::fri_params();
    println!("FRI blowup 2^{b} / {q}q / pow{p}; K={k} concurrent full blocks ({ntx} tx each)");

    let t = Instant::now();
    let handles: Vec<_> = (0..k)
        .map(|i| std::thread::spawn(move || {
            let s = Instant::now();
            let _ = make_real_wots_chain24_ntx(1, ntx);
            (i, s.elapsed().as_secs_f64())
        }))
        .collect();
    let mut per = Vec::new();
    for h in handles { per.push(h.join().unwrap()); }
    let wall = t.elapsed().as_secs_f64();

    let total_tx = k * ntx;
    let slowest = per.iter().map(|(_, s)| *s).fold(0.0_f64, f64::max);
    println!("K={k}: wall {wall:.1}s | slowest block {slowest:.1}s | {total_tx} tx | {:.1} tx/s", total_tx as f64 / wall);
}
