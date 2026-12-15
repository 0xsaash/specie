//! Measures block-STARK prove time per capacity class, the transaction-scaling part of proving.
//! Proves one representative full block per class under the active FRI configuration (set
//! SPECIE_FOLD_PROD=1 for the production parameters), with no wraps or fold, and prints a
//! per-class summary of transactions and build+prove time. It shows how proof time grows from
//! an empty block to a full one.

use specie_fold::*;
use std::time::Instant;

fn main() {
    let (b, q, p) = specie_fold::fri_params();
    println!("FRI: blowup 2^{b} / {q} queries / pow{p}");
    let mut rows = Vec::new();
    for &segs in &SIG_CLASSES {
        let ntx = class_ntx(segs);
        let t = Instant::now();
        let _ = make_real_wots_chain24_ntx(1, ntx);
        let total = t.elapsed();
        rows.push((segs, ntx, total));
        println!("  class {segs:>4}: {ntx:>4} tx, build+prove {total:?}");
    }
    println!("\n==== per-class summary (class : txs : build+prove) ====");
    for (segs, ntx, total) in &rows {
        println!("  {segs:>4} : {ntx:>4} tx : {:.1}s", total.as_secs_f64());
    }
}
