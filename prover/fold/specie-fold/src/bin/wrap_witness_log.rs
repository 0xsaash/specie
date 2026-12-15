//! Records the ordered (target, value) witness sequence of a class-128 wrap build and checks that
//! recording leaves the circuit unchanged (same verifier digest as without recording).
//! The recorded sequence is the specification a value-only witness pass must reproduce, in order,
//! for a per-class circuit cache to be sound. Exits non-zero if the digest differs.

use specie_fold::wrap::wit_log;
use specie_fold::*;
use specie_prover::wots_w24::{CHAINS, L, WW};
use std::time::Instant;

const EXPECTED_DIGEST: &str = "47dda600be73625705774dcc4b62206f43ad5f9cc52e3cd69369c5d78bbcc226";

fn main() {
    println!("== witness-order recording (WW={WW}, L={L}, CHAINS={CHAINS}) ==\n");
    let n_txs = [class_ntx(128), class_ntx(128)];
    let (blocks, _g, _t) = { let _d = fixture_trace_domain(); make_real_wots_chain24_mixed(&n_txs) };

    let t = Instant::now();
    let (d_off, _) = wrap_wots_class(128, &blocks[0]);
    let h_off = specie_fold::fold_cache::verifier_sha256_hex(&d_off);
    println!("  recording OFF : 2^{}  {:>6.1}s  {}", d_off.common.degree_bits(), t.elapsed().as_secs_f64(), h_off);

    wit_log::start();
    let t = Instant::now();
    let (d_on, _) = wrap_wots_class(128, &blocks[0]);
    let seq = wit_log::take().expect("recording was started");
    let h_on = specie_fold::fold_cache::verifier_sha256_hex(&d_on);
    println!("  recording ON  : 2^{}  {:>6.1}s  {}", d_on.common.degree_bits(), t.elapsed().as_secs_f64(), h_on);

    println!();
    println!("  digest unchanged by recording : {}", if h_off == h_on { "PASS" } else { "FAIL" });
    println!("  matches the production digest : {}", if h_on == EXPECTED_DIGEST { "PASS" } else { "FAIL (expected {EXPECTED_DIGEST})" });
    println!();
    println!("  recorded witness assignments : {}", seq.len());

    use plonky2::iop::target::Target as T;
    let idx: Vec<usize> = seq
        .iter()
        .map(|(t, _)| match t {
            T::VirtualTarget { index } => *index,
            _ => usize::MAX,
        })
        .collect();
    let monotonic = idx.windows(2).all(|w| w[0] < w[1]);
    let contiguous = idx.windows(2).all(|w| w[1] == w[0] + 1);
    println!("  target indices monotonic     : {}", monotonic);
    println!("  target indices contiguous    : {}", contiguous);
    if let (Some(f), Some(l)) = (idx.first(), idx.last()) {
        println!("  index range                  : {} .. {}", f, l);
    }
    println!();
    if h_off == h_on && h_on == EXPECTED_DIGEST {
        println!("  INCREMENT 1 GREEN. The witness order is now observable, the circuit is");
        println!("  unchanged, and {} assignments are the spec for the value-only pass.", seq.len());
    } else {
        println!("  INCREMENT 1 RED. Do not proceed to the refactor.");
        std::process::exit(1);
    }
}
