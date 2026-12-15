//! No-wrap margin guard for the block AIR's counter and occupancy accumulators.
//! Six columns (TXIDX, TXEND, VSACC, SEGACC, NINACC, RELACC) share one recurrence: zero on the first
//! row, `next = cur + increment` at a segment end, `next = cur` otherwise. Over field elements this is
//! an integer count only if the total stays below p. TXIDX and TXEND have Lean range proofs; the other
//! four are bounded here by hand derivation from the constraints.
//! The VSACC bound is structural: every delete, output and trailing bridge segment consumes the same
//! segment budget that bounds the number of transaction ends, so the sum of vsize is bounded by bytes
//! per segment times segments. The test recomputes it from the live wire-size constants and fails if
//! it approaches p. It checks the arithmetic given that premise; it executes no constraints and does
//! not prove the premise, so a pass is not a no-wrap proof for the four accumulators.

use specie_prover::state_machine::{
    BODY_FRAMING_BYTES, COINBASE_OUTPUT_VBYTES, MAXCB, MAX_INPUTS, MAX_OUTPUTS, RELEASE_VBYTES,
    SIG_CLASSES, WIRE_FIXED, WIRE_LOCK_EXTRA, WIRE_PER_INPUT, WIRE_PER_OUTPUT, WIRE_V3_EXTRA,
};

const P: u64 = 2_130_706_433;
/// Maximum segment count of a block body for a signature class (8 * class - 1).
fn max_segs(class: u64) -> u64 {
    8 * class - 1
}
/// Widest per-transaction vsize the input and output caps allow.
fn max_tx_vsize() -> u64 {
    WIRE_FIXED
        + WIRE_LOCK_EXTRA.max(WIRE_V3_EXTRA)
        + WIRE_PER_INPUT * MAX_INPUTS as u64
        + WIRE_PER_OUTPUT * MAX_OUTPUTS as u64
}

/// Structural upper bound on the sum of vsize for a trace of segs segments.
fn structural_vsacc_bound(segs: u64) -> u64 {
    let per_seg = WIRE_PER_INPUT
        .max(WIRE_PER_OUTPUT)
        .max(WIRE_LOCK_EXTRA)
        .max(WIRE_V3_EXTRA);
    let fixed_amortised_x2 = WIRE_FIXED;
    per_seg * segs + fixed_amortised_x2 * segs / 2
}

#[test]
fn the_loose_product_is_below_p_for_the_release_cap() {
    let loose = max_segs(*SIG_CLASSES.last().unwrap()) * ((1u64 << 18) - 1);
    assert!(loose < P, "the release's coarse counter bound reaches the field modulus: {loose} >= {P}");
    println!("coarse product = {loose} < p = {P}; margin {}", P - loose);
}

#[test]
fn structural_bounds_are_far_below_p_at_every_class() {
    let max_tx = max_tx_vsize();
    assert!(max_tx <= (1 << 18) - 1, "a per-tx vsize {max_tx} exceeds the 18-bit weld at block_tx24.rs:4247");
    for &class in SIG_CLASSES.iter() {
        let segs = max_segs(class);
        let txidx = segs + 1;
        let txend = segs + 1;
        let vsacc = structural_vsacc_bound(segs) + max_tx;
        let segacc = 6 * segs + 6;
        let ninacc = segs + 1;
        let relacc = segs + 1;
        let coinbase = MAXCB as u64 * COINBASE_OUTPUT_VBYTES;
        let payload = BODY_FRAMING_BYTES + coinbase + vsacc + RELEASE_VBYTES * relacc;
        for (name, v) in [
            ("TXIDX", txidx),
            ("TXEND", txend),
            ("VSACC", vsacc),
            ("SEGACC", segacc),
            ("NINACC", ninacc),
            ("RELACC", relacc),
            ("payload_len weld", payload),
        ] {
            assert!(
                v < P,
                "class {class}: {name} structural maximum {v} is not below p = {P} — the no-wrap \
                 argument has been invalidated by a constant change"
            );
            assert!(
                v < P / 4,
                "class {class}: {name} maximum {v} has risen past p/4 — the margin is gone; derive the \
                 bound again before shipping the change that did this"
            );
        }
        println!(
            "class {class:4}: segs ≤ {segs:5}  TXIDX/TXEND ≤ {txidx:5}  NINACC/RELACC ≤ {ninacc:5}  \
             SEGACC ≤ {segacc:6}  VSACC ≤ {vsacc:9}  payload_len ≤ {payload:9}  (p = {P}, margin {:.0}x)",
            P as f64 / payload as f64
        );
    }
}

#[test]
fn the_per_increment_weld_is_what_bounds_one_tx() {
    assert_eq!(MAX_INPUTS, 32);
    assert_eq!(MAX_OUTPUTS, 32);
    let by_caps = max_tx_vsize();
    let by_weld = (1u64 << 18) - 1;
    assert!(by_caps < by_weld, "the input/output caps ({by_caps}) must be the tighter of the two, not the weld ({by_weld})");
    println!("per-tx vsize ≤ {by_caps} by the input/output caps, ≤ {by_weld} by the 18-bit weld");
}
