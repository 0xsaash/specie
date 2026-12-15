//! Measures the proving cost of each bridge op slot, which sizes K (bridge ops per block).
//! A release verifies a foreign aggregate STARK in-circuit (recursive FRI verification, hash-bound);
//! a lock or register is a registry-tree update with no foreign proof. The test times each slot's
//! build and prove and reports the release/lock ratio.
//! Caveats: it times build plus prove, while production bakes the circuit once; and it uses the
//! testkit FRI config, so at production FRI the release/lock gap widens (numbers are a lower bound).
//! Run: cargo test --release --test bridge_op_slot_cost -- --nocapture

use specie_fold::testkit::{
    make_one_composed_lock24, make_one_composed_register24, make_one_composed_release24_bridged,
};
use std::time::Instant;

#[test]
fn bridge_op_slot_proving_cost() {
    let t = Instant::now();
    let _lock = make_one_composed_lock24();
    let lock = t.elapsed();

    let t = Instant::now();
    let _reg = make_one_composed_register24();
    let reg = t.elapsed();

    let t = Instant::now();
    let _rel = make_one_composed_release24_bridged();
    let rel = t.elapsed();

    let ratio = rel.as_secs_f64() / lock.as_secs_f64();
    eprintln!("=== BRIDGE OP-SLOT build+prove cost (testkit FRI) ===");
    eprintln!("  LOCK      : {:>8.2} s  (registry credit — no foreign proof)", lock.as_secs_f64());
    eprintln!("  REGISTER  : {:>8.2} s  (registry insert — no foreign proof)", reg.as_secs_f64());
    eprintln!("  RELEASE   : {:>8.2} s  (registry debit + null insert + FOREIGN Pi_agg verified IN-CIRCUIT)", rel.as_secs_f64());
    eprintln!("  release/lock = {ratio:.2}x  <-- the foreign-STARK-verify tax per bridge-in op");
    eprintln!("  (K locks/registers per block: batchable in one trace ~= flat; K releases: ~{ratio:.1}x each, the real bridge-in ceiling)");

    assert!(rel > lock, "sanity: a release (foreign in-circuit verify) should cost more than a lock");
}
