//! Checks that the bridged release bakes into a uniform op-slot and per-block bridge aggregate.
//! This is the shape the production fold VK uses (the release sample is the bridged variant), so a
//! passing run means the fold VK only has to re-derive its fixed point over this aggregate VK.
//! Run with `--release`.

use specie_fold::testkit::{
    make_one_composed_lock24, make_one_composed_register24, make_one_composed_release24_bridged,
    wrap_bridge_aggregate_uniform, wrap_uniform_op,
};
use p3_koala_bear::KoalaBear;
use specie_prover::poseidon2_w24::ZERO12;

#[test]
fn bridged_release_bakes_into_uniform_aggregate() {
    let lock_s = make_one_composed_lock24().0;
    let reg_s = make_one_composed_register24().0;
    let (rel_w, null_old, _null_new, reg_old, _reg_new, _bd) = make_one_composed_release24_bridged();
    let reg_in: [KoalaBear; 12] = core::array::from_fn(|i| reg_old[i]);
    let null_in: [KoalaBear; 12] = core::array::from_fn(|i| null_old[i]);

    let slot0 = wrap_uniform_op(&lock_s, &rel_w, &reg_s, 3, &rel_w.1, &reg_in, &null_in, &ZERO12);
    let slot1 = wrap_uniform_op(&lock_s, &rel_w, &reg_s, 1, &rel_w.1, &reg_in, &null_in, &ZERO12);
    let agg = wrap_bridge_aggregate_uniform(&[slot0, slot1]);
    agg.0.verify(agg.1).expect("bridged uniform aggregate must verify");
    eprintln!("BRIDGED AGGREGATE: bridged release baked into uniform op-slot + aggregate ✓");
}
