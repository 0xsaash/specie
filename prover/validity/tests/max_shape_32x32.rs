//! Checks that a genuine 32-input / 32-output transaction proves and verifies through the block AIR.
//! One conserving transaction exercises multi-input accumulation over 32 deletes, the fee weld at
//! the maximum shape, the output floor on all 32 outputs, amount canonicity and 32 membership folds.
//! This confirms the raised input and output caps hold end to end.

use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, standalone_cb_salt, BlockAir, Op, Seg, WIDTH};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL, FLOOR, MAX_INPUTS, MAX_OUTPUTS};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

#[test]
fn max_shape_32in_32out_proves() {
    assert_eq!(MAX_INPUTS, 32);
    assert_eq!(MAX_OUTPUTS, 32);
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = EMISSION_INITIAL;
    let mut r = SmallRng::seed_from_u64(0x32_32_32);

    let n_in = 32usize;
    let n_out = 32usize;
    let ins: Vec<u64> = (0..n_in).map(|_| 50_000_000u64).collect();
    let sin: u64 = ins.iter().sum();
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, n_in, n_out));
    let budget = sin - rfee;
    let per = budget / n_out as u64;
    assert!(per >= FLOOR, "each output must clear FLOOR");
    let mut outs: Vec<u64> = (0..n_out - 1).map(|_| per).collect();
    outs.push(budget - per * (n_out as u64 - 1));

    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) }];
    for a in &ins { segs.push(Seg { op: Op::InputDelete, amount: *a, owner: nd12(&mut r), salt: nd12(&mut r) }); }
    for a in &outs { segs.push(Seg { op: Op::OutputInsert, amount: *a, owner: nd12(&mut r), salt: nd12(&mut r) }); }
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    assert_eq!(segs.len(), 1 + 32 + 32);

    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let t0 = std::time::Instant::now();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let rows = trace.values.len() / WIDTH;
    let build_t = t0.elapsed();

    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let db = rows.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);

    let t1 = std::time::Instant::now();
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    let prove_t = t1.elapsed();
    let ok = verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok();

    eprintln!(
        "32-in/32-out block: {} segs, {rows} rows x {WIDTH} cols | Σin={sin} fee={rfee} \
         | build {:.2}s prove {:.2}s | verify {}",
        segs.len(), build_t.as_secs_f64(), prove_t.as_secs_f64(), if ok { "OK" } else { "FAIL" }
    );
    assert!(ok, "a genuine 32-in/32-out transaction must prove and verify");
}
