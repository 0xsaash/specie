//! Security test: the preprocessed (selector / op-structure) commitment is pinned to the AIR.
//! The verifier must re-derive the canonical preprocessed commitment from the AIR instead of
//! trusting the one in the proof; otherwise a prover could ship an arbitrary selector table and
//! mint or steal funds while still verifying.
//! The test proves a block under one op layout and verifies it against a layout with the
//! coinbase moved: same width, different preprocessed trace. Verification must be rejected with
//! a preprocessed mismatch, before any FRI or out-of-domain check runs.
//! Run with --release.

use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

#[test]
fn preprocessed_commitment_is_pinned() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let mut r = SmallRng::seed_from_u64(0x9E_4104);
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let ops_a: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);

    let air_a = BlockAir { c: c.clone(), depth, segs: segs.len(), ops: ops_a, economics: true, derive_emission: false, height: 0 };
    let (pd, vk_a) = setup_preprocessed::<V3Config, _>(&cfg, &air_a, db).unwrap();
    let proof = prove_with_preprocessed(&cfg, &air_a, trace, &pis, Some(&pd));

    assert!(
        verify_with_preprocessed(&cfg, &air_a, &proof, &pis, Some(&vk_a)).is_ok(),
        "honest block verifies against its canonical preprocessed"
    );

    let ops_b = vec![Op::InputDelete, Op::OutputInsert, Op::CoinbaseInsert];
    let air_b = BlockAir { c: c.clone(), depth, segs: segs.len(), ops: ops_b, economics: true, derive_emission: false, height: 0 };
    let (_pd_b, vk_b) = setup_preprocessed::<V3Config, _>(&cfg, &air_b, db).unwrap();
    assert!(
        verify_with_preprocessed(&cfg, &air_b, &proof, &pis, Some(&vk_b)).is_err(),
        "a proof whose preprocessed does not match the verifying AIR's canonical table must be rejected \
         (the preprocessed commitment is pinned)"
    );
}
