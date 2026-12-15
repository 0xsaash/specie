//! Tests the integrated width-24 block-transition AIR (`block_tx24`) at N2=12: one proof composing
//! conservation, old and new membership folds, the op digest, R_prev and the fee-model economics.
//! It proves the transition R to R' and checks that a wrong R', a wrong emission, or a wrong R
//! public input each fails verification. Run with --release.

use p3_field::AbstractField;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

#[test]
fn w24_block_integrated() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let mut r = SmallRng::seed_from_u64(0xB10C_24);
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    assert_eq!(rfee, 1, "1-in/1-out realized fee at the genesis baseFee");
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);

    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();

    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "valid width-24 block (R→R' + fee-model economics) must verify"
    );

    let rebuild = || block::build_trace(&c, depth, emission, &segs).0;
    let mut bad = pis.clone();
    bad[N2] += F::one();
    let p = prove_with_preprocessed(&cfg, &air, rebuild(), &bad, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &p, &bad, Some(&vk)).is_err(), "wrong R' must be unprovable");
    let mut bad2 = pis.clone();
    bad2[2 * N2] += F::one();
    let p = prove_with_preprocessed(&cfg, &air, rebuild(), &bad2, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &p, &bad2, Some(&vk)).is_err(), "wrong emission must be unprovable");
    let mut bad3 = pis.clone();
    bad3[0] += F::one();
    let p = prove_with_preprocessed(&cfg, &air, rebuild(), &bad3, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &p, &bad3, Some(&vk)).is_err(), "wrong R must be unprovable");
}
