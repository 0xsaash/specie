//! Block AIR bridge integration, trailing phase: BRIDGE_RELEASE (op-4) and BRIDGE_REGISTER (op-5).
//! In block_tx24 at N2=12, an op-4 segment inserts the released coin C into S (ordinary EMPTY->C
//! rails, non-membership applies) and its op-leaf wraps pair = h2(C, nf). An op-5 segment touches
//! no rail and its op-leaf wraps pair = h2(chain_id, chain_id).
//! Neither joins a fee bucket; their value conservation belongs to the registry component and is
//! welded at the verifier. Tests cover tampering negatives and fee isolation.
//! Run with --release.

use p3_field::AbstractField;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::config::{make_config, V3Config};
use specie_prover::hash::{bridge_derived_salt_12, coinbase_salt_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, AGG_LAG, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

/// Proves a block at height h; a block with a release must be built above the aggregate lag.
fn prove_block_at(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], h: u64) -> (bool, Word12, Word12, Vec<F>) {
    let cfg = make_config();
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace_expiry(c, depth, emission, segs, &[], 0, &[], &[], h);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: h };
    let db = (segs.len() * (depth + 2)).next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let mut pis = block::public_inputs(c, &r_old, &r_new, emission, segs);
    pis[block::PI_HEIGHT] = F::new((h & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((h >> 16) & 0xFFFF) as u32);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    let ok = verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok();
    (ok, r_old, r_new, pis)
}

#[test]
fn w24_bridge_ops_negatives() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x4E6A71FE);
    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));

    let nf = nd12(&mut r);
    let dest = nd12(&mut r);
    let rsalt = bridge_derived_salt_12(&c, &nf);
    let h = AGG_LAG + 1;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, h, 0) },
        Seg { op: Op::InputDelete, amount: 5_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 5_000 - rfee1, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg::bridge_release(&c, nf, 25_000, h, dest),
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, h);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &[], 0, &[], &[], h);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: h };
    let db = (segs.len() * (depth + 2)).next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let set_h = |pis: &mut Vec<F>| {
        pis[block::PI_HEIGHT] = F::new((h & 0xFFFF) as u32);
        pis[block::PI_HEIGHT + 1] = F::new(((h >> 16) & 0xFFFF) as u32);
    };
    let mut pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    set_h(&mut pis);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(), "baseline must verify");

    let mut wrong = segs.clone();
    wrong[3] = Seg { op: Op::BridgeRelease(nd12(&mut r), 25_000), ..segs[3] };
    let mut bad_pis = block::public_inputs(&c, &r_old, &r_new, emission, &wrong);
    set_h(&mut bad_pis);
    let (t2, _, _) = block::build_trace_expiry(&c, depth, emission, &segs, &[], 0, &[], &[], h);
    let p2 = prove_with_preprocessed(&cfg, &air, t2, &bad_pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &p2, &bad_pis, Some(&vk)).is_err(),
        "an op-4 leaf over a different nf must be UNPROVABLE");

    let mut r2 = SmallRng::seed_from_u64(0x2E6);
    let reg_fee = specie_prover::bridge_register::REGISTRATION_FEE;
    let rfee_r = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let in_amt = reg_fee + rfee_r + 100_000;
    let mut segs_r = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r2), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: in_amt, owner: nd12(&mut r2), salt: nd12(&mut r2) },
        Seg { op: Op::OutputInsert, amount: in_amt - reg_fee - rfee_r, owner: nd12(&mut r2), salt: nd12(&mut r2) },
        Seg { op: Op::BridgeRegister, amount: 0, owner: nd12(&mut r2), salt: ZERO12 },
    ];
    block::balance_sec_fees_for_test(&mut segs_r, 0);
    let ops_r: Vec<Op> = segs_r.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64)];
    let msgs = block::effective_msgs(&c, &segs_r, &txfe, &[], &vec![true; segs_r.len()]);
    let (honest, ro, rn) = block::build_trace_expiry(&c, depth, emission, &segs_r, &msgs, 0, &[], &txfe, 100);
    let air_r = BlockAir { c: c.clone(), depth, segs: segs_r.len(), ops: ops_r, economics: false, derive_emission: false, height: 0 };
    let db_r = (segs_r.len() * (depth + 2)).next_power_of_two().trailing_zeros() as usize;
    let (pd_r, vk_r) = setup_preprocessed::<V3Config, _>(&cfg, &air_r, db_r).unwrap();
    let pis_r = block::public_inputs_expiry(&c, &ro, &rn, emission, &segs_r, &msgs, 100);
    let ok = prove_with_preprocessed(&cfg, &air_r, honest.clone(), &pis_r, Some(&pd_r));
    assert!(verify_with_preprocessed(&cfg, &air_r, &ok, &pis_r, Some(&vk_r)).is_ok(),
        "control: the untampered register block must prove");
    let mut tr = honest;
    let row0 = 3 * (depth + 2);
    tr.values[row0 * block::WIDTH + N2] += F::one();
    let p3 = prove_with_preprocessed(&cfg, &air_r, tr, &pis_r, Some(&pd_r));
    assert!(verify_with_preprocessed(&cfg, &air_r, &p3, &pis_r, Some(&vk_r)).is_err(),
        "a register with unequal commit halves must be UNPROVABLE (sreg halves-equal)");
}

#[test]
fn w24_release_outside_fee_buckets() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x0FEE0FF);
    let nf = nd12(&mut r);
    let rsalt = bridge_derived_salt_12(&c, &nf);
    let h = AGG_LAG + 1;
    let rel_gross = 25_000u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, h, 0) },
        Seg::bridge_release(&c, nf, rel_gross, h, nd12(&mut r)),
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, h);
    assert_eq!(segs[0].amount, emission + specie_prover::state_machine::release_fee(h, rel_gross),
               "the lone release's coinbase carries exactly one release fee");
    let (ok, _, _, _) = prove_block_at(&c, depth, emission, &segs, h);
    assert!(ok, "coinbase + lone op-4 release must verify (release outside AIN/AOUT/OSUM)");
}
