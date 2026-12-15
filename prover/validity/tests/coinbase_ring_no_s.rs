//! Tests that the block AIR's coinbase segment does not touch the spendable state S, because the
//! coinbase enters the ring instead. A coinbase-only block must leave the root unchanged and still
//! verify. Also checks that absent public inputs (the second coinbase commitment when there is a
//! single output, and the spent coin input when there is no active spend) are pinned to zero, and
//! that a forged coinbase commitment is rejected. Run with --release.

use p3_field::AbstractField;
use p3_uni_stark::{check_constraints, prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};
mod common;

fn w(seed: u32) -> Word12 {
    core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1)))
}

#[test]
fn coinbase_only_block_leaves_s_unchanged() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;

    let mut segs = vec![Seg {
        op: Op::CoinbaseInsert,
        amount: emission,
        owner: w(0x1),
        salt: block::standalone_cb_salt(&c, 0),
    }];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);

    assert_eq!(r_new.to_vec(), r_old.to_vec(), "coinbase-only block must leave the state tree unchanged (coinbase → ring, not S)");

    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, _vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&_vk)).expect("coinbase-only block proof verifies (coinbase routed to the ring, ΣACB==emission still holds)");
    println!("coinbase-only block OK: R′ == R (coinbase excluded from S), proof verifies");
}

#[test]
fn two_output_coinbase_folds_both_to_ring() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;
    let (a0, a1) = (40_000_000u64, 10_000_000u64);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: a0, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::CoinbaseInsert, amount: a1, owner: w(0x2), salt: block::standalone_cb_salt(&c, 1) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().enumerate()
        .map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op }).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    assert_eq!(r_new.to_vec(), r_old.to_vec(), "both coinbase outputs enter the ring, not S ⇒ R′==R");

    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    assert_eq!(pis[block::PI_HAS2], F::one(), "has2 PI set for a 2-output coinbase");
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk))
        .expect("2-output coinbase verifies: both → ring, ΣACB==emission, ccb1/has2 bound");
    println!("2-output coinbase OK: both outputs → ring (R′==R), ΣACB==emission, proof verifies");
}

#[test]
fn three_output_coinbase_is_unprovable() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 60_000_000u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: 20_000_000, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::CoinbaseInsert, amount: 20_000_000, owner: w(0x2), salt: block::standalone_cb_salt(&c, 1) },
        Seg { op: Op::CoinbaseInsert, amount: 20_000_000, owner: w(0x3), salt: block::standalone_cb_salt(&c, 2) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().enumerate()
        .map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op }).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    common::assert_constraint_rejected(
        "a 3-output coinbase (> MAXCB=2) MUST be rejected (SCB2 pinned to seg 1)",
        common::constraint_outcome(&air, &trace, &pis),
    );
    println!("SOUNDNESS OK: 3-output coinbase rejected (>MAXCB)");
}

#[test]
fn forged_ccb1_is_unprovable() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: 40_000_000, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::CoinbaseInsert, amount: 10_000_000, owner: w(0x2), salt: block::standalone_cb_salt(&c, 1) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().enumerate()
        .map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op }).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let mut forged = pis.clone();
    forged[block::PI_CCB1] += F::one();
    let rejected = common::constraint_rejects(&air, &trace, &forged);
    assert!(rejected, "a forged ccb1 (≠ commit(seg 1)) MUST be rejected (the SCB2·sc1 ccb1 weld) — else mint at maturity");
    println!("SOUNDNESS OK: forged ccb1 rejected (no fabricated coin into the ring)");
}

#[test]
fn absent_ccb1_pi_must_be_zero() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;
    let mut segs = vec![Seg {
        op: Op::CoinbaseInsert,
        amount: emission,
        owner: w(0x1),
        salt: block::standalone_cb_salt(&c, 0),
    }];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    assert_eq!(pis[block::PI_HAS2], F::zero(), "fixture precondition: a one-output coinbase has has2 = 0");
    assert!(
        pis[block::PI_CCB1..block::PI_CCB1 + specie_prover::poseidon2_w24::N2].iter().all(|x| *x == F::zero()),
        "fixture precondition: the honest prover already exports ZERO12 for an absent ccb1"
    );
    for k in 0..specie_prover::poseidon2_w24::N2 {
        let mut forged = pis.clone();
        forged[block::PI_CCB1 + k] += F::one();
        common::assert_rejects!(
            common::constraint_rejects(&air, &trace, &forged),
            "a nonzero ccb1 limb {k} with has2 = 0 MUST be rejected by (1 − has2)·ccb1 = 0"
        );
    }
    println!("ABSENT-PI OK: all 12 ccb1 limbs are pinned to zero when has2 = 0");
}

#[test]
fn absent_spent_cin_pi_must_be_zero() {
    use specie_prover::poseidon2_w24::N2;
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;

    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) }];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let scin_off = 5 * N2 + 6;
    assert!(pis[scin_off..scin_off + N2].iter().all(|x| *x == F::zero()),
        "fixture: the honest prover exports ZERO12 for spent_cin with no active spend");
    check_constraints(&air, &trace, &pis);
    for k in 0..N2 {
        let mut forged = pis.clone();
        forged[scin_off + k] += F::one();
        common::assert_rejects!(common::constraint_rejects(&air, &trace, &forged),
            "case 2: a nonzero spent_cin limb {k} with no active spend MUST be rejected by the ANYDEL pin");
    }

    let mut segs_i = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 0, owner: w(0x7), salt: w(0x8) },
        Seg { op: Op::OutputInsert, amount: 0, owner: w(0x9), salt: w(0xA) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_i, 0);
    let active_i = vec![true, false, false];
    let ops_i: Vec<Op> = segs_i.iter().map(|s| s.op).collect();
    let (trace_i, ri_old, ri_new) = block::build_trace_msgs_min_active(&c, depth, EMISSION_INITIAL, &segs_i, &[], 0, &active_i);
    let air_i = BlockAir { c: c.clone(), depth, segs: segs_i.len(), ops: ops_i, economics: true, derive_emission: true, height: 0 };
    let pis_i = block::public_inputs_msgs_active(&c, &ri_old, &ri_new, EMISSION_INITIAL, &segs_i, &[], &active_i);
    assert!(pis_i[scin_off..scin_off + N2].iter().all(|x| *x == F::zero()),
        "fixture: inactive deletes leave spent_cin at ZERO12 (the PI takes the first ACTIVE delete)");
    check_constraints(&air_i, &trace_i, &pis_i);
    let mut forged_i = pis_i.clone();
    forged_i[scin_off] += F::one();
    assert!(common::constraint_rejects(&air_i, &trace_i, &forged_i),
        "case 3: inactive delete positions do NOT excuse a nonzero spent_cin — the pin must still fire");

    let a_in = 500_000u64;
    let a_out = a_in - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs_a = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION_INITIAL, owner: w(0x11), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: w(0x12), salt: w(0x13) },
        Seg { op: Op::OutputInsert, amount: a_out, owner: w(0x14), salt: w(0x15) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs_a, 0);
    let active_a = vec![true, true, true];
    let ops_a: Vec<Op> = segs_a.iter().map(|s| s.op).collect();
    let (trace_a, ra_old, ra_new) = block::build_trace_msgs_min_active(&c, depth, EMISSION_INITIAL, &segs_a, &[], 0, &active_a);
    let air_a = BlockAir { c: c.clone(), depth, segs: segs_a.len(), ops: ops_a, economics: true, derive_emission: true, height: 0 };
    let pis_a = block::public_inputs_msgs_active(&c, &ra_old, &ra_new, EMISSION_INITIAL, &segs_a, &[], &active_a);
    let spent = &pis_a[scin_off..scin_off + N2];
    assert!(spent.iter().any(|x| *x != F::zero()),
        "fixture: an ACTIVE spend exports a real spent_cin, so the new pin is inert and the binding is what rejects");
    check_constraints(&air_a, &trace_a, &pis_a);
    let mut forged_a = pis_a.to_vec();
    forged_a[scin_off] += F::one();
    assert!(common::constraint_rejects(&air_a, &trace_a, &forged_a),
        "case 4: with an active spend a substituted spent_cin MUST still be rejected by scin·ia·(oo − spent_cin)");

    println!("ABSENT-PI OK: spent_cin pinned when no active spend (incl. inactive-delete layouts); binding intact when spent");
}

#[test]
fn coinbase_cannot_be_claimed_into_s() {
    use specie_prover::hash::commitment_of_12;
    use specie_prover::indexed_tree_w24::BlockStateTree;

    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;
    let salt = block::standalone_cb_salt(&c, 0);
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt }];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new_true) = block::build_trace(&c, depth, emission, &segs);
    assert_eq!(r_new_true.to_vec(), r_old.to_vec(), "true R′ excludes the coinbase");

    let cb_cm = commitment_of_12(&c, emission, &w(0x1), &salt);
    let mut tree = BlockStateTree::new(c.clone(), depth);
    tree.insert(cb_cm);
    tree.commit_block();
    let r_new_forged = tree.root();
    assert_ne!(r_new_forged.to_vec(), r_new_true.to_vec(), "forged R′ (coinbase in S) ≠ true R′ (excluded)");

    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis_forged = block::public_inputs(&c, &r_old, &r_new_forged, emission, &segs);
    let rejected = common::constraint_rejects(&air, &trace, &pis_forged);
    assert!(rejected, "claiming the coinbase entered S MUST be rejected — R′ is bound to the coinbase-excluded fold");
    println!("SOUNDNESS OK: coinbase cannot be claimed into S (forged R′ rejected)");
}
