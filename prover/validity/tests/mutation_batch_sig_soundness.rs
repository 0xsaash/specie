//! Soundness negative for the signature layer, checked with native `check_constraints`
//! (row-by-row evaluation, no FRI proving). It uses the composed sigs-native AIR
//! `block_wots24::BlockWotsAir` (block transition plus batched WOTS verification), whose
//! owner_digest is welded to the root set of the inline auth paths.
//! A forged signature must violate the constraints. The negative discriminates: neutralizing the
//! root-set to owner_digest weld makes the forged signature accepted. Run with --release.

#![recursion_limit = "256"]
mod common;
use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{public_inputs_msgs, standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::air::block_wots24::{build_trace_wots, spend_owner_root_degenerate, BlockWotsAir};
use specie_prover::air::multi_wots_batch24 as mb;
use specie_prover::dummy_bridge_chain::valid_digits;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::wots_w24::{chain, KpSeed, CHAINS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

fn wots_constraints_hold(segs: &[Seg], sigma: [Word12; CHAINS], digits: [u32; CHAINS], kp: KpSeed, emission: u64) -> common::Outcome {
    let c = Consts24::frozen();
    let depth = 14usize;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let sigmas = vec![sigma];
    let digits_v = vec![digits];
    let kps = vec![kp];
    let (trace, r_old, r_new) = build_trace_wots(&c, depth, emission, segs, &sigmas, &digits_v, &kps);
    let n_tx = 1usize;
    let air = BlockWotsAir {
        inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 },
        n_tx,
    };
    let msgs = vec![mb::sig_message(&c, &digits)];
    let pis = public_inputs_msgs(&c, &r_old, &r_new, emission, segs, &msgs);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn bad_signature_rejected_mutation_proven() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut r = SmallRng::seed_from_u64(0x24_B0C5);

    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let digits = valid_digits(&mut r);
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, digits[i]));
    let ed = spend_owner_root_degenerate(&c, &sigma, &digits, &kp);

    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: ed, salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];

    common::assert_proves("a valid sigs-native block must satisfy the constraints (control)", wots_constraints_hold(&segs, sigma, digits, kp, emission));

    let mut bad = sigma;
    bad[0][0] += F::one();
    common::assert_constraint_rejected("a forged signature (root ≠ owner) must be REJECTED (owner weld)", wots_constraints_hold(&segs, bad, digits, kp, emission));
}
