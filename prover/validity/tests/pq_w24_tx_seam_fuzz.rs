//! Invalid-region differential fuzzer for `block_tx24` at the wire-to-proof seam.
//!
//! Sweeps generated blocks, valid and invalid, across the validity boundary and asserts:
//!   * liveness: every valid block proves under `block_tx24`;
//!   * soundness: every invalid block fails to prove;
//!   * seam: for every provable block, the executionRoot bound by the proof (the circuit-enforced
//!     op-digest public input) equals `exec_root_w24::exec_digest_12_txbound(ops)`, the consumer
//!     function the node uses to recompute executionRoot from the decoded payload.
//! The seam check catches a consumer and circuit that agree with each other but not with the
//! intended digest (for example Merkle root versus MD-fold, or a dropped tx_index).
//! Related fixed case: `pq_w24_exec_digest_vs_circuit.rs`. Run with `--release`.
//! Height 0 and v1 ops only; bridge ops are excluded from the fold by the preprocessed pin.

mod common;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{
    block_tx_dig_seeds, build_trace_expiry, public_inputs_msgs, standalone_cb_salt, BlockAir, Op, Seg,
};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::config::{make_config, V3Config};
use specie_prover::exec_root::exec_root_w24::exec_digest_12_txbound;
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, FLOOR};
use p3_field::AbstractField;

const DEPTH: usize = 30;
const A_MAX: u64 = 0xFFFF_FFFF;
const WIDE_FEE_MAX: u64 = A_MAX;
const WIDE_EXPIRY: u64 = 1_000_000;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

struct Case {
    segs: Vec<Seg>,
    msgs: Vec<Word12>,
    txfe: Vec<(u64, u64)>,
    emission: u64,
}

fn msgs_of(c: &Consts24, segs: &[Seg], txfe: &[(u64, u64)]) -> Vec<Word12> {
    let seeds = block_tx_dig_seeds(c, segs, txfe);
    let mut msgs = Vec::new();
    let mut cur_tx: isize = -1;
    let mut prev_del = false;
    for s in segs {
        if s.op == Op::InputDelete {
            if !prev_del {
                cur_tx += 1;
            }
            msgs.push(tx_message(c, &seeds[cur_tx as usize]));
            prev_del = true;
        } else {
            prev_del = false;
        }
    }
    msgs
}

fn ops_of(c: &Consts24, segs: &[Seg]) -> Vec<(u32, u32, u32, Word12)> {
    let slots = specie_prover::air::block_tx24::last_trace_slots();
    assert_eq!(slots.len(), segs.len(), "ops_of reads the slots of the trace just built");
    let mut ops = Vec::new();
    let mut prev_del = false;
    let mut txi = 0u32;
    for (si, s) in segs.iter().enumerate() {
        let is_del = s.op == Op::InputDelete;
        if is_del && !prev_del {
            txi += 1;
        }
        prev_del = is_del;
        let (t, com) = match s.op {
            Op::InputDelete => (0u32, commitment_of_12(c, s.amount, &s.owner, &s.salt)),
            Op::OutputInsert => (1, commitment_of_12(c, s.amount, &s.owner, &s.salt)),
            Op::MaturedCoinbaseInsert => (2, commitment_of_12(c, s.amount, &s.owner, &s.salt)),
            Op::CoinbaseInsert => continue,
            _ => continue,
        };
        ops.push((t, txi, slots[si], com));
    }
    ops
}

fn gen_valid(seed: u64, c: &Consts24, n_tx: usize, n_in: usize) -> Case {
    let mut r = SmallRng::seed_from_u64(seed);
    let emission = 50u64;
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(c, 0) }];
    let mut txfe = Vec::new();
    for _ in 0..n_tx {
        let a = 50_000u64 + (r.random::<u32>() as u64 % 50_000);
        let total = a * n_in as u64;
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, n_in, 1));
        let out = total - rfee;
        for _ in 0..n_in {
            segs.push(Seg { op: Op::InputDelete, amount: a, owner: nd12(&mut r), salt: nd12(&mut r) });
        }
        segs.push(Seg { op: Op::OutputInsert, amount: out, owner: nd12(&mut r), salt: nd12(&mut r) });
        txfe.push((WIDE_FEE_MAX, WIDE_EXPIRY));
    }
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let msgs = msgs_of(c, &segs, &txfe);
    Case { segs, msgs, txfe, emission }
}

fn gen_invalid(seed: u64, c: &Consts24) -> (Case, &'static str) {
    let mut case = gen_valid(seed, c, 1, 2);
    let out_idx = case.segs.iter().position(|s| s.op == Op::OutputInsert).unwrap();
    let mut r = SmallRng::seed_from_u64(seed ^ 0xABCD);
    let why = match seed % 4 {
        0 => {
            case.segs[out_idx].amount += 1;
            "non_conserving"
        }
        1 => {
            case.segs[0].amount += 1;
            "coinbase_emission"
        }
        2 => {
            case.segs[0].salt = nd12(&mut r);
            "coinbase_salt"
        }
        _ => {
            let a = 50_000_000u64;
            let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 2));
            let dust = 1000u64;
            let big = a - rfee - dust;
            case.segs = vec![
                Seg { op: Op::CoinbaseInsert, amount: case.emission, owner: nd12(&mut r), salt: standalone_cb_salt(c, 0) },
                Seg { op: Op::InputDelete, amount: a, owner: nd12(&mut r), salt: nd12(&mut r) },
                Seg { op: Op::OutputInsert, amount: big, owner: nd12(&mut r), salt: nd12(&mut r) },
                Seg { op: Op::OutputInsert, amount: dust, owner: nd12(&mut r), salt: nd12(&mut r) },
            ];
            let _ = FLOOR;
            case.txfe = vec![(WIDE_FEE_MAX, WIDE_EXPIRY)];
            case.msgs = msgs_of(c, &case.segs, &case.txfe);
            "sub_floor"
        }
    };
    (case, why)
}

fn prove_and_op_digest(c: &Consts24, case: &Case) -> Option<Word12> {
    let c = c.clone();
    let segs = case.segs.clone();
    let msgs = case.msgs.clone();
    let txfe = case.txfe.clone();
    let emission = case.emission;
    std::panic::catch_unwind(move || {
        let cfg = make_config();
        let h = DEPTH + 2;
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let (trace, r_old, r_new) = build_trace_expiry(&c, DEPTH, emission, &segs, &msgs, 0, &[], &txfe, 0);
        let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        let db = ((segs.len() * h).next_power_of_two()).trailing_zeros() as usize;
        let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
        let pis = public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
        let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
        if verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok() {
            let od: Word12 = core::array::from_fn(|i| pis[3 * N2 + 6 + i]);
            Some(od)
        } else {
            None
        }
    })
    .unwrap_or(None)
}

#[test]
fn seam_valid_blocks_prove_and_match_consumer_digest() {
    let c = Consts24::frozen();
    for seed in 0..8u64 {
        let n_tx = 1 + (seed as usize % 2);
        let n_in = 1 + (seed as usize % 3);
        let case = gen_valid(seed, &c, n_tx, n_in);
        let od = prove_and_op_digest(&c, &case)
            .unwrap_or_else(|| panic!("VALID block (seed {seed}, {n_tx} tx, {n_in} in) must PROVE (liveness)"));
        let consumer = exec_digest_12_txbound(&c, &ops_of(&c, &case.segs));
        assert_eq!(
            od, consumer,
            "SEAM (seed {seed}): the executionRoot the proof binds (op-digest PI) MUST equal the consumer \
             MD-fold exec_digest_12_txbound. A mismatch is the executionRoot-structure divergence class."
        );
    }
}

#[test]
fn seam_invalid_blocks_rejected() {
    let c = Consts24::frozen();
    for seed in 0..8u64 {
        let (case, why) = gen_invalid(seed, &c);
        common::assert_unprovable!(
            prove_and_op_digest(&c, &case).is_some(),
            "INVALID block (seed {seed}, {why}) must be UNPROVABLE (soundness)"
        );
    }
}

#[test]
#[ignore]
fn seam_deep_sweep() {
    let c = Consts24::frozen();
    for seed in 0..40u64 {
        let case = gen_valid(seed, &c, 1 + (seed as usize % 2), 1 + (seed as usize % 4));
        let od = prove_and_op_digest(&c, &case).unwrap_or_else(|| panic!("VALID seed {seed} must PROVE"));
        assert_eq!(od, exec_digest_12_txbound(&c, &ops_of(&c, &case.segs)), "SEAM seed {seed}");
        let (bad, why) = gen_invalid(seed, &c);
        common::assert_unprovable!(prove_and_op_digest(&c, &bad).is_some(), "INVALID seed {seed} ({why}) must be UNPROVABLE");
    }
}
