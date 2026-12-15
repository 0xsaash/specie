//! Consensus differential fuzzer: checks the Rust reference and the block AIR agree on random blocks.
//!
//! The block AIR and the C++ `ledger.hpp::validate` implement the same consensus rules; fixed vectors
//! alone do not show they agree on arbitrary blocks. A seeded generator emits blocks with a known
//! verdict: VALID (conserving, at least FLOOR, within caps, derived coinbase salt) or INVALID (exactly
//! one injected violation). Every valid block must prove (else a liveness hole) and every invalid one
//! must be rejected by the constraints (else a soundness hole). Generation is biased toward edges:
//! input/output counts at 1, 2 and the maximum, and segment counts that are a power of two.
//! Outcomes are kept distinct: construction refused, constraint rejected, proof rejected, unexpected
//! panic, proves. Only a constraint rejection counts for an invalid block. Run with `--release`.

mod common;
use common::*;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::bridge_register::REGISTRATION_FEE;
use specie_prover::poseidon2_w24::ZERO12;
use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL, F_FEE, FLOOR, MAX_INPUTS, MAX_OUTPUTS};

const DEPTH: usize = 14;

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

fn edge_count(r: &mut SmallRng, cap: usize) -> usize {
    match r.random::<u32>() % 5 {
        0 => 1,
        1 => 2,
        2 => cap,
        _ => 1 + (r.random::<u32>() as usize) % cap,
    }
}

fn split(r: &mut SmallRng, budget: u64, n: usize) -> Vec<u64> {
    if n == 1 { return vec![budget]; }
    let mut out = Vec::with_capacity(n);
    let mut sum = 0u64;
    for _ in 0..n - 1 {
        let part = FLOOR + (r.random::<u32>() % 5000) as u64;
        out.push(part);
        sum += part;
    }
    out.push(budget - sum);
    out
}

fn econ_for(seed: u64) -> (u64, u64) {
    const BASE_FEES: [u64; 4] = [F_FEE, 11, 137, 1000];
    let base_fee = BASE_FEES[(seed as usize) % BASE_FEES.len()];
    let emission = EMISSION_INITIAL >> ((seed / 4) % 4);
    (base_fee, emission)
}

fn push_tx(segs: &mut Vec<Seg>, r: &mut SmallRng, n_in: usize, n_out: usize, base_fee: u64) -> u64 {
    let ins: Vec<u64> = (0..n_in).map(|_| 50_000_000 + (r.random::<u32>() % 10_000_000) as u64).collect();
    let sin: u64 = ins.iter().sum();
    let sec = sec_fee(specie_prover::air::block_tx24::STANDALONE_HEIGHT, sin);
    let budget = sin - realized_fee(base_fee, vsize(1, n_in, n_out)) - sec;
    for a in &ins { segs.push(Seg { op: Op::InputDelete, amount: *a, owner: nd12(r), salt: nd12(r) }); }
    for a in split(r, budget, n_out) { segs.push(Seg { op: Op::OutputInsert, amount: a, owner: nd12(r), salt: nd12(r) }); }
    sec
}

fn gen_valid(seed: u64, c: &Consts24, shape: u8, base_fee: u64, emission: u64) -> Vec<Seg> {
    let mut r = SmallRng::seed_from_u64(seed);
    let mut segs = vec![Seg {
        op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(c, 0),
    }];
    let mut sec_total = 0u64;
    match shape {
        1 => {
            let target = [4usize, 8, 16, 32][(r.random::<u32>() as usize) % 4];
            sec_total += push_tx(&mut segs, &mut r, 1, target - 2, base_fee);
        }
        2 => {
            let n_tx = 2 + (r.random::<u32>() as usize) % 2;
            for _ in 0..n_tx {
                let (ni, no) = (1 + (r.random::<u32>() as usize) % 2, 1 + (r.random::<u32>() as usize) % 2);
                sec_total += push_tx(&mut segs, &mut r, ni, no, base_fee);
            }
        }
        _ => {
            let (ni, no) = (edge_count(&mut r, MAX_INPUTS), edge_count(&mut r, MAX_OUTPUTS));
            sec_total += push_tx(&mut segs, &mut r, ni, no, base_fee);
        }
    }
    segs[0].amount = emission + sec_total;
    segs
}

fn gen_invalid(seed: u64, c: &Consts24, base_fee: u64, emission: u64) -> (Vec<Seg>, &'static str) {
    let mut r = SmallRng::seed_from_u64(seed ^ 0x1_0000_0000);
    let mut segs = gen_valid(seed, c, 0, base_fee, emission);
    let out_idx = |segs: &[Seg]| segs.iter().position(|s| s.op == Op::OutputInsert);
    match seed % 5 {
        0 => {
            let i = out_idx(&segs).unwrap();
            segs[i].amount += 1;
            (segs, "non_conserving")
        }
        1 => {
            let a = 50_000_000u64;
            let rfee = realized_fee(base_fee, vsize(1, 1, 2));
            let dust = 1000u64;
            let big = a - rfee - dust;
            segs = vec![
                Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(c, 0) },
                Seg { op: Op::InputDelete, amount: a, owner: nd12(&mut r), salt: nd12(&mut r) },
                Seg { op: Op::OutputInsert, amount: big, owner: nd12(&mut r), salt: nd12(&mut r) },
                Seg { op: Op::OutputInsert, amount: dust, owner: nd12(&mut r), salt: nd12(&mut r) },
            ];
            (segs, "sub_floor")
        }
        2 => {
            segs[0].amount = emission + 1;
            (segs, "coinbase_emission")
        }
        3 => {
            segs[0].salt = nd12(&mut r);
            (segs, "coinbase_salt")
        }
        _ => {
            let a = 50_000_000u64;
            let n_in = MAX_INPUTS + 1;
            let sin = a * n_in as u64;
            let budget = sin - realized_fee(base_fee, vsize(1, n_in, 1));
            let mut s = vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(c, 0) }];
            for _ in 0..n_in { s.push(Seg { op: Op::InputDelete, amount: a, owner: nd12(&mut r), salt: nd12(&mut r) }); }
            s.push(Seg { op: Op::OutputInsert, amount: budget, owner: nd12(&mut r), salt: nd12(&mut r) });
            (s, "over_cap_inputs")
        }
    }
}

fn air_outcome(c: &Consts24, segs: &[Seg], base_fee: u64, emission: u64, prove: bool) -> Outcome {
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let (segs, c2) = (segs.to_vec(), c.clone());
    stage(&air, move || {
        let prev_bf = block::set_trace_base_fee(base_fee);
        let (trace, r_old, r_new) = block::build_trace(&c2, DEPTH, emission, &segs);
        block::set_trace_base_fee(prev_bf);
        (trace, block::public_inputs_fee(&c2, &r_old, &r_new, emission, base_fee, &segs))
    }, true, prove)
}

#[test]
fn differential_valid_blocks_prove() {
    let c = Consts24::frozen();
    for seed in 0..12u64 {
        let shape = (seed % 3) as u8;
        let (base_fee, emission) = econ_for(seed);
        let segs = gen_valid(seed, &c, shape, base_fee, emission);
        let o = air_outcome(&c, &segs, base_fee, emission, true);
        eprintln!("valid   seed {seed:2} shape {shape} segs {:3} -> {}", segs.len(), o.tag());
        assert_proves(&format!("VALID block (seed {seed}, shape {shape}, base_fee {base_fee}, emission {emission}, {} segs)", segs.len()), o);
    }
}

#[test]
fn differential_invalid_blocks_rejected() {
    let c = Consts24::frozen();
    for seed in 0..12u64 {
        let (base_fee, emission) = econ_for(seed);
        let twin = gen_valid(seed, &c, 0, base_fee, emission);
        assert_proves(&format!("control: honest twin of seed {seed}"), air_outcome(&c, &twin, base_fee, emission, false));
        let (segs, why) = gen_invalid(seed, &c, base_fee, emission);
        let o = air_outcome(&c, &segs, base_fee, emission, false);
        eprintln!("invalid seed {seed:2} {why:18} -> {}", o.tag());
        assert_constraint_rejected(&format!("INVALID block (seed {seed}, reason {why}, base_fee {base_fee}, emission {emission})"), o);
    }
}


fn gen_bridge_valid(seed: u64, c: &Consts24, base_fee: u64, emission: u64, v3: bool) -> (Vec<Seg>, Vec<Word12>, Vec<(u64, u64)>) {
    let mut r = SmallRng::seed_from_u64(seed ^ 0xB41D_9E51);
    let change = 100_000u64 + (seed % 7) * 10_000;
    let segs = if v3 {
        let rfee = realized_fee(base_fee, vsize(3, 1, 1));
        let a_in = REGISTRATION_FEE + rfee + change;
        let sec = sec_fee(specie_prover::air::block_tx24::STANDALONE_HEIGHT, a_in);
        vec![
            Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r), salt: standalone_cb_salt(c, 0) },
            Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: change - sec, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::BridgeRegister, amount: 0, owner: nd12(&mut r), salt: ZERO12 },
        ]
    } else {
        let rfee = realized_fee(base_fee, vsize(2, 1, 1));
        let a_lock = specie_prover::state_machine::MIN_LOCK_AMOUNT + (seed % 5) * 50_000;
        let a_in = a_lock + rfee + change;
        let sec = sec_fee(specie_prover::air::block_tx24::STANDALONE_HEIGHT, a_in);
        vec![
            Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r), salt: standalone_cb_salt(c, 0) },
            Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: change - sec, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 },
        ]
    };
    let txfe = vec![(realized_fee(base_fee, vsize(if v3 { 3 } else { 2 }, 1, 1)) + 10_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(c, &segs, &txfe);
    let msgs = vec![tx_message(c, &seeds[0])];
    (segs, msgs, txfe)
}

fn gen_bridge_invalid(seed: u64, c: &Consts24, base_fee: u64, emission: u64, v3: bool) -> (Vec<Seg>, Vec<Word12>, Vec<(u64, u64)>, &'static str) {
    let (mut segs, _, txfe) = gen_bridge_valid(seed, c, base_fee, emission, v3);
    let out_i = segs.iter().position(|s| s.op == Op::OutputInsert).unwrap();
    let why = if v3 {
        segs[out_i].amount += REGISTRATION_FEE;
        "reg_underburn"
    } else {
        let mut rr = SmallRng::seed_from_u64(seed ^ 0xB41D_9E51);
        let rfee = realized_fee(base_fee, vsize(2, 1, 1));
        let change = 100_000u64 + (seed % 7) * 10_000;
        let a_lock = specie_prover::state_machine::MIN_LOCK_AMOUNT - 1;
        let a_in = a_lock + rfee + change;
        let sec = sec_fee(specie_prover::air::block_tx24::STANDALONE_HEIGHT, a_in);
        segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut rr), salt: standalone_cb_salt(c, 0) },
            Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut rr), salt: nd12(&mut rr) },
            Seg { op: Op::OutputInsert, amount: change - sec, owner: nd12(&mut rr), salt: nd12(&mut rr) },
            Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut rr), salt: ZERO12 },
        ];
        "a_lock_below_minimum"
    };
    let seeds = block::block_tx_dig_seeds(c, &segs, &txfe);
    let msgs = vec![tx_message(c, &seeds[0])];
    (segs, msgs, txfe, why)
}

fn air_outcome_bridge(c: &Consts24, segs: &[Seg], msgs: &[Word12], txfe: &[(u64, u64)], base_fee: u64, emission: u64, prove: bool) -> Outcome {
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let (segs, msgs, txfe, c2) = (segs.to_vec(), msgs.to_vec(), txfe.to_vec(), c.clone());
    stage(&air, move || {
        let prev_bf = block::set_trace_base_fee(base_fee);
        let (trace, r_old, r_new) = block::build_trace_expiry(&c2, DEPTH, emission, &segs, &msgs, 0, &[], &txfe, 0);
        block::set_trace_base_fee(prev_bf);
        (trace, block::public_inputs_fee_msgs(&c2, &r_old, &r_new, emission, base_fee, &segs, &msgs))
    }, true, prove)
}

#[test]
fn differential_bridge_v2_v3() {
    let c = Consts24::frozen();
    for seed in 0..6u64 {
        let (base_fee, emission) = econ_for(seed);
        for v3 in [false, true] {
            let tag = if v3 { "v3-register" } else { "v2-lock" };
            let (segs, msgs, txfe) = gen_bridge_valid(seed, &c, base_fee, emission, v3);
            let o = air_outcome_bridge(&c, &segs, &msgs, &txfe, base_fee, emission, true);
            eprintln!("valid   {tag:11} seed {seed} -> {}", o.tag());
            assert_proves(&format!("VALID {tag} block (seed {seed}, base_fee {base_fee})"), o);
            let (segs, msgs, txfe, why) = gen_bridge_invalid(seed, &c, base_fee, emission, v3);
            let o = air_outcome_bridge(&c, &segs, &msgs, &txfe, base_fee, emission, false);
            eprintln!("invalid {tag:11} seed {seed} {why:18} -> {}", o.tag());
            assert_constraint_rejected(&format!("INVALID {tag} block (seed {seed}, reason {why}, base_fee {base_fee})"), o);
        }
    }
}

#[test]
#[ignore]
fn differential_deep_sweep() {
    let c = Consts24::frozen();
    for seed in 0..80u64 {
        let (base_fee, emission) = econ_for(seed);
        let segs = gen_valid(seed, &c, (seed % 3) as u8, base_fee, emission);
        assert_proves(&format!("VALID block seed {seed} (base_fee {base_fee}, emission {emission})"), air_outcome(&c, &segs, base_fee, emission, true));
        let (bad, why) = gen_invalid(seed, &c, base_fee, emission);
        assert_constraint_rejected(&format!("INVALID block seed {seed} ({why}, base_fee {base_fee}, emission {emission})"), air_outcome(&c, &bad, base_fee, emission, false));
    }
}


use p3_field::PrimeField32;

fn hex96(w: &Word12) -> String { w.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect() }

fn to_case_lines(segs: &[Seg], verdict: &str, reason: &str, out: &mut String) {
    out.push_str(&format!("CASE {verdict} {reason}\n"));
    let cb = &segs[0];
    out.push_str(&format!("COINBASE {} {} {}\n", cb.amount, hex96(&cb.owner), hex96(&cb.salt)));
    let n_in = segs.iter().filter(|s| matches!(s.op, Op::InputDelete | Op::InputDeleteLock)).count() as u32;
    let (mut next_in, mut next_out) = (0u32, n_in);
    let mut i = 1;
    while i < segs.len() {
        let mut version = 1;
        let mut ins = Vec::new();
        while i < segs.len() && matches!(segs[i].op, Op::InputDelete | Op::InputDeleteLock) {
            if segs[i].op == Op::InputDeleteLock { version = 2; }
            ins.push(&segs[i]); i += 1;
        }
        let mut outs = Vec::new();
        while i < segs.len() && segs[i].op == Op::OutputInsert { outs.push(&segs[i]); i += 1; }
        let mut a_lock = 0u64;
        let mut chain_id = ZERO12;
        if i < segs.len() && segs[i].op == Op::BridgeRegister { version = 3; i += 1; }
        if i < segs.len() && segs[i].op == Op::BridgeLock { version = 2; a_lock = segs[i].amount; chain_id = segs[i].owner; i += 1; }
        if ins.is_empty() { break; }
        out.push_str(&format!("TX {version}\n"));
        for s in ins { out.push_str(&format!("IN {} {} {} {}\n", s.amount, hex96(&s.owner), hex96(&s.salt), next_in)); next_in += 1; }
        for s in outs { out.push_str(&format!("OUT {} {} {} {}\n", s.amount, hex96(&s.owner), hex96(&s.salt), next_out)); next_out += 1; }
        if version == 2 { out.push_str(&format!("LOCK {} {} 7\n", a_lock, hex96(&chain_id))); }
    }
    out.push_str("END\n");
}

#[test]
#[ignore]
fn differential_dump_corpus() {
    let c = Consts24::frozen();
    let mut s = String::new();
    s.push_str(&format!("HEIGHT 0\nBASEFEE {BASE_FEE_GENESIS}\n"));
    for seed in 0..24u64 {
        let base_fee = econ_for(seed).0;
        s.push_str(&format!("HEIGHT 0\nBASEFEE {base_fee}\n"));
        let segs = gen_valid(seed, &c, (seed % 3) as u8, base_fee, EMISSION_INITIAL);
        to_case_lines(&segs, "valid", "-", &mut s);
        s.push_str(&format!("HEIGHT 0\nBASEFEE {base_fee}\n"));
        let (bad, why) = gen_invalid(seed, &c, base_fee, EMISSION_INITIAL);
        to_case_lines(&bad, "invalid", why, &mut s);
    }
    for seed in 0..6u64 {
        let base_fee = econ_for(seed).0;
        s.push_str(&format!("HEIGHT 0\nBASEFEE {base_fee}\n"));
        let (segs, _, _) = gen_bridge_valid(seed, &c, base_fee, EMISSION_INITIAL, true);
        to_case_lines(&segs, "valid", "v3_register", &mut s);
        s.push_str(&format!("HEIGHT 0\nBASEFEE {base_fee}\n"));
        let (segs, _, _, why) = gen_bridge_invalid(seed, &c, base_fee, EMISSION_INITIAL, true);
        to_case_lines(&segs, "invalid", why, &mut s);
    }
    for seed in 0..6u64 {
        let base_fee = econ_for(seed).0;
        s.push_str(&format!("HEIGHT 0\nBASEFEE {base_fee}\n"));
        let (segs, _, _) = gen_bridge_valid(seed, &c, base_fee, EMISSION_INITIAL, false);
        to_case_lines(&segs, "valid", "v2_lock", &mut s);
        s.push_str(&format!("HEIGHT 0\nBASEFEE {base_fee}\n"));
        let (segs, _, _, why) = gen_bridge_invalid(seed, &c, base_fee, EMISSION_INITIAL, false);
        to_case_lines(&segs, "invalid", why, &mut s);
    }
    let path = std::env::var("SPECIE_DIFF_CORPUS_OUT").unwrap_or_else(|_| {
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../node/test/fixtures/differential_corpus.txt").into()
    });
    std::fs::write(&path, s).expect("write corpus");
    eprintln!("wrote differential corpus (48 v1 + 12 v3 register + 12 v2 lock cases, per-case BASEFEE) to {path}");
}

#[test]
fn zero_output_v2_lock_all_is_refused_by_q6() {
    let c = Consts24::frozen();
    let base_fee = F_FEE;
    let emission = EMISSION_INITIAL;
    let mut r = SmallRng::seed_from_u64(0x0FF_10CC);
    let rfee = realized_fee(base_fee, vsize(2, 1, 0));
    let a_in = FLOOR + 50_000 + rfee;
    let sec = sec_fee(specie_prover::air::block_tx24::STANDALONE_HEIGHT, a_in);
    let a_lock = a_in - rfee - sec;
    assert!(a_lock >= F_FEE + FLOOR, "the lock principal must clear the lock-amount equality minimum, so only lock change-output can refuse this");
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 },
    ];
    let txfe = vec![(rfee + 10_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let o = air_outcome_bridge(&c, &segs, &msgs, &txfe, base_fee, emission, true);
    println!("0-out v2 lock-all outcome = {}", o.tag());
    assert_rejected_at(
        "a 0-output v2 lock must be refused by the NOUTL pin",
        o,
        (DEPTH + 2) + (DEPTH + 1),
        1,
    );
}
