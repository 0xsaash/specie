//! Dumps the full trace and public inputs of an honest, economically valid block.
//! The output feeds the Lean builder differential (`formal/drivers/BuilderGateCheck.lean`,
//! `ci/lean/builder_gate_check.sh`) and the live Rust-to-Lean reconciliation gate
//! (`ci/lean/reconcile_block_claims.py`, `ci/lean/reconcile_live.sh`). Every AIR constraint is
//! asserted before writing, so a gate the Rust trace violates cannot be a fixture artefact.
//! Ignored by default.
//! Environment: BUILDER_FIXTURE = spend (default) | lock | register | basefee (a spend whose header
//! baseFee 3e9 exceeds the field prime, so base-fee columns hold values an unreduced integer model
//! could overshoot) | twocb | twoout | release | pair (height-0 spend parent and height-1 child
//! whose PI_PARENT_* are that parent's occupancy) | parent | child | matured (MaturedCoinbaseInsert
//! of the parent spend's coinbase, height 128) | has2mat (two matured inserts of a two-output
//! coinbase); BUILDER_DEPTH (default 30, production); BUILDER_TRACE_OUT (output path).
#![recursion_limit = "256"]
mod common;
use p3_field::PrimeField32 as _;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::hash::coinbase_salt_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{base_fee_next, realized_fee, vsize, BASE_FEE_GENESIS, TARGET_PAYLOAD};
use std::io::Write as _;
use std::path::{Path, PathBuf};

fn nd12(r: &mut SmallRng) -> Word12 {
    use p3_field::AbstractField;
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

fn dump_depth() -> usize {
    std::env::var("BUILDER_DEPTH").ok().and_then(|x| x.parse().ok()).unwrap_or(30)
}

fn dump_path(fixture: &str) -> PathBuf {
    std::env::var("BUILDER_TRACE_OUT").map(PathBuf::from).unwrap_or_else(|_| {
        PathBuf::from(format!("/tmp/builder_trace_{fixture}.txt"))
    })
}

fn dump_dir(path: &Path) -> PathBuf {
    match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
        _ => PathBuf::from("."),
    }
}

/// One-input one-output spend, same construction as BUILDER_FIXTURE=spend.
fn spend_at(c: &Consts24, height: u64, header_bf: u64) -> (Vec<Seg>, Vec<(u64, u64)>) {
    let mut r = SmallRng::seed_from_u64(0x5E9_A71);
    let emission = specie_prover::state_machine::emission(height);
    let a_in = 500_000u64;
    let rfee = realized_fee(header_bf, vsize(1, 1, 1));
    assert!(rfee + 1_000 <= u32::MAX as u64 && rfee < a_in, "the fixture's fee must fit the amount and the fee cap");
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(c, height, 0) };
    let del = Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out = Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut segs = vec![cb, del, out];
    block::balance_sec_fees_for_test(&mut segs, height);
    (segs, vec![(rfee + 1_000, 1_000_000)])
}

/// Two coinbase outputs plus a spend; same construction as BUILDER_FIXTURE=twocb.
fn twocb_at(c: &Consts24, height: u64, header_bf: u64) -> (Vec<Seg>, Vec<(u64, u64)>) {
    let mut r = SmallRng::seed_from_u64(0x5E9_A71);
    let emission = specie_prover::state_machine::emission(height);
    let a_in = 500_000u64;
    let rfee = realized_fee(header_bf, vsize(1, 1, 1));
    assert!(rfee + 1_000 <= u32::MAX as u64 && rfee < a_in, "the fixture's fee must fit the amount and the fee cap");
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(c, height, 0) };
    let del = Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let out = Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) };
    let cb0 = Seg { amount: emission - emission / 5, ..cb };
    let cb1 = Seg { op: Op::CoinbaseInsert, amount: emission / 5, owner: nd12(&mut r), salt: coinbase_salt_12(c, height, 1) };
    let mut segs = vec![cb0, cb1, del, out];
    block::balance_sec_fees_for_test(&mut segs, height);
    (segs, vec![(rfee + 1_000, 1_000_000)])
}

fn prove_and_write(
    label: &str,
    path: &Path,
    c: &Consts24,
    depth: usize,
    height: u64,
    header_bf: u64,
    segs: &[Seg],
    txfe: &[(u64, u64)],
    parent: Option<(u64, u64, u64)>,
) -> Vec<F> {
    let emission = specie_prover::state_machine::emission(height);
    let ops: Vec<Op> = segs.iter().enumerate()
        .map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op })
        .collect();
    let seeds = block::block_tx_dig_seeds(c, segs, txfe);
    let msgs: Vec<Word12> = if seeds.is_empty() { vec![] } else { vec![tx_message(c, &seeds[0])] };
    let prev_p = parent.map(|(bb, pl, ld)| block::set_trace_parent_triple(bb, pl, ld));
    let prev_bf = block::set_trace_base_fee(header_bf);
    let (trace, r_old, r_new) = block::build_trace_expiry(c, depth, emission, segs, &msgs, 0, &[], txfe, height);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: true, height };
    let mut pis = block::public_inputs_fee_msgs(c, &r_old, &r_new, emission, header_bf, segs, &msgs);
    pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    block::set_trace_base_fee(prev_bf);
    if let Some(q) = prev_p { block::set_trace_parent_triple(q.0, q.1, q.2); }
    common::assert_proves(
        &format!("the {label} fixture holds every constraint"),
        common::constraint_outcome(&air, &trace, &pis),
    );
    if let Some(dir) = path.parent() {
        if !dir.as_os_str().is_empty() { let _ = std::fs::create_dir_all(dir); }
    }
    let mut f = std::fs::File::create(path).unwrap();
    let rows = trace.values.len() / WIDTH;
    writeln!(f, "{rows} {WIDTH} {} {} {}", pis.len(), segs.len(), depth + 2).unwrap();
    writeln!(f, "{}", pis.iter().map(|x| x.as_canonical_u32().to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    for rr in 0..rows {
        let line: Vec<String> = (0..WIDTH).map(|cc| trace.values[rr * WIDTH + cc].as_canonical_u32().to_string()).collect();
        writeln!(f, "{}", line.join(" ")).unwrap();
    }
    eprintln!("wrote {}: {label}, {rows} rows x {WIDTH} columns, {} public inputs", path.display(), pis.len());
    pis
}

fn dump_extended(fixture: &str) {
    let c = Consts24::frozen();
    let depth = dump_depth();
    let out = dump_path(fixture);
    let dir = dump_dir(&out);
    match fixture {
        "parent" => {
            let (segs, txfe) = spend_at(&c, 0, BASE_FEE_GENESIS);
            prove_and_write("parent", &out, &c, depth, 0, BASE_FEE_GENESIS, &segs, &txfe, None);
        }
        "child" | "pair" => {
            let (p_segs, p_txfe) = spend_at(&c, 0, BASE_FEE_GENESIS);
            let p_path = dir.join("builder_trace_parent.txt");
            let p_pis = prove_and_write("parent", &p_path, &c, depth, 0, BASE_FEE_GENESIS, &p_segs, &p_txfe, None);
            let trip = block::parent_triple_after(&p_pis, BASE_FEE_GENESIS);
            let child_bf = base_fee_next(trip.0, trip.1, trip.2);
            let (c_segs, c_txfe) = spend_at(&c, 1, child_bf);
            let c_path = if fixture == "pair" { dir.join("builder_trace_child.txt") } else { out };
            prove_and_write("child", &c_path, &c, depth, 1, child_bf, &c_segs, &c_txfe, Some(trip));
            eprintln!("parent weld: parent_bf={} parent_pl={} parent_ld={} -> child_bf={}", trip.0, trip.1, trip.2, child_bf);
        }
        "matured" => {
            let (p_segs, p_txfe) = spend_at(&c, 0, BASE_FEE_GENESIS);
            let p_pis = prove_and_write("parent", &dir.join("builder_trace_parent.txt"), &c, depth, 0, BASE_FEE_GENESIS, &p_segs, &p_txfe, None);
            let trip = block::parent_triple_after(&p_pis, BASE_FEE_GENESIS);
            let child_bf = base_fee_next(trip.0, trip.1, trip.2);
            let cb = p_segs.iter().find(|s| s.op == Op::CoinbaseInsert).expect("parent spend mines a coinbase");
            let height = 128u64;
            let emission = specie_prover::state_machine::emission(height);
            let mut r = SmallRng::seed_from_u64(0x5E9_A72);
            let child_cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, height, 0) };
            let matured = Seg { op: Op::MaturedCoinbaseInsert, amount: cb.amount, owner: cb.owner, salt: cb.salt };
            let mut segs = vec![child_cb, matured];
            block::balance_sec_fees_for_test(&mut segs, height);
            prove_and_write("matured", &out, &c, depth, height, child_bf, &segs, &[], Some(trip));
            eprintln!("matured preimage: parent coinbase amount={} welded parent_bf={} pl={} ld={}", cb.amount, trip.0, trip.1, trip.2);
        }
        "has2mat" => {
            let (p_segs, p_txfe) = twocb_at(&c, 0, BASE_FEE_GENESIS);
            let p_pis = prove_and_write("twocb", &dir.join("builder_trace_twocb.txt"), &c, depth, 0, BASE_FEE_GENESIS, &p_segs, &p_txfe, None);
            let trip = block::parent_triple_after(&p_pis, BASE_FEE_GENESIS);
            let child_bf = base_fee_next(trip.0, trip.1, trip.2);
            let cbs: Vec<Seg> = p_segs.iter().filter(|s| s.op == Op::CoinbaseInsert).cloned().collect();
            assert_eq!(cbs.len(), 2, "twocb parent mines two coinbase outputs");
            let height = 128u64;
            let emission = specie_prover::state_machine::emission(height);
            let mut r = SmallRng::seed_from_u64(0x5E9_A73);
            let child_cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, height, 0) };
            let mat0 = Seg { op: Op::MaturedCoinbaseInsert, amount: cbs[0].amount, owner: cbs[0].owner, salt: cbs[0].salt };
            let mat1 = Seg { op: Op::MaturedCoinbaseInsert, amount: cbs[1].amount, owner: cbs[1].owner, salt: cbs[1].salt };
            let mut segs = vec![child_cb, mat0, mat1];
            block::balance_sec_fees_for_test(&mut segs, height);
            prove_and_write("has2mat", &out, &c, depth, height, child_bf, &segs, &[], Some(trip));
            eprintln!("has2mat preimages: two parent coinbases welded parent_bf={} pl={} ld={}", trip.0, trip.1, trip.2);
        }
        other => panic!("dump_extended: unknown fixture {other}"),
    }
}

#[test]
#[ignore = "writes the honest fixture trace for the Lean builder differential"]
fn dump_fixture_trace() {
    let fixture = std::env::var("BUILDER_FIXTURE").unwrap_or_else(|_| "spend".into());
    if matches!(fixture.as_str(), "pair" | "parent" | "child" | "matured" | "has2mat") {
        dump_extended(&fixture);
        return;
    }
    let c = Consts24::frozen();
    let height: u64 = if fixture == "release" { 100 } else { 0 };
    let depth: usize = std::env::var("BUILDER_DEPTH").ok().and_then(|x| x.parse().ok()).unwrap_or(30);
    let emission = specie_prover::state_machine::emission(height);
    let mut r = SmallRng::seed_from_u64(0x5E9_A71);
    let big = fixture == "basefee";
    let header_bf: u64 = if big { std::env::var("BUILDER_BF").ok().and_then(|x| x.parse().ok()).unwrap_or(3_000_000_000) } else { BASE_FEE_GENESIS };
    let a_in = if fixture == "register" { 2_000_000u64 } else if big { std::env::var("BUILDER_AIN").ok().and_then(|x| x.parse().ok()).unwrap_or(u32::MAX as u64) } else { 500_000u64 };
    let twocb = fixture == "twocb";
    let twoout = fixture == "twoout";
    let (version, tail) = match fixture.as_str() {
        "lock" => (2, 1), "register" => (3, 1), "release" => (1, 1), _ => (1, 0)
    };
    let rfee = realized_fee(header_bf, vsize(version, 1, 1));
    assert!(rfee + 1_000 <= u32::MAX as u64 && rfee < a_in, "the fixture's fee must fit the amount and the fee cap");
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, height, 0) };
    let del_op = if fixture == "lock" { Op::InputDeleteLock } else { Op::InputDelete };
    let del = Seg { op: del_op, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) };
    let a_lock = 25_000u64;
    let a_release = 30_000u64;
    let rfee2 = realized_fee(header_bf, vsize(version, 1, 2));
    let a_out2 = 100_000u64;
    let out_amount = match fixture.as_str() {
        "twoout" => a_in - rfee2 - a_out2,
        "lock" => a_in - rfee - a_lock,
        "register" => a_in - rfee - specie_prover::bridge_register::REGISTRATION_FEE,
        _ => a_in - rfee,
    };
    let out = Seg { op: Op::OutputInsert, amount: out_amount, owner: nd12(&mut r), salt: nd12(&mut r) };
    let mut segs = if twoout {
        let out2 = Seg { op: Op::OutputInsert, amount: a_out2, owner: nd12(&mut r), salt: nd12(&mut r) };
        vec![cb, del, out, out2]
    } else if twocb {
        let cb0 = Seg { amount: emission - emission / 5, ..cb };
        let cb1 = Seg { op: Op::CoinbaseInsert, amount: emission / 5, owner: nd12(&mut r),
                        salt: coinbase_salt_12(&c, height, 1) };
        vec![cb0, cb1, del, out]
    } else {
        vec![cb, del, out]
    };
    if tail == 1 {
        let chain = nd12(&mut r);
        segs.push(match fixture.as_str() {
            "lock" => Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: chain },
            "release" => {
                let nf = nd12(&mut r);
                let gross = a_release.max(25_000);
                Seg::bridge_release(&c, nf, gross, height, nd12(&mut r))
            }
            _ => Seg { op: Op::BridgeRegister, amount: 0, owner: chain, salt: chain },
        });
    }
    block::balance_sec_fees_for_test(&mut segs, height);
    let ops: Vec<Op> = segs.iter().enumerate()
        .map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op })
        .collect();
    let txfe = vec![(if big { u32::MAX as u64 } else if twoout { rfee2 + 1_000 }
                     else { rfee + 1_000 }, 1_000_000)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];
    let prev_p = if big { Some(block::set_trace_parent_triple(header_bf, std::env::var("BUILDER_PL").ok().and_then(|x| x.parse().ok()).unwrap_or(TARGET_PAYLOAD), 0)) } else { None };
    let prev_bf = if big { Some(block::set_trace_base_fee(header_bf)) } else { None };
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, height);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: true, height };
    let mut pis = block::public_inputs_fee_msgs(&c, &r_old, &r_new, emission, header_bf, &segs, &msgs);
    pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    if let Some(b) = prev_bf { block::set_trace_base_fee(b); }
    if let Some(q) = prev_p { block::set_trace_parent_triple(q.0, q.1, q.2); }
    common::assert_proves(
        &format!("the {fixture} fixture holds every constraint"),
        common::constraint_outcome(&air, &trace, &pis),
    );
    let path = std::env::var("BUILDER_TRACE_OUT").unwrap_or_else(|_| "/tmp/builder_trace.txt".into());
    let mut f = std::fs::File::create(&path).unwrap();
    let rows = trace.values.len() / WIDTH;
    writeln!(f, "{rows} {WIDTH} {} {} {}", pis.len(), segs.len(), depth + 2).unwrap();
    writeln!(f, "{}", pis.iter().map(|x| x.as_canonical_u32().to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    for rr in 0..rows {
        let line: Vec<String> = (0..WIDTH).map(|cc| trace.values[rr * WIDTH + cc].as_canonical_u32().to_string()).collect();
        writeln!(f, "{}", line.join(" ")).unwrap();
    }
    eprintln!("wrote {path}: {fixture}, {rows} rows x {WIDTH} columns, {} public inputs", pis.len());
}
