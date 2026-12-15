//! Dumps the full trace and public inputs of an honest, economically valid block.
//! The output feeds the Lean builder differential (`formal/drivers/BuilderGateCheck.lean`,
//! `ci/lean/builder_gate_check.sh`). Every AIR constraint is asserted before writing, so a gate the
//! Rust trace violates cannot be a fixture artefact. Ignored by default.
//! Environment: BUILDER_FIXTURE = spend (default) | lock | register | basefee (a spend whose header
//! baseFee 3e9 exceeds the field prime, so base-fee columns hold values an unreduced integer model
//! could overshoot); BUILDER_DEPTH (default 30, production); BUILDER_TRACE_OUT (output path).
#![recursion_limit = "256"]
mod common;
use p3_field::PrimeField32 as _;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::hash::{bridge_derived_salt_12, coinbase_salt_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, TARGET_PAYLOAD};
use std::io::Write as _;

fn nd12(r: &mut SmallRng) -> Word12 {
    use p3_field::AbstractField;
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

#[test]
#[ignore = "writes the honest fixture trace for the Lean builder differential"]
fn dump_fixture_trace() {
    let c = Consts24::frozen();
    let fixture = std::env::var("BUILDER_FIXTURE").unwrap_or_else(|_| "spend".into());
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
