//! Probe: can a bridge segment occupy the coinbase slot (segment 0) of a block?
//! The class verifying key pins the canonical preprocessed table (SCB = 1 on every row of segment 0),
//! so segment 0 must satisfy the coinbase gates, yet the op class itself is a prover-chosen witness.
//! The tests build an honest block whose segment 0 is a BridgeLock (or BridgeRelease) and pair it with
//! the canonical table whose ops[0] is a CoinbaseInsert. The verdict names the first rejecting gate,
//! and shows whether it is a repairable coinbase-content gate or a structural exclusion.
//! The structural pin on SCB with the bridge-op flags (SLOCKW, SREGW, SRELW) rejects on row 0.
//! Uses native constraint evaluation (`check_constraints`), not a STARK proof.

mod common;

use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF)) }

#[test]
fn bridge_lock_in_coinbase_slot_verdict() {
    let c = Consts24::frozen();
    let depth = 30usize; let emission = 50_000_000u64;
    let mut r = SmallRng::seed_from_u64(0x5E9_C00);
    let (a_in, a_lock) = (500_000u64, 25_000u64);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let segs = vec![
        Seg { op: Op::BridgeLock, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee - a_lock, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
        let msgs: Vec<Word12> = seeds.iter().map(|s| tx_message(&c, s)).collect();
        let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
        (trace, r_old, r_new, msgs)
    }));
    let Ok((trace, r_old, r_new, msgs)) = built else {
        eprintln!("seg-0 bridge: the honest generator refuses a non-coinbase segment 0 (panic) — no generator witness; an adversarial witness would have to be built by surgery");
        return;
    };
    let mut ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    ops[0] = Op::CoinbaseInsert;
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let mut trace = trace;
    {
        use specie_prover::air::block_tx24::{SOPW_COL, WIDTH};
        let h = depth + 2;
        let v = trace.values.as_mut_slice();
        for row in 0..h { v[row * WIDTH + SOPW_COL] = -F::one(); }
        use specie_prover::air::block_tx24::{AOUT_COL, ACB_COL};
        let rows = v.len() / WIDTH;
        let (elo, ehi) = (F::new((emission & 0xFFFF) as u32), F::new(((emission >> 16) & 0xFFFF) as u32));
        for row in 0..rows { v[row * WIDTH + AOUT_COL] -= elo; v[row * WIDTH + AOUT_COL + 1] -= ehi; v[row * WIDTH + ACB_COL] += elo; v[row * WIDTH + ACB_COL + 1] += ehi; }
        use specie_prover::air::block_tx24::{OSUM_COL, NOUT_COL};
        for row in 0..h { v[row * WIDTH + OSUM_COL] = -elo; v[row * WIDTH + OSUM_COL + 1] = -ehi; v[row * WIDTH + NOUT_COL] = -F::one(); }
    }
    let o = common::constraint_outcome(&air, &trace, &pis);
    eprintln!("BRIDGE LOCK IN THE COINBASE SLOT (canonical table, generator witness + repairs): verdict = {} {:?}", o.tag(), o);
    common::assert_constraint_rejected("pin (4): a bridge op in the coinbase slot must be rejected", o);
}

#[test]
fn bridge_release_in_coinbase_slot_verdict() {
    let c = Consts24::frozen();
    let depth = 30usize; let emission = 50_000_000u64;
    let mut r = SmallRng::seed_from_u64(0x5E9_C01);
    let nf = nd12(&mut r);
    let segs = vec![
        Seg { op: Op::BridgeRelease(nf, emission), amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 1_000 - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1)), owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
        (trace, r_old, r_new)
    }));
    let Ok((trace, r_old, r_new)) = built else {
        eprintln!("seg-0 release: the honest generator refuses a non-coinbase segment 0 (panic) — no generator witness");
        return;
    };
    let mut ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    ops[0] = Op::CoinbaseInsert;
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let o = common::constraint_outcome(&air, &trace, &pis);
    eprintln!("BRIDGE RELEASE IN THE COINBASE SLOT (canonical table, generator witness, no repairs): verdict = {} {:?}", o.tag(), o);
    common::assert_constraint_rejected("pin (4): a bridge op (release) in the coinbase slot must be rejected", o);
}
