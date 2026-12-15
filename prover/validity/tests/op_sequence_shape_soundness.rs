//! Adversary tests for malformed transaction shapes in the block AIR (arithmetic circuit).
//! A prover could hand-build such shapes while bypassing the wire deserializer that normally
//! rejects them. For each shape, the test pins what forbids it inside the proof system: an
//! in-circuit constraint (check_constraints rejects the trace), a witness-generation abort, or
//! genuine inexpressibility. Each forgery is paired with an honest control that is accepted.
//! It also checks that the in-circuit block load and payload size match the state machine.
//! Run with `--release`: check_constraints panics on violated constraints by design.

use p3_field::{AbstractField, PrimeField32};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::bridge_register::REGISTRATION_FEE;
use specie_prover::hash::commitment_of_12;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
mod common;

fn w(seed: u32) -> Word12 {
    core::array::from_fn(|i| specie_prover::poseidon2::F::new(seed.wrapping_mul(2_654_435_761).wrapping_add(i as u32)))
}

/// Native constraint check of a hand-built shape. Construction panics are classified, not treated as rejection.
fn accepts(c: &Consts24, segs: &[Seg], tree: &BlockStateTree) -> common::Outcome {
    let depth = 30usize;
    let emission = 50u64;
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        block::build_trace_on_height(c, depth, emission, segs, tree, 0)
    }));
    let (trace, r_old, r_new) = match built {
        Ok(t) => t,
        Err(e) => return common::classify_construction(e),
    };
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs(c, &r_old, &r_new, emission, segs);
    common::constraint_outcome(&air, &trace, &pis)
}

/// An output with no consumed input is rejected by the begin/end balance constraint.
#[test]
fn malformed_no_inputs_rejected() {
    let c = Consts24::frozen();
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (di_o, di_s) = (w(0x0DE1), w(0x5A17));
    let mut tree = BlockStateTree::new(c.clone(), 30);
    tree.insert(commitment_of_12(&c, 1_000, &di_o, &di_s));
    let honest = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: w(1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: di_o, salt: di_s },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(5), salt: w(6) },
    ];
    common::assert_proves("control: honest spend must be accepted", accepts(&c, &honest, &tree));
    let no_input = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: w(1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::OutputInsert, amount: 999, owner: w(5), salt: w(6) },
    ];
    let empty = BlockStateTree::new(c.clone(), 30);
    common::assert_constraint_rejected(
        "MalformedNoInputs: an output with no input MUST be ConstraintRejected (begin/end balance)",
        accepts(&c, &no_input, &empty),
    );
    println!("MalformedNoInputs OK: no-input output is ConstraintRejected");
}

/// A delete run that produces no output is rejected in-circuit.
#[test]
fn malformed_no_outputs_rejected() {
    let c = Consts24::frozen();
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (di_o, di_s) = (w(0x0DE2), w(0x5A18));
    let seed = |t: &mut BlockStateTree| t.insert(commitment_of_12(&c, 1_000, &di_o, &di_s));
    let mut t1 = BlockStateTree::new(c.clone(), 30); seed(&mut t1);
    let honest = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: w(1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: di_o, salt: di_s },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(5), salt: w(6) },
    ];
    common::assert_proves("control: delete-with-output must be accepted", accepts(&c, &honest, &t1));
    let mut t2 = BlockStateTree::new(c.clone(), 30); seed(&mut t2);
    let no_output = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: w(1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: di_o, salt: di_s },
    ];
    common::assert_constraint_rejected(
        "MalformedNoOutputs: a v1 delete with no output MUST be ConstraintRejected (trailing-delete pins / begin/end balance)",
        accepts(&c, &no_output, &t2),
    );
    println!("MalformedNoOutputs OK: no-output delete is ConstraintRejected");
}

/// A bridge-lock transaction with more than one output aborts witness generation.
#[test]
fn bridge_lock_invalid_outputs_build_aborts() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let depth = 30usize;
    let rfee3 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let a_in = 5_000_000u64;
    let a_lock = 100_000u64;
    let mint = w(0xB1);
    let builds = |segs: &[Seg]| -> bool {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = block::build_trace(&c, depth, emission, segs);
        })).is_ok()
    };
    let ok = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: w(2), salt: w(3) },
        Seg { op: Op::OutputInsert, amount: a_in - rfee3 - a_lock, owner: w(4), salt: w(5) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: ZERO12 },
    ];
    assert!(builds(&ok), "control: a 1-output v2 lock must build");
    let two_out = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_in, owner: w(2), salt: w(3) },
        Seg { op: Op::OutputInsert, amount: 400_000, owner: w(4), salt: w(5) },
        Seg { op: Op::OutputInsert, amount: 400_000, owner: w(6), salt: w(7) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: ZERO12 },
    ];
    assert!(!builds(&two_out), "BridgeLockInvalidOutputs: a 2-output v2 lock MUST abort witness-gen (block_tx24.rs:851 n_out<=1)");
    println!("BridgeLockInvalidOutputs OK: 2-output v2 lock is a build-abort (n_out<=1 assert)");
}

/// Native constraint check of a balanced bridge-register block with the given outputs.
fn register_accepts(c: &Consts24, out_amts: &[u64]) -> common::Outcome {
    let depth = 30usize;
    let emission = 50u64;
    let n_out = out_amts.len();
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, n_out));
    let a_in = REGISTRATION_FEE + rfee + out_amts.iter().sum::<u64>();
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(1), salt: block::standalone_cb_salt(c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: w(2), salt: w(3) },
    ];
    for (i, &a) in out_amts.iter().enumerate() {
        segs.push(Seg { op: Op::OutputInsert, amount: a, owner: w(10 + i as u32), salt: w(20 + i as u32) });
    }
    segs.push(Seg { op: Op::BridgeRegister, amount: 0, owner: w(0xC1), salt: ZERO12 });
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(c, &segs, &txfe);
    let msgs = vec![tx_message(c, &seeds[0])];
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        block::build_trace_expiry(c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0)
    }));
    let (trace, r_old, r_new) = match built {
        Ok(t) => t,
        Err(e) => return common::classify_construction(e),
    };
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(c, &r_old, &r_new, emission, &segs, &msgs);
    common::constraint_outcome(&air, &trace, &pis)
}

/// A bridge-register transaction with two outputs is rejected in-circuit.
#[test]
fn bridge_register_invalid_outputs_rejected() {
    let c = Consts24::frozen();
    common::assert_proves("control: a 1-output register must be accepted", register_accepts(&c, &[500_000]));
    common::assert_constraint_rejected(
        "BridgeRegisterInvalidOutputs: a 2-output register MUST be ConstraintRejected (srgtx⇒NOUT==1)",
        register_accepts(&c, &[500_000, 500_000]),
    );
    println!("BridgeRegisterInvalidOutputs OK: 2-output register is ConstraintRejected (srgtx⇒NOUT==1)");
}

/// In-circuit block load and payload size equal the state machine's values.
#[test]
fn occupancy_bload_matches_state_machine() {
    use specie_prover::air::block_tx24::{VSACC_COL, BLOAD_COL, WIDTH};
    use specie_prover::state_machine::{block_load, vsize, BASE_FEE_GENESIS, realized_fee};
    let c = Consts24::frozen();
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    for n in [1usize, 3, 20] {
        let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: 50, owner: w(1), salt: block::standalone_cb_salt(&c, 0) }];
        let mut tree = BlockStateTree::new(c.clone(), 30);
        for i in 0..n {
            let (o, s) = (w(0x100 + i as u32), w(0x900 + i as u32));
            tree.insert(commitment_of_12(&c, 1_000, &o, &s));
            segs.push(Seg { op: Op::InputDelete, amount: 1_000, owner: o, salt: s });
            segs.push(Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(0x500 + i as u32), salt: w(0xD00 + i as u32) });
        }
        specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
        let (trace, r_old, r_new) = block::build_trace_on_height(&c, 30, 50, &segs, &tree, 0);
        // spec: rule:basefee
        let pis = block::public_inputs_expiry(&c, &r_old, &r_new, 50, &segs, &[], 0);
        let want_vb = specie_prover::state_machine::payload_vbytes(1, (0..n).map(|_| (1u8, 1usize, 1usize)), 0);
        assert_eq!(pis[block::PI_PAYLOAD_LEN].as_canonical_u32() as u64, want_vb, "PI_PAYLOAD_LEN must be payload_vbytes for n={n}");
        let last = trace.values.len() / WIDTH - 1;
        let got_bload = trace.values[last * WIDTH + BLOAD_COL].as_canonical_u32() as u64;
        let want_bload = block_load(1, n as u64, n as u64, 0, 0, 0);
        assert_eq!(got_bload, want_bload, "in-circuit BLOAD must equal state_machine::block_load for n={n}");
        let got_pl = trace.values[last * WIDTH + VSACC_COL].as_canonical_u32() as u64;
        let want_pl = n as u64 * vsize(1, 1, 1);
        assert_eq!(got_pl, want_pl, "in-circuit VSACC must equal Σ vsize (payload_len) for n={n}");
    }
    println!("occupancy OK: BLOAD == state_machine::block_load and VSACC == Σ vsize across shapes");
}
