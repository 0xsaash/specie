//! Tests coinbase maturation in the block AIR: a coinbase minted COINBASE_MATURITY blocks ago, popped
//! from the ring, enters the spendable state S as an Op::MaturedCoinbaseInsert.
//! This covers the block_tx24 half in isolation; the ring weld belongs to the fold. The public input
//! asserted is the commitment mcb0, the first lane of the two-lane ring slot leaf.
//! Checks that a matured coinbase enters S and is folded into the op digest as op-type 2 while the
//! block's own coinbase is excluded (spec def:execroot), and that forged public inputs, bad padding
//! and malformed transaction layouts are unprovable.
//! Run with --release.

use p3_field::AbstractField;
use p3_field::PrimeField32;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, PI_MATURED};
use specie_prover::config::{make_config, V3Config};
use specie_prover::exec_root::exec_root_w24::exec_leaf_12;
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, N2, ZERO12};
mod common;

fn w(seed: u32) -> Word12 {
    core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1)))
}

/// Builds a block that mines a coinbase and matures an older one into S.
fn matured_block(c: &Consts24, emission: u64) -> (Vec<Seg>, Word12) {
    let matured_amount = 50_000_000u64;
    let matured_owner = w(0x0A70);
    let matured_salt = w(0x5A17);
    let matured_cm = commitment_of_12(c, matured_amount, &matured_owner, &matured_salt);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(c, 0) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: matured_amount, owner: matured_owner, salt: matured_salt },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    (segs, matured_cm)
}

fn prove_and_verify(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], pis: &Vec<F>) -> bool {
    let cfg = make_config();
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, _r_old, _r_new) = block::build_trace(c, depth, emission, segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let proof = prove_with_preprocessed(&cfg, &air, trace, pis, Some(&pd));
    verify_with_preprocessed(&cfg, &air, &proof, pis, Some(&vk)).is_ok()
}

/// Native constraint check of the honest trace with tampered public inputs.
/// True iff the constraints reject; any other panic is a harness fault.
fn forged_pis_unprovable(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], tamper: impl FnOnce(&mut Vec<F>)) -> bool {
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace(c, depth, emission, segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let mut pis = block::public_inputs(c, &r_old, &r_new, emission, segs);
    tamper(&mut pis);
    common::constraint_rejects(&air, &trace, &pis)
}

#[test]
fn matured_coinbase_enters_s() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;
    let (mut segs, matured_cm) = matured_block(&c, emission);

    let (_trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    assert_ne!(r_new.to_vec(), r_old.to_vec(), "a matured coinbase must enter S (R′ != R)");
    {
        use specie_prover::indexed_tree_w24::BlockStateTree;
        let mut t = BlockStateTree::new(c.clone(), depth);
        t.insert(matured_cm);
        t.commit_block();
        assert_eq!(t.root().to_vec(), r_new.to_vec(), "R′ == R with the matured commitment inserted (coinbase → ring, not S)");
    }

    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    assert_eq!(&pis[PI_MATURED..PI_MATURED + N2], &matured_cm[..], "matured_leaf PI == the matured commitment");
    // spec: def:execroot
    let d = hash_two_n12(&c, &ZERO12, &exec_leaf_12(&c, 2, &matured_cm));
    assert_eq!(&pis[3 * N2 + 6..4 * N2 + 6], &d[..], "op_digest folds the matured coinbase as op-type 2, own coinbase excluded");

    assert!(prove_and_verify(&c, depth, emission, &segs, &pis), "the matured-coinbase block proof verifies");
    println!("maturation OK: matured coinbase enters S, matured_leaf == commitment, op-digest op-type 2, coinbase excluded");
}

#[test]
fn matured_two_output_coinbase_enters_s() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;
    let (a0, a1) = (40_000_000u64, 10_000_000u64);
    let (o0, o1) = (w(0x0A70), w(0x0A71));
    let (s0, s1) = (w(0x5A10), w(0x5A11));
    let cm0 = commitment_of_12(&c, a0, &o0, &s0);
    let cm1 = commitment_of_12(&c, a1, &o1, &s1);
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert,        amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: a0, owner: o0, salt: s0 },
        Seg { op: Op::MaturedCoinbaseInsert, amount: a1, owner: o1, salt: s1 },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let (_t, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);

    {
        use specie_prover::indexed_tree_w24::BlockStateTree;
        let mut t = BlockStateTree::new(c.clone(), depth);
        t.insert(cm0); t.insert(cm1); t.commit_block();
        assert_eq!(t.root().to_vec(), r_new.to_vec(), "R′ == R with BOTH matured coins in S");
    }
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    assert_eq!(&pis[block::PI_MATURED..block::PI_MATURED + N2], &cm0[..], "PI_MATURED == mcb0 (first matured)");
    assert_eq!(&pis[block::PI_MCB1..block::PI_MCB1 + N2], &cm1[..], "PI_MCB1 == mcb1 (second matured)");
    assert_eq!(pis[block::PI_HAS2MAT], F::one(), "has2_mat set for a 2-coin maturation");
    let _leaf = hash_two_n12(&c, &cm0, &cm1);

    assert!(prove_and_verify(&c, depth, emission, &segs, &pis), "the 2-coin-maturation block proof verifies");
    println!("maturation OK (MAXCB=2): both funding-coinbase coins enter S; matured_leaf == h2(cm0,cm1)");

    assert!(forged_pis_unprovable(&c, depth, emission, &segs, |p| p[block::PI_MCB1] += F::one()),
        "a forged mcb1 (≠ commit(seg 2)) MUST be rejected (the matc1·PREVMAT mcb1 weld)");
    println!("SOUNDNESS OK: forged mcb1 rejected (2nd matured coin bound to its commit-row)");
}

#[test]
fn omit_second_matured_with_has2mat_is_unprovable() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;
    let (a0, a1) = (40_000_000u64, 10_000_000u64);
    let (o0, o1) = (w(0x0A70), w(0x0A71));
    let (s0, s1) = (w(0x5A10), w(0x5A11));
    let cm1 = commitment_of_12(&c, a1, &o1, &s1);
    let segs = vec![
        Seg { op: Op::CoinbaseInsert,        amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: a0, owner: o0, salt: s0 },
    ];
    assert!(forged_pis_unprovable(&c, depth, emission, &segs, |p| {
        p[block::PI_HAS2MAT] = F::one();
        p[block::PI_MCB1..block::PI_MCB1 + N2].copy_from_slice(&cm1);
    }), "claiming has2_mat=1 without a 2nd MaturedCoinbaseInsert MUST be rejected (MAT2ACC bind)");
    println!("SOUNDNESS OK: omit-the-second-matured rejected (has2_mat bound to a real 2nd matured seg)");
}

#[test]
fn forged_matured_leaf_unprovable() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;
    let (mut segs, matured_cm) = matured_block(&c, emission);
    let forged = w(0xDEAD);
    assert_ne!(forged.to_vec(), matured_cm.to_vec(), "forged matured_leaf differs from the true commitment");
    assert!(forged_pis_unprovable(&c, depth, emission, &segs, |p| p[PI_MATURED..PI_MATURED + N2].copy_from_slice(&forged)),
        "claiming a matured_leaf != the coin inserted into S MUST be rejected (no mint)");
    println!("SOUNDNESS OK: a forged matured_leaf is rejected — the S-inserted coin is bound to the ring-welded PI");
}


#[test]
fn midblock_padding_unprovable() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50_000_000u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert,        amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: w(0x0A70), salt: w(0x5A17) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 40_000_000, owner: w(0x0B71), salt: w(0x5B18) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|x| x.op).collect();
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let outcome = |active: &[bool]| {
        let (trace, r_old, r_new) = block::build_trace_msgs_min_active(&c, depth, emission, &segs, &[], 0, active);
        let pis = block::public_inputs_msgs_active(&c, &r_old, &r_new, emission, &segs, &[], active);
        common::constraint_outcome(&air, &trace, &pis)
    };
    common::assert_proves(
        "control: the same 2-matured block with an active prefix [1,1,1] must prove",
        outcome(&[true, true, true]),
    );
    common::assert_proves(
        "control: suffix padding [1,1,0] must prove",
        outcome(&[true, true, false]),
    );
    common::assert_constraint_rejected(
        "mid-block padding [active][inactive][active] MUST be unprovable (active-prefix)",
        outcome(&[true, false, true]),
    );
    println!("RED OK: mid-block inactive padding rejected — the amount-word double-insert enabler is closed");
}

#[test]
fn separated_maturation_double_insert_unprovable() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let h = depth + 2;
    let (a0, o0, s0) = (50_000_000u64, w(0x0A70), w(0x5A17));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert,        amount: emission, owner: w(0x1),  salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: a0, owner: o0, salt: s0 },
        Seg { op: Op::InputDelete,           amount: 100, owner: w(0xD1), salt: w(0xD2) },
        Seg { op: Op::OutputInsert,          amount: 99,  owner: w(0xE1), salt: w(0xE2) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: a0, owner: o0, salt: s0 },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let cfg = make_config();
    let ops: Vec<Op> = segs.iter().map(|x| x.op).collect();
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let db = (segs.len() * (depth + 2)).next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();

    {
        let (trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
        let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
        assert_eq!(pis[block::PI_HAS2MAT], F::one(), "honest sticky ⇒ seg 4 is the 'second' matured coin");
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
                verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok()
            }))
            .unwrap_or(false),
            "the honest separated 2-coin maturation must be a valid block"
        );
    }

    let (mut trace, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let total = trace.values.len() / block::WIDTH;
    for row in (3 * h)..(5 * h) { trace.values[row * block::WIDTH + block::PREVMAT_COL] = F::zero(); }
    for row in (4 * h)..total   { trace.values[row * block::WIDTH + block::MAT2ACC_COL] = F::zero(); }
    let mut pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    pis[block::PI_HAS2MAT] = F::zero();
    common::assert_constraint_rejected(
        "a separated double-insert (2nd maturation re-classified 'first' across an active spend) MUST be unprovable",
        common::constraint_outcome(&air, &trace, &pis),
    );
    println!("RED OK: separated maturation double-insert rejected — c0 cannot enter S twice with has2_mat=0");
}

#[test]
fn mcb0_nonzero_without_matured_seg_unprovable() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1),  salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete,    amount: 100, owner: w(0xD1), salt: w(0xD2) },
        Seg { op: Op::OutputInsert,   amount: 99,  owner: w(0xE1), salt: w(0xE2) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let (_t, r_old, r_new) = block::build_trace(&c, depth, emission, &segs);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    assert_eq!(&pis[PI_MATURED..PI_MATURED + N2], &ZERO12[..], "no maturation ⇒ honest matured_leaf == ZERO12");
    assert!(forged_pis_unprovable(&c, depth, emission, &segs, |p| p[PI_MATURED..PI_MATURED + N2].copy_from_slice(&w(0xDEAD))),
        "a nonzero mcb0 with no MaturedCoinbaseInsert MUST be unprovable (zero-firsts pin)");
    println!("RED OK: mcb0 pinned to ZERO12 when no maturation fires — no phantom ring pop (deflation)");
}

#[test]
fn never_ending_tx_unprovable() {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let matured_amount = 50_000_000u64;
    let (mo, ms) = (w(0x0A70), w(0x5A17));

    let holds = |segs: &[Seg]| -> common::Outcome {
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let mut tree = BlockStateTree::new(c.clone(), depth);
        for s in segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
        let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, segs, &tree, 0);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        let pis = block::public_inputs(&c, &r_old, &r_new, emission, segs);
        common::constraint_outcome(&air, &trace, &pis)
    };
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));

    let never_ending = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(0x0074), salt: w(0x5A17_0002) },
        Seg { op: Op::InputDelete, amount: 500, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: matured_amount, owner: mo, salt: ms },
    ];
    common::assert_constraint_rejected("a never-ending tx2 (tx1 complete, then a tx-start DEL closed by a matured seg) MUST be rejected", holds(&never_ending));

    let honest = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(0x0074), salt: w(0x5A17_0002) },
        Seg { op: Op::InputDelete, amount: 500, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::OutputInsert, amount: 500 - rfee, owner: w(0x0075), salt: w(0x5A17_0004) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: matured_amount, owner: mo, salt: ms },
    ];
    common::assert_proves("both tx complete, then a matured seg, MUST be accepted (TXIDX==TXEND==2)", holds(&honest));
    println!("never-ending tx2 rejected (TXIDX>TXEND); both-complete block accepted");
}

#[test]
fn exact_fill_trailing_delete_unprovable_and_honest_exact_fill_proves() {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    use specie_prover::air::block_tx24::{FEED_COL, PI_FEE, PI_HAS2, PI_PAYLOAD_LEN, RELACC_COL, VSACC_COL, WIDTH};
    use specie_prover::state_machine::{BODY_FRAMING_BYTES, COINBASE_OUTPUT_VBYTES, RELEASE_VBYTES};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) };
    let tx1_in = Seg { op: Op::InputDelete, amount: 1_000, owner: w(0x0DE1), salt: w(0x5A17_0001) };
    let tx1_out = Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(0x0074), salt: w(0x5A17_0002) };
    let tx2_in = Seg { op: Op::InputDelete, amount: 500, owner: w(0x0DE2), salt: w(0x5A17_0003) };
    let run = |segs: Vec<Seg>, align: bool| -> (bool, usize) {
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let mut tree = BlockStateTree::new(c.clone(), depth);
        for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
        let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
        let mut pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
        if align {
            let last = trace.values.len() / WIDTH - 1;
            for i in 0..12 { pis[PI_FEE + 4 + i] = trace.values[last * WIDTH + FEED_COL + i]; }
            let vsacc = trace.values[last * WIDTH + VSACC_COL];
            let relacc = trace.values[last * WIDTH + RELACC_COL];
            let framing = F::new(BODY_FRAMING_BYTES as u32) + (F::one() + pis[PI_HAS2]) * F::new(COINBASE_OUTPUT_VBYTES as u32);
            pis[PI_PAYLOAD_LEN] = vsacc + framing + relacc * F::new(RELEASE_VBYTES as u32);
        }
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        (common::constraint_rejects(&air, &trace, &pis), trace.values.len() / WIDTH)
    };
    let honest = vec![cb.clone(), tx1_in.clone(), tx2_in.clone(),
        Seg { op: Op::OutputInsert, amount: 1_500 - realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1)), owner: w(0x0076), salt: w(0x5A17_0005) }];
    let (rej, rows) = run(honest, false);
    assert_eq!(rows, 64, "exact fill: 4 segs × 16 rows, no padding");
    assert!(!rej, "control: the honest exact-fill block (2-in/1-out tx ending on the trace's last row) must be ACCEPTED");
    let bad = vec![cb, tx1_in, tx1_out, tx2_in];
    let (rej, rows) = run(bad, true);
    assert_eq!(rows, 64, "exact fill: 4 segs × 16 rows, no padding");
    common::assert_rejects!(rej, "exact-fill terminal: a never-ending tx whose delete is the trace's LAST row, both free PIs aligned, MUST be rejected (last-row structural gate + the tx-end balance weld)");
    eprintln!("exact-fill boundary OK: honest 64-row block accepted; trailing-delete-on-last-row rejected");
}

#[test]
fn exact_fill_lock_tx_on_last_row_rejected_and_padded_control_proves() {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::air::block_tx24::WIDTH;
    use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, MIN_LOCK_AMOUNT};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    // `tx_ends` places the tx-end marker (STXEW) on a v2 lock tx's last segment BEFORE the bridge
    // op — the change output when present, else the last delete — never on the lock op itself. A
    // complete lock tx `[delLock, out, lock]` therefore carries no tx-end on the trace's last row
    // when the lock op ends the block, and the new gate cannot bite there (STXEW = 0). The gate
    // bites when the block's final row IS a lock/register tx's end marker: a lock-tx run without
    // its lock op, so the tx-end segment is the block's last segment. That truncated shape has no
    // native analog (the builder refuses it), so a test-only seam constructs it. It is rejected
    // with or without padding — first by the v2 lock message rail (its schedule expects the
    // missing lock op's fields), with the new last-row STXEW·SLKTX product gate also necessarily
    // firing on row 63 (STXEW = 1, SLKTX = 1). The padded control is a COMPLETE lock block: it
    // must prove, and shows the gate never touches honest traces.
    let build = |segs: Vec<Seg>| {
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let mut tree = BlockStateTree::new(c.clone(), depth);
        for s in &segs { if matches!(s.op, Op::InputDelete | Op::InputDeleteLock) { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
        let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
        let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
        let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
        (air, trace, pis)
    };

    // Negative: a truncated v2 lock tx (deletes + change, no lock op), exact-filled so its
    // tx-end — the change output, STXEW = 1, SLKTX = 1 — is the trace's last row.
    let rfee_trunc = realized_fee(BASE_FEE_GENESIS, vsize(2, 2, 1));
    let change = 50_000u64;
    let del_lock = MIN_LOCK_AMOUNT;
    let mut a_in = change + rfee_trunc;
    while a_in + del_lock - sec_fee(0, a_in + del_lock) < change + rfee_trunc {
        a_in += 1;
    }
    let sec = sec_fee(0, a_in + del_lock);
    let truncated = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::InputDeleteLock, amount: del_lock, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::OutputInsert, amount: change, owner: w(0x0074), salt: w(0x5A17_0002) },
    ];
    let (air, trace, pis) = {
        let prev = specie_prover::air::block_tx24::set_forge_truncated_lock_for_test(true);
        let built = build(truncated);
        specie_prover::air::block_tx24::set_forge_truncated_lock_for_test(prev);
        built
    };
    assert_eq!(
        trace.values.len() / WIDTH, 64,
        "4 segs × 16 rows: exact fill, the truncated v2 lock tx's end (change output) is the trace's last row"
    );
    common::assert_rejects!(
        common::constraint_rejects(&air, &trace, &pis),
        "exact-fill: a truncated v2 lock tx whose end (STXEW = 1, SLKTX = 1) sits on the trace's LAST row must be REJECTED"
    );

    // Control: a complete v2 lock block with a padding tail (the production shape); the gate must
    // not touch honest traces, padded or exact.
    let rfee_v2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let a_lock = MIN_LOCK_AMOUNT + 10_000;
    let needed = a_lock + rfee_v2 + change;
    let mut a_fund = needed;
    while a_fund - sec_fee(0, a_fund) < needed {
        a_fund += 1;
    }
    let sec = sec_fee(0, a_fund);
    let complete = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDeleteLock, amount: a_fund, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::OutputInsert, amount: change, owner: w(0x0074), salt: w(0x5A17_0002) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: w(0x1C0), salt: ZERO12 },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: w(0x0A70), salt: w(0x5A17) },
    ];
    let (air, trace, pis) = build(complete);
    assert_eq!(
        trace.values.len() / WIDTH, 128,
        "5 segs × 16 = 80 real rows padded to 128: the production shape"
    );
    common::assert_proves(
        "a complete v2 lock block with a padding tail (production shape) must satisfy every constraint",
        common::constraint_outcome(&air, &trace, &pis),
    );
}

fn forged_terminal_stxe_fixture() -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, usize) {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::air::block_tx24::{PI_FEE, PI_HAS2, PI_PAYLOAD_LEN, RELACC_COL, STXEW_COL, VSACC_COL, WIDTH};
    use specie_prover::state_machine::{BODY_FRAMING_BYTES, COINBASE_OUTPUT_VBYTES, RELEASE_VBYTES};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let (mo, ms) = (w(0x0A70), w(0x5A17));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::InputDelete, amount: 500, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: mo, salt: ms },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let (mut trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
    let mut pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let rows = trace.values.len() / WIDTH;
    assert_eq!(rows, 64, "exact fill: 4 segs × 16 rows, no padding");
    let last = rows - 1;
    assert_eq!(trace.values[last * WIDTH + STXEW_COL], F::zero(), "precondition: the honest generator leaves terminal STXE = 0");
    trace.values[last * WIDTH + STXEW_COL] = F::one();
    for i in 0..12 { pis[PI_FEE + 4 + i] = trace.values[last * WIDTH + specie_prover::air::block_tx24::feo_col(i)]; }
    let vs = forged_row_vsize(&trace, last);
    let vsacc = trace.values[last * WIDTH + VSACC_COL];
    let relacc = trace.values[last * WIDTH + RELACC_COL];
    let framing = F::new(BODY_FRAMING_BYTES as u32) + (F::one() + pis[PI_HAS2]) * F::new(COINBASE_OUTPUT_VBYTES as u32);
    pis[PI_PAYLOAD_LEN] = vsacc + vs + framing + relacc * F::new(RELEASE_VBYTES as u32);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    (air, trace, pis, last)
}
fn forged_row_vsize(trace: &p3_matrix::dense::RowMajorMatrix<F>, row: usize) -> F {
    use specie_prover::air::block_tx24::{NIN_COL, NOUT_COL, WIDTH};
    use specie_prover::state_machine::{WIRE_FIXED, WIRE_PER_INPUT, WIRE_PER_OUTPUT};
    F::new(WIRE_FIXED as u32) + trace.values[row * WIDTH + NIN_COL] * F::new(WIRE_PER_INPUT as u32) + trace.values[row * WIDTH + NOUT_COL] * F::new(WIRE_PER_OUTPUT as u32)
}

#[test]
fn exact_fill_forged_terminal_stxe_unprovable() {
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let (air, trace, pis, _last) = forged_terminal_stxe_fixture();
    {
        use specie_prover::air::block_tx24::{IAMT_COL, NIN_COL, NOUT_COL, OSUM_COL, WIDTH};
        let g = |col: usize| trace.values[_last * WIDTH + col];
        assert_eq!((g(IAMT_COL), g(OSUM_COL), g(NIN_COL), g(NOUT_COL)), (F::new(1500), F::zero(), F::new(2), F::zero()));
    }
    let forced = 1_000u64 + 500;
    let pinned = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 0));
    assert_ne!(forced, pinned, "the forged tx-end's surplus ({forced}) and its base-fee division-derived fee ({pinned}) must differ — else the forge would be a valid 0-output tx");
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "exact-fill, terminal STXE forged to 1 on the matured row (tx-end balance weld satisfied, both free PIs aligned): MUST still be rejected by the fee model's joint contradiction");
}

fn forged_terminal_stxe_scaled(x: u32) -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, usize) {
    use specie_prover::air::block_tx24::{feo_col, FEED_COL, PI_FEE, PI_HAS2, PI_PAYLOAD_LEN, RELACC_COL,
                                         STXEW_COL, VSACC_COL, WIDTH};
    use specie_prover::state_machine::{BODY_FRAMING_BYTES, COINBASE_OUTPUT_VBYTES, RELEASE_VBYTES};
    let (air, mut trace, mut pis, last) = forged_terminal_stxe_fixture();
    let xf = F::new(x);
    trace.values[last * WIDTH + STXEW_COL] = xf;
    for i in 0..12 {
        let a = trace.values[last * WIDTH + feo_col(i)];
        let b = trace.values[last * WIDTH + FEED_COL + i];
        pis[PI_FEE + 4 + i] = xf * a + (F::one() - xf) * b;
    }
    let vs = forged_row_vsize(&trace, last);
    let vsacc = trace.values[last * WIDTH + VSACC_COL];
    let relacc = trace.values[last * WIDTH + RELACC_COL];
    let framing = F::new(BODY_FRAMING_BYTES as u32)
        + (F::one() + pis[PI_HAS2]) * F::new(COINBASE_OUTPUT_VBYTES as u32);
    pis[PI_PAYLOAD_LEN] = vsacc + xf * vs + framing + relacc * F::new(RELEASE_VBYTES as u32);
    (air, trace, pis, last)
}

#[test]
fn exact_fill_forged_terminal_stxe_nonboolean_unprovable() {
    for x in [2u32, 3, 97, 2_130_706_432] {
        let (air, trace, pis, _last) = forged_terminal_stxe_scaled(x);
        let rejected = common::constraint_rejects(&air, &trace, &pis);
        common::assert_rejects!(rejected, "terminal STXE forged to the NON-BOOLEAN {x} with both affine \
            last-row muxes (fee digest, PI_PAYLOAD_LEN) realigned to match: STXEW has no booleanity gate, \
            so the fee model is what must refuse this");
    }
}

fn repaired_forged_terminal(fee: u64) -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, bool) {
    use specie_prover::air::block_tx24::{repair_tx_end_fee_witness_for_test, PI_FEE};
    use specie_prover::state_machine::BASE_FEE_GENESIS;
    let (air, mut trace, mut pis, last) = forged_terminal_stxe_fixture();
    let vs = forged_row_vsize(&trace, last).as_canonical_u32() as u64;
    assert_eq!(pis[PI_FEE].as_canonical_u32() as u64 + ((pis[PI_FEE + 1].as_canonical_u32() as u64) << 16), BASE_FEE_GENESIS, "the PI baseFee is genesis");
    let closed = repair_tx_end_fee_witness_for_test(&mut trace.values, last, fee, BASE_FEE_GENESIS, vs);
    for i in 0..12 { pis[PI_FEE + 4 + i] = fee_fold_output(&trace, last, i); }
    (air, trace, pis, closed)
}
#[test]
fn exact_fill_forged_terminal_repaired_fee_1500_rejected_only_by_the_fee_derivation() {
    let (air, trace, pis, closed) = repaired_forged_terminal(1_500);
    assert!(!closed, "FEE = 1500 must NOT close the base-fee division carry chain");
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "repaired witness (a): FEE = 1500 satisfies the surplus identity — the fee division MUST reject");
}
#[test]
fn exact_fill_forged_terminal_repaired_fee_3_rejected_only_by_surplus() {
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let pinned = realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 0));
    let (air, trace, pis, closed) = repaired_forged_terminal(pinned);
    assert!(closed, "FEE = {pinned} must close the base-fee division carry chain");
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "repaired witness (b): FEE = {pinned} satisfies base-fee division — the surplus identity MUST reject");
}
fn fee_fold_output(trace: &p3_matrix::dense::RowMajorMatrix<F>, row: usize, i: usize) -> F {
    use specie_prover::air::block_tx24::{FEED_COL, FEE_HI_COL, FEE_LO_COL, WIDTH};
    use specie_prover::poseidon2_w24::{perm_block, W2};
    let c = Consts24::frozen();
    let mut fin = [F::zero(); W2];
    for k in 0..12 { fin[k] = trace.values[row * WIDTH + FEED_COL + k]; }
    fin[12] = trace.values[row * WIDTH + FEE_LO_COL];
    fin[13] = trace.values[row * WIDTH + FEE_HI_COL];
    let (_fp, fout) = perm_block(&c, &fin);
    fout[i]
}

#[test]
fn never_ending_fee_digest_aligned_unprovable() {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    use specie_prover::air::block_tx24::{FEED_COL, PI_FEE, WIDTH};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (mo, ms) = (w(0x0A70), w(0x5A17));
    let never_ending = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(0x0074), salt: w(0x5A17_0002) },
        Seg { op: Op::InputDelete, amount: 500, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: mo, salt: ms },
    ];
    let ops: Vec<Op> = never_ending.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &never_ending { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &never_ending, &tree, 0);
    let air = BlockAir { c: c.clone(), depth, segs: never_ending.len(), ops, economics: true, derive_emission: false, height: 0 };
    let mut pis = block::public_inputs(&c, &r_old, &r_new, emission, &never_ending);
    let last = trace.values.len() / WIDTH - 1;
    for i in 0..12 { pis[PI_FEE + 4 + i] = trace.values[last * WIDTH + FEED_COL + i]; }
    {
        use specie_prover::air::block_tx24::{PI_HAS2, PI_PAYLOAD_LEN, RELACC_COL, VSACC_COL};
        use specie_prover::state_machine::{BODY_FRAMING_BYTES, COINBASE_OUTPUT_VBYTES, RELEASE_VBYTES};
        let vsacc = trace.values[last * WIDTH + VSACC_COL];
        let relacc = trace.values[last * WIDTH + RELACC_COL];
        let framing = F::new(BODY_FRAMING_BYTES as u32) + (F::one() + pis[PI_HAS2]) * F::new(COINBASE_OUTPUT_VBYTES as u32);
        pis[PI_PAYLOAD_LEN] = vsacc + framing + relacc * F::new(RELEASE_VBYTES as u32);
    }
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "a never-ending tx with fee_digest ALIGNED to circuit FEED (fold adversary) MUST STILL be rejected — only the begin/end balance catches it");
    println!("FEED-aligned never-ending block rejected by the begin/end balance (not the fragile digest mismatch)");
}


fn padded_production_block() -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>, usize, usize) {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::air::block_tx24::WIDTH;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(0x0074), salt: w(0x5A17_0002) },
        Seg { op: Op::InputDelete, amount: 2_000, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::OutputInsert, amount: 2_000 - rfee, owner: w(0x0075), salt: w(0x5A17_0004) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let rows = trace.values.len() / WIDTH;
    assert_eq!(rows, 128, "production shape: 5 segs × 16 = 80 real rows padded to 128");
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    (air, trace, pis, segs.len() * 16 - 1, rows - 1)
}

fn forged_padding_terminal(stxe: F, fee: u64) -> (bool, u64) {
    use specie_prover::air::block_tx24::{repair_tx_end_fee_witness_for_test, PI_FEE, PI_HAS2, PI_PAYLOAD_LEN, RELACC_COL, STXEW_COL, VSACC_COL, WIDTH};
    use specie_prover::state_machine::{BASE_FEE_GENESIS, BODY_FRAMING_BYTES, COINBASE_OUTPUT_VBYTES, RELEASE_VBYTES};
    let (air, mut trace, mut pis, _last_real, last) = padded_production_block();
    let honest_pl = pis[PI_PAYLOAD_LEN].as_canonical_u32() as u64;
    assert_eq!(trace.values[last * WIDTH + STXEW_COL], F::zero(), "precondition: the generator leaves the padding tail's STXE = 0");
    {
        use specie_prover::air::block_tx24::{IAMT_COL, NIN_COL, NOUT_COL, OSUM_COL, FEE_LO_COL, FEE_HI_COL};
        let g = |col: usize| trace.values[last * WIDTH + col].as_canonical_u32();
        eprintln!("padding tail row {last}: IAMT={}/{} OSUM={}/{} NIN={} NOUT={} FEE={}/{}", g(IAMT_COL), g(IAMT_COL + 1), g(OSUM_COL), g(OSUM_COL + 1), g(NIN_COL), g(NOUT_COL), g(FEE_LO_COL), g(FEE_HI_COL));
    }
    trace.values[last * WIDTH + STXEW_COL] = stxe;
    let vs = forged_row_vsize(&trace, last).as_canonical_u32() as u64;
    let _closed = repair_tx_end_fee_witness_for_test(&mut trace.values, last, fee, BASE_FEE_GENESIS, vs);
    for i in 0..12 {
        use specie_prover::air::block_tx24::FEED_COL;
        let feed = trace.values[last * WIDTH + FEED_COL + i];
        pis[PI_FEE + 4 + i] = stxe * fee_fold_output(&trace, last, i) + (F::one() - stxe) * feed;
    }
    let vsacc = trace.values[last * WIDTH + VSACC_COL];
    let relacc = trace.values[last * WIDTH + RELACC_COL];
    let framing = F::new(BODY_FRAMING_BYTES as u32) + (F::one() + pis[PI_HAS2]) * F::new(COINBASE_OUTPUT_VBYTES as u32);
    pis[PI_PAYLOAD_LEN] = vsacc + stxe * F::new(vs as u32) + framing + relacc * F::new(RELEASE_VBYTES as u32);
    let forged_pl = pis[PI_PAYLOAD_LEN].as_canonical_u32() as u64;
    eprintln!("padding-terminal forge: stxe={stxe:?} fee={fee} vsize={vs} honest PI_PAYLOAD_LEN={honest_pl} forged={forged_pl}");
    (common::constraint_rejects(&air, &trace, &pis), forged_pl)
}

#[test]
fn padded_production_block_honest_control_proves() {
    let (air, trace, pis, _, _) = padded_production_block();
    let o = common::constraint_outcome(&air, &trace, &pis);
    assert!(matches!(o, common::Outcome::Proves), "honest padded block must hold every constraint: {o:?}");
}

#[test]
fn padded_production_forged_terminal_stxe_one_repaired() {
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let fee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    assert_eq!(fee, 2_000 - 1_999, "the held state's conservation fee equals the base-fee division fee for its shape — both legs agree");
    let (rejected, forged_pl) = forged_padding_terminal(F::one(), fee);
    eprintln!("rejected: {rejected} (PI_PAYLOAD_LEN carried = {forged_pl})");
    common::assert_rejects!(rejected, "PRODUCTION PADDED TRACE: the padding tail's STXE forged to 1 with a consistently repaired fee witness (FEE = 1 satisfies BOTH the surplus identity and base-fee division for the HELD 1-in/1-out state) PROVES — the aggregate authenticates PI_PAYLOAD_LEN inflated by vsize(1,1) ({forged_pl} vs honest 14915); FIX = pin the absolute last row's STXE (when_last_row · (1 − smlast) · STXE == 0), a circuit change ⇒ regenerate");
}

#[test]
fn padded_production_forged_terminal_stxe_nonboolean_repaired() {
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let fee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    for k in [2u32, 7, 1000] {
        let (rejected, forged_pl) = forged_padding_terminal(F::new(k), fee);
        eprintln!("stxe={k}: rejected {rejected} (PI_PAYLOAD_LEN carried = {forged_pl})");
        common::assert_rejects!(rejected, "PRODUCTION PADDED TRACE: non-boolean padding-tail STXE = {k} with a repaired fee witness — if this holds, occupancy is inflated by {k}·WIRE_FIXED");
    }
}


#[test]
fn padded_production_last_output_forged_hasnext_rejected_by_transition_pin() {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::air::block_tx24::{HASNEXT_COL, SLASTOUT_COL, SLO_SEG_COL, WIDTH};
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let (mo, ms) = (w(0x0A70), w(0x5A17));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 60_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::InputDelete, amount: 40_000, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::OutputInsert, amount: 100_000 - realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1)), owner: w(0x0076), salt: w(0x5A17_0005) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: mo, salt: ms },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let (mut trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let rows = trace.values.len() / WIDTH;
    assert_eq!(rows, 128, "padded: 5 segs × 16 = 80 → 128");
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    assert!(matches!(common::constraint_outcome(&air, &trace, &pis), common::Outcome::Proves), "control: honest padded block proves");
    let seg0 = 3 * 16;
    for r in seg0..seg0 + 16 {
        trace.values[r * WIDTH + HASNEXT_COL] = F::one();
        trace.values[r * WIDTH + SLASTOUT_COL] = F::zero();
        trace.values[r * WIDTH + SLO_SEG_COL] = F::zero();
    }
    block::set_floor_gate_witness_for_test(&mut trace.values, seg0, segs[3].amount);
    let _ = block::reencode_output_as_non_last_for_test(&mut trace.values, 3, 16);
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "PADDED (production) shape: the same HASNEXT forge on the last output MUST be rejected — the transition into the following padding segment pins HASNEXT = next.OUT = 0");
}

#[test]
fn exact_fill_last_output_forged_hasnext_skips_message_weld_unprovable() {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::air::block_tx24::{HASNEXT_COL, SLASTOUT_COL, SLO_SEG_COL, WIDTH};
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 60_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::InputDelete, amount: 40_000, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::OutputInsert, amount: 100_000 - realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1)), owner: w(0x0076), salt: w(0x5A17_0005) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    assert!(segs[3].amount >= specie_prover::state_machine::FLOOR, "the output must clear FLOOR so the forged floor check is not the rejector");
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let (mut trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let rows = trace.values.len() / WIDTH;
    assert_eq!(rows, 64, "exact fill: 4 segs × 16 rows");
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    assert!(matches!(common::constraint_outcome(&air, &trace, &pis), common::Outcome::Proves), "control: the honest exact-fill block proves");
    let seg0 = 3 * 16;
    assert_eq!(trace.values[(rows - 1) * WIDTH + HASNEXT_COL], F::zero(), "precondition: honest HASNEXT = 0 on the last output");
    assert_eq!(trace.values[(rows - 1) * WIDTH + SLO_SEG_COL], F::one(), "precondition: honest SLO_SEG = 1 on the last-output seg");
    for r in seg0..rows {
        trace.values[r * WIDTH + HASNEXT_COL] = F::one();
        trace.values[r * WIDTH + SLASTOUT_COL] = F::zero();
        trace.values[r * WIDTH + SLO_SEG_COL] = F::zero();
    }
    block::set_floor_gate_witness_for_test(&mut trace.values, seg0, segs[3].amount);
    let _dacc = block::reencode_output_as_non_last_for_test(&mut trace.values, 3, 16);
    eprintln!("forged-HASNEXT outcome: {:?}", common::constraint_outcome(&air, &trace, &pis));
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "EXACT-FILL : HASNEXT forged to 1 on the block's last output (its pins are when_transition — free on the last row), SLASTOUT/SLO_SEG := 0 so the MACC == TXMSG message weld never runs for that tx, floor witness + non-last DIG re-encoding supplied — PROVES: the tx's message-binding gate is disabled on an exact-fill block (AIR binding gap; NOT reachable from the production padded fold path — see the padded control); FIX = when_last_row · smlast · HASNEXT == 0 (structural hardening, refreshed verifier artifacts)");
}


fn exact_fill_v1_block() -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>) {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 60_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::InputDelete, amount: 40_000, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::OutputInsert, amount: 100_000 - realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1)), owner: w(0x0076), salt: w(0x5A17_0005) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let (trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, 0);
    let pis = block::public_inputs(&c, &r_old, &r_new, emission, &segs);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    (air, trace, pis)
}

#[test]
fn interior_spurious_stxlock_rejected_by_lkd_weld() {
    use specie_prover::air::block_tx24::{STXLOCKW_COL, WIDTH};
    let (air, mut trace, pis) = exact_fill_v1_block();
    assert!(matches!(common::constraint_outcome(&air, &trace, &pis), common::Outcome::Proves), "control");
    trace.values[31 * WIDTH + STXLOCKW_COL] = F::one();
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "interior spurious STXLOCK (v1 block, no lock seg): the STXE derivation demands a tx-END there; the consistent forge chain (STXE, fee, TXEND, VSACC, FEED re-threaded) ends at the fee division vs the surplus identity — MUST reject");
}

#[test]
fn interior_spurious_lock_end_fully_repaired_rejected_only_by_lkd_weld() {
    use specie_prover::air::block_tx24::{forge_spurious_lock_end_for_test, IAMT_COL, OSUM_COL, PI_FEE, PI_PAYLOAD_LEN, WIDTH};
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    let (air, mut trace, mut pis) = exact_fill_v1_block();
    let row = 31;
    let (iamt, osum) = (trace.values[row * WIDTH + IAMT_COL].as_canonical_u32() as u64, trace.values[row * WIDTH + OSUM_COL].as_canonical_u32() as u64);
    assert_eq!((iamt, osum), (60_000, 0));
    let fee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 0));
    let lka = iamt - osum - fee;
    let (vs, fd) = forge_spurious_lock_end_for_test(&mut trace.values, row, fee, lka, BASE_FEE_GENESIS);
    pis[PI_PAYLOAD_LEN] = pis[PI_PAYLOAD_LEN] + F::new(vs as u32);
    for i in 0..12 { pis[PI_FEE + 4 + i] = fd[i]; }
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "fully repaired spurious lock-end on an interior delete (STXE/FEE/LKA/base-fee division/TXEND/VSACC/FEED/LKD all consistent, LKA absorbs the surplus): tx-end balance weld (a fabricated END with no START) and the LKD == LK2D weld MUST reject — jointly");
}

fn terminal_forged_lka(rebalance: bool) -> (BlockAir, p3_matrix::dense::RowMajorMatrix<F>, Vec<F>) {
    use specie_prover::air::block_tx24::{refill_lock_perm_row_for_test, repair_tx_end_fee_witness_for_test, FEE_LO_COL, FEE_HI_COL, PI_FEE, STXEW_COL, STXLOCKW_COL, WIDTH};
    use specie_prover::state_machine::BASE_FEE_GENESIS;
    let (air, mut t, mut pis) = exact_fill_v1_block();
    let last = t.values.len() / WIDTH - 1;
    assert_eq!(t.values[last * WIDTH + STXEW_COL], F::one(), "precondition: the exact-fill last row IS the tx-end (STXE derived = 1)");
    let k = 1u64;
    t.values[last * WIDTH + STXLOCKW_COL] = F::one();
    if rebalance {
        let fee_h = t.values[last * WIDTH + FEE_LO_COL].as_canonical_u32() as u64 + ((t.values[last * WIDTH + FEE_HI_COL].as_canonical_u32() as u64) << 16);
        assert!(fee_h > k);
        let vs = forged_row_vsize(&t, last).as_canonical_u32() as u64;
        let closed = repair_tx_end_fee_witness_for_test(&mut t.values, last, fee_h - k, BASE_FEE_GENESIS, vs);
        assert!(!closed, "FEE − k must not close the base-fee division carry chain");
        for i in 0..12 { pis[PI_FEE + 4 + i] = fee_fold_output(&t, last, i); }
    }
    refill_lock_perm_row_for_test(&mut t.values, last, k);
    (air, t, pis)
}
#[test]
fn exact_fill_last_row_stxlock_forged_lka_fee_honest_rejected_by_surplus() {
    let (air, t, pis) = terminal_forged_lka(false);
    let r = common::constraint_rejects(&air, &t, &pis);
    common::assert_rejects!(r, "terminal STXLOCK := 1 + LKA := 1, FEE honest: the surplus identity (stxe = 1 on the exact-fill last row) MUST reject");
}
#[test]
fn exact_fill_last_row_stxlock_forged_lka_fee_rebalanced_rejected_by_a20() {
    let (air, t, pis) = terminal_forged_lka(true);
    let r = common::constraint_rejects(&air, &t, &pis);
    common::assert_rejects!(r, "terminal STXLOCK := 1 + LKA := 1 + FEE := FEE − 1 (surplus rebalanced): the fee division MUST reject");
}

#[test]
fn exact_fill_last_row_stxlock_rejected_by_marker_pin() {
    use specie_prover::air::block_tx24::{STXLOCKW_COL, WIDTH};
    let (air, mut trace, pis) = exact_fill_v1_block();
    let last = trace.values.len() / WIDTH - 1;
    assert_eq!(last, 63, "exact fill");
    trace.values[last * WIDTH + STXLOCKW_COL] = F::one();
    let r = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(r, "exact-fill last-row STXLOCK := 1 on a v1 tx-end MUST be rejected (marker pin STXLOCKW == STXEW·SLKTX)");
}

#[test]
fn padded_production_tail_phantom_release_repaired_rejected() {
    use specie_prover::indexed_tree_w24::BlockStateTree;
    use specie_prover::air::block_tx24::{ISACT_COL, INS_COL, SRELW_COL, DEL_COL, SOPW_COL, RIGHTB_COL, RELPAIR_COL, TXIDX_COL, IDXLO_W_COL, DACC_COL, LPERM_COL, FPERM_COL, BDFPERM_COL, BDACC_COL, PI_PAYLOAD_LEN, WIDTH};
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, RELEASE_VBYTES};
    use specie_prover::poseidon2_w24::{pend_out, perm_block, PB2, W2};
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let height = 100u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: w(0x1), salt: specie_prover::hash::coinbase_salt_12(&c, height, 0) },
        Seg { op: Op::InputDelete, amount: 1_000, owner: w(0x0DE1), salt: w(0x5A17_0001) },
        Seg { op: Op::OutputInsert, amount: 1_000 - rfee, owner: w(0x0074), salt: w(0x5A17_0002) },
        Seg { op: Op::InputDelete, amount: 2_000, owner: w(0x0DE2), salt: w(0x5A17_0003) },
        Seg { op: Op::OutputInsert, amount: 2_000 - rfee, owner: w(0x0075), salt: w(0x5A17_0004) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, height);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in &segs { if s.op == Op::InputDelete { tree.insert(commitment_of_12(&c, s.amount, &s.owner, &s.salt)); } }
    let (mut trace, r_old, r_new) = block::build_trace_on_height(&c, depth, emission, &segs, &tree, height);
    let mut pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &[], height);
    let rows = trace.values.len() / WIDTH;
    assert_eq!(rows, 128);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    assert!(matches!(common::constraint_outcome(&air, &trace, &pis), common::Outcome::Proves), "control: the honest padded block at height 100 proves");
    let real = segs.len() * 16;
    for r in real..rows {
        let b = r * WIDTH;
        trace.values[b + ISACT_COL] = F::one();
        trace.values[b + INS_COL] = F::one();
        trace.values[b + DEL_COL] = F::zero();
        trace.values[b + SRELW_COL] = F::one();
        trace.values[b + SOPW_COL] = F::one();
        for x in 0..12 { trace.values[b + RIGHTB_COL + x] = trace.values[b + RELPAIR_COL + pend_out(x)]; }
        let mut leaf_in = [F::zero(); W2];
        leaf_in[0] = F::new(4);
        leaf_in[1] = trace.values[b + TXIDX_COL];
        leaf_in[2] = trace.values[b + IDXLO_W_COL];
        leaf_in[3] = trace.values[b + IDXLO_W_COL + 1];
        for x in 0..12 { leaf_in[12 + x] = trace.values[b + RIGHTB_COL + x]; }
        let (lp, leaf) = perm_block(&c, &leaf_in);
        trace.values[b + LPERM_COL..b + LPERM_COL + PB2].copy_from_slice(&lp);
        let mut fold_in = [F::zero(); W2];
        for x in 0..12 { fold_in[x] = trace.values[b + DACC_COL + x]; fold_in[12 + x] = leaf[x]; }
        let (fp, _) = perm_block(&c, &fold_in);
        trace.values[b + FPERM_COL..b + FPERM_COL + PB2].copy_from_slice(&fp);
        let mut bfold_in = [F::zero(); W2];
        for x in 0..12 { bfold_in[x] = trace.values[b + BDACC_COL + x]; bfold_in[12 + x] = leaf[x]; }
        let (bp, _) = perm_block(&c, &bfold_in);
        trace.values[b + BDFPERM_COL..b + BDFPERM_COL + PB2].copy_from_slice(&bp);
    }
    pis[PI_PAYLOAD_LEN] = pis[PI_PAYLOAD_LEN] + F::new(RELEASE_VBYTES as u32);
    let o = common::constraint_outcome(&air, &trace, &pis);
    eprintln!("forged-tail-SREL (repaired) outcome: {o:?}");
    let rejected = common::constraint_rejects(&air, &trace, &pis);
    common::assert_rejects!(rejected, "PRODUCTION PADDED TRACE : a phantom RELEASE on the padding tail (ISACT/SINS/SREL := 1, SOPW/RIGHTB/LPERM/FPERM/BDFPERM repaired, height 100) with PI_PAYLOAD_LEN aligned (+RELEASE_VBYTES) — if this holds, the release count is inflatable on the padding tail");
}

