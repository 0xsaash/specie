//! Tests the transaction-boundary kernel of the width-24 block AIR.
//! The AIR takes transaction boundaries as an explicit witnessed structure and enforces at least
//! one output per transaction (each transaction's last operation is an insert). Checked here:
//!   * honest blocks prove;
//!   * the op stream [del, del, ins] proves only as one merged, valid 2-in/1-out transaction;
//!     grouping it as two transactions (the first with 0 outputs) is unprovable;
//!   * a trailing 0-output transaction is unprovable.
//! Run in release mode.

use p3_uni_stark::{prove, verify};
use specie_prover::air::block_tx_kernel24::{build_trace, public_inputs, BlockTxKernelAir, OpRow};
use specie_prover::config::make_config;

const DEL: OpRow = (false, false);
const DEL_BEGIN: OpRow = (false, true);
const INS: OpRow = (true, false);

#[test]
fn honest_blocks_prove() {
    let cfg = make_config();
    let air = BlockTxKernelAir;

    let (trace, n_tx) = build_trace(&[DEL_BEGIN, DEL, INS]);
    let pis = public_inputs(n_tx);
    assert_eq!(n_tx, 1);
    let proof = prove(&cfg, &air, trace, &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "one 2-in/1-out tx proves");

    let (t2, n2) = build_trace(&[DEL_BEGIN, INS, DEL_BEGIN, INS]);
    let p2is = public_inputs(n2);
    assert_eq!(n2, 2);
    let p2 = prove(&cfg, &air, t2, &p2is);
    assert!(verify(&cfg, &air, &p2, &p2is).is_ok(), "two 1-in/1-out txs prove");

    let (t3, n3) = build_trace(&[DEL_BEGIN, INS, INS]);
    let p3is = public_inputs(n3);
    let p3 = prove(&cfg, &air, t3, &p3is);
    assert!(verify(&cfg, &air, &p3, &p3is).is_ok(), "one 1-in/2-out tx proves");
}

#[test]
fn merged_grouping_proves_two_tx_grouping_is_unprovable() {
    let cfg = make_config();
    let air = BlockTxKernelAir;

    let (merged, nm) = build_trace(&[DEL_BEGIN, DEL, INS]);
    let mpis = public_inputs(nm);
    let mp = prove(&cfg, &air, merged, &mpis);
    assert!(verify(&cfg, &air, &mp, &mpis).is_ok(), "op stream proves as the MERGED valid tx");

    let (two_tx, nt) = build_trace(&[DEL_BEGIN, DEL_BEGIN, INS]);
    let tpis = public_inputs(nt);
    assert_eq!(nt, 2, "the malicious witness claims two transactions");
    let tp = prove(&cfg, &air, two_tx, &tpis);
    assert!(
        verify(&cfg, &air, &tp, &tpis).is_err(),
        "FIX (by construction): grouping the 0-output tx A + tx B is UNPROVABLE — a tx cannot end on a delete"
    );
}

#[test]
fn a_trailing_zero_output_tx_is_unprovable() {
    let cfg = make_config();
    let air = BlockTxKernelAir;
    let (t, n) = build_trace(&[DEL_BEGIN, INS, DEL_BEGIN]);
    let pis = public_inputs(n);
    let p = prove(&cfg, &air, t, &pis);
    assert!(
        verify(&cfg, &air, &p, &pis).is_err(),
        "a trailing 0-output tx is unprovable (made structural, not accidental)"
    );
}
