# PoC sketch: matured insert after the transactions satisfies the block AIR

Status: NOT RUN (no cargo in the audit container). The test below is a sketch to drop into
`targets/specie/specie/prover/validity/tests/` in a throwaway copy (never edit `targets/` in place).

It reuses the harness of the existing test
`pq_w24_bridge_lock_l2.rs::lock_seg_via_matured_separator_after_v1_tx_is_unprovable`, which already
builds the base trace `[CoinbaseInsert, InputDelete, OutputInsert, MaturedCoinbaseInsert, ...]`
with the honest builder. That test only checks that the forged lock after the matured segment is
rejected. This sketch drops the lock and asserts the opposite.

```rust
#[test]
fn matured_after_tx_is_provable_and_exec_root_is_off_p5() {
    // same imports / helpers as pq_w24_bridge_lock_l2.rs (common, nd12, tx_message, realized_fee, vsize ...)
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x5EED);
    let a_in = 500_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete,    amount: a_in,      owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert,   amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::MaturedCoinbaseInsert, amount: 50_000_000, owner: nd12(&mut r), salt: nd12(&mut r) }, // P5 says: first
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(rfee + 1_000, 1_000_000u64)];
    let msgs = vec![tx_message(&c, &block::block_tx_dig_seeds(&c, &segs, &txfe)[0])];
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    // 1. The AIR accepts this order.
    assert!(!common::constraint_rejects(&air, &trace, &pis), "matured-after-tx trace must satisfy the AIR (finding)");
    // 2. The op digest it proves is not the P5 executionRoot of the same operations.
    let slots = block::last_trace_slots();
    let cm = |s: &Seg| commitment_of_12(&c, s.amount, &s.owner, &s.salt);
    let p5 = exec_digest_12_txbound(&c, &[
        (2, 0, slots[3], cm(&segs[3])),   // matured first, tx_index 0  (node: BuildBlockOps)
        (0, 1, slots[1], cm(&segs[1])),
        (1, 1, slots[2], cm(&segs[2])),
    ]);
    let proved: Word12 = core::array::from_fn(|i| pis[3 * 12 + 6 + i]);
    assert_ne!(proved, p5, "circuit op digest (matured leaf tx_index=1, last) differs from the node's P5 executionRoot");
}
```

Expected result if the finding holds: both assertions pass. If assertion 1 fails, the AIR has an
ordering constraint this audit did not find and the issue is invalid.

Full-path confirmation: build a regtest block whose height pops a non-empty ring slot, prove it with
a fold whose `prove.rs` segment builder is patched (in a copy) to emit the matured segment after the
transaction segments, set the header `executionRoot` to the block proof's PI[42..54), and check that
(a) the aggregate verifies via `specie_fold_verify_aggregate`, and (b) the node's
`NodeContext::DeriveCheckedEffects` returns `PayloadOutcome::Mismatch` for that header with the
honest body.
