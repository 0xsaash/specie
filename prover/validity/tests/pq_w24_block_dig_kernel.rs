//! Checks the native transaction-digest kernel of the width-24 block AIR (block_tx24).
//! block_tx_dig_seeds rebuilds each transaction's digest seed from the block's segment stream and the
//! per-tx (fee_max, expiry_height) pairs. That seed must equal tx_wire::dig, the value the signature
//! signs, for 2-in/2-out, 5-in/3-out and 32-in/32-out shapes and for multi-tx blocks.
//! A wrong expiry must change the seed. The dig_thread final values and the DIGACC trace column filled
//! by build_trace_expiry must also match the kernel seeds. These are native checks: nothing is proven.

use specie_prover::air::block_tx24::{block_tx_dig_seeds, Op, Seg};
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::tx_wire::{self, dig};

fn tx_to_segs(tx: &tx_wire::WireTx) -> (Vec<Seg>, Vec<(u64, u64)>) {
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: 5_000_000, owner: ZERO12, salt: ZERO12 }];
    for i in &tx.inputs {
        segs.push(Seg { op: Op::InputDelete, amount: i.amount, owner: i.owner, salt: i.salt });
    }
    for o in &tx.outputs {
        segs.push(Seg { op: Op::OutputInsert, amount: o.amount, owner: o.owner, salt: o.salt });
    }
    (segs, vec![(tx.fee_max, tx.expiry_height)])
}

#[test]
fn block_dig_kernel_matches_tx_wire_dig() {
    let c = Consts24::frozen();
    for tx in [
        tx_wire::worked_example(),
        tx_wire::worked_example_5in3out(),
        tx_wire::worked_example_32in32out(),
    ] {
        let (segs, txfe) = tx_to_segs(&tx);
        let seeds = block_tx_dig_seeds(&c, &segs, &txfe);
        assert_eq!(seeds.len(), 1, "one tx");
        assert_eq!(seeds[0], dig(&c, &tx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap(), "kernel seed == tx_wire::dig");
    }

    let a = tx_wire::worked_example();
    let b = tx_wire::worked_example_5in3out();
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: 5_000_000, owner: ZERO12, salt: ZERO12 }];
    let push_tx = |segs: &mut Vec<Seg>, tx: &tx_wire::WireTx| {
        for i in &tx.inputs { segs.push(Seg { op: Op::InputDelete, amount: i.amount, owner: i.owner, salt: i.salt }); }
        for o in &tx.outputs { segs.push(Seg { op: Op::OutputInsert, amount: o.amount, owner: o.owner, salt: o.salt }); }
    };
    push_tx(&mut segs, &a);
    push_tx(&mut segs, &b);
    let txfe = vec![(a.fee_max, a.expiry_height), (b.fee_max, b.expiry_height)];
    let seeds = block_tx_dig_seeds(&c, &segs, &txfe);
    assert_eq!(seeds.len(), 2);
    assert_eq!(seeds[0], dig(&c, &a, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap(), "tx 0 seed");
    assert_eq!(seeds[1], dig(&c, &b, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap(), "tx 1 seed");

    let bad = vec![(a.fee_max, a.expiry_height + 1), (b.fee_max, b.expiry_height)];
    let seeds2 = block_tx_dig_seeds(&c, &segs, &bad);
    assert_ne!(seeds2[0], dig(&c, &a, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap(), "wrong expiry -> wrong seed");
    let _: Word12 = seeds2[0];
}

#[test]
fn dig_thread_final_matches_kernel() {
    use specie_prover::air::block_tx24::{block_tx_dig_seeds, dig_thread};
    let c = Consts24::frozen();
    let a = tx_wire::worked_example_5in3out();
    let b = tx_wire::worked_example();
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: 5_000_000, owner: ZERO12, salt: ZERO12 }];
    for tx in [&a, &b] {
        for i in &tx.inputs { segs.push(Seg { op: Op::InputDelete, amount: i.amount, owner: i.owner, salt: i.salt }); }
        for o in &tx.outputs { segs.push(Seg { op: Op::OutputInsert, amount: o.amount, owner: o.owner, salt: o.salt }); }
    }
    let txfe = vec![(a.fee_max, a.expiry_height), (b.fee_max, b.expiry_height)];
    let seeds = block_tx_dig_seeds(&c, &segs, &txfe);
    let thread = dig_thread(&c, &segs, &txfe, &[]);
    assert_eq!(thread.len(), segs.len(), "one entry per segment");
    assert_eq!(thread[8].1, seeds[0], "tx a final digacc == its seed");
    assert_eq!(thread[12].1, seeds[1], "tx b final digacc == its seed");
    assert!(!thread[0].3, "coinbase is not a fold row");
    assert!(thread[1].3, "first input is a fold row");
    assert_ne!(thread[1].0, ZERO12, "tx-start digin is the version limb, not ZERO");
}

#[test]
fn digacc_generation_fill_reaches_seed() {
    use p3_matrix::Matrix;
    use specie_prover::air::block_tx24::{
        block_tx_dig_seeds, build_trace_expiry, DIGACC_COL, W0F_COL, WIDTH,
    };
    use specie_prover::poseidon2_w24::N2;
    let c = Consts24::frozen();
    let a = tx_wire::worked_example_5in3out();
    let b = tx_wire::worked_example();
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: 5_000_000, owner: ZERO12, salt: ZERO12 }];
    for tx in [&a, &b] {
        for i in &tx.inputs { segs.push(Seg { op: Op::InputDelete, amount: i.amount, owner: i.owner, salt: i.salt }); }
        for o in &tx.outputs { segs.push(Seg { op: Op::OutputInsert, amount: o.amount, owner: o.owner, salt: o.salt }); }
    }
    let txfe = vec![(a.fee_max, a.expiry_height), (b.fee_max, b.expiry_height)];
    let seeds = block_tx_dig_seeds(&c, &segs, &txfe);
    let depth = 30usize;
    let h = depth + 2;
    let (trace, _r, _rn) = build_trace_expiry(&c, depth, 5_000_000, &segs, &[], 0, &[], &txfe, 0);
    assert_eq!(trace.width(), WIDTH);
    let read = |row: usize, col: usize| -> Word12 {
        core::array::from_fn(|i| trace.values[row * WIDTH + col + i])
    };
    assert_eq!(read(9 * h, DIGACC_COL), seeds[0], "DIGACC after tx a == seed a");
    assert_eq!(read(13 * h, DIGACC_COL), seeds[1], "DIGACC after tx b == seed b");
    use specie_prover::poseidon2::F as PF;
    let w0f = read(h + 1, W0F_COL);
    assert_eq!(w0f[0], PF::new(5), "W0F n_in");
    assert_eq!(w0f[1], PF::new(3), "W0F n_out");
    assert_eq!(w0f[2], PF::new((a.fee_max & 0xFFFF) as u32), "W0F fee_lo");
    assert_eq!(w0f[4], PF::new((a.expiry_height & 0xFFFF) as u32), "W0F exp_lo");
    let _ = N2;
}
