//! Constraint-level tests of the block AIR's occupancy equations.
//! occupancy_equivalence.rs checks the public-input builder, but that shares payload_vbytes with the
//! reference. These tests exercise the AIR's last-row equations (VSACC plus transaction, framing and
//! release bytes equals PI_PAYLOAD_LEN; BLOAD equals PI_BLOCK_LOAD). Valid traces for a two-output
//! coinbase, a release block and both together pass check_constraints and carry the expected public
//! inputs. Altered payload-length or load inputs (+-1, one coinbase output or release more or less)
//! and an altered release accumulator are each rejected, so the welds bind the fee's occupancy inputs.
//! Run with --release.
mod common;
use p3_field::{AbstractField, PrimeField32};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg, PI_BLOCK_LOAD, PI_HAS2, PI_PAYLOAD_LEN, RELACC_COL, WIDTH};
use specie_prover::hash::{bridge_derived_salt_12, coinbase_salt_12, commitment_of_12};
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{block_load, payload_vbytes, realized_fee, vsize, AGG_LAG, BASE_FEE_GENESIS, COINBASE_OUTPUT_VBYTES, EMISSION_INITIAL, RELEASE_VBYTES};

const DEPTH: usize = 14;
fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

struct Built { air: BlockAir, trace: p3_matrix::dense::RowMajorMatrix<F>, pis: Vec<F>, n_cb: u64, n_rel: u64, txs: Vec<(u8, usize, usize)> }

fn build(n_cb: u64, n_rel: u64, seed: u64) -> Built {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(seed);
    let h = AGG_LAG + 1;
    let emission = EMISSION_INITIAL;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_in = 5_000u64;
    let mut segs = Vec::new();
    if n_cb == 1 {
        segs.push(Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, h, 0) });
    } else {
        segs.push(Seg { op: Op::CoinbaseInsert, amount: emission - 10_000_000, owner: nd12(&mut r), salt: coinbase_salt_12(&c, h, 0) });
        segs.push(Seg { op: Op::CoinbaseInsert, amount: 10_000_000, owner: nd12(&mut r), salt: coinbase_salt_12(&c, h, 1) });
    }
    let (o, s) = (nd12(&mut r), nd12(&mut r));
    let mut tree = BlockStateTree::new(c.clone(), DEPTH);
    tree.insert(commitment_of_12(&c, a_in, &o, &s));
    segs.push(Seg { op: Op::InputDelete, amount: a_in, owner: o, salt: s });
    segs.push(Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) });
    for _ in 0..n_rel {
        let nf = nd12(&mut r);
        segs.push(Seg::bridge_release(&c, nf, 25_000, h, nd12(&mut r)));
    }
    let ops: Vec<Op> = segs.iter().enumerate().map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op }).collect();
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, h);
    let (trace, r_old, r_new) = block::build_trace_on_height(&c, DEPTH, emission, &segs, &tree, h);
    let pis = block::public_inputs_expiry(&c, &r_old, &r_new, emission, &segs, &[], h);
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: h };
    Built { air, trace, pis, n_cb, n_rel, txs: vec![(1, 1, 1)] }
}

fn holds(b: &Built, pis: &[F], trace: &p3_matrix::dense::RowMajorMatrix<F>) -> common::Outcome {
    let pis: Vec<F> = pis.to_vec();
    common::constraint_outcome(&b.air, trace, &pis)
}

fn check_shape(n_cb: u64, n_rel: u64, seed: u64) {
    let b = build(n_cb, n_rel, seed);
    let tag = format!("[{n_cb} coinbase output(s), {n_rel} release(s)]");
    common::assert_proves(&format!("{tag} control: the valid trace must satisfy the AIR"), holds(&b, &b.pis, &b.trace));
    let want_pl = payload_vbytes(n_cb, b.txs.iter().copied(), n_rel);
    let want_ld = block_load(n_cb, 1, 1, 0, 0, n_rel);
    assert_eq!(b.pis[PI_PAYLOAD_LEN].as_canonical_u32() as u64, want_pl, "{tag} PI_PAYLOAD_LEN == payload_vbytes");
    assert_eq!(b.pis[PI_BLOCK_LOAD].as_canonical_u32() as u64, want_ld, "{tag} PI_BLOCK_LOAD == block_load");
    assert_eq!(b.pis[PI_HAS2], F::from_bool(n_cb == 2), "{tag} has2 PI");
    let tamper = |idx: usize, delta: i64| -> Vec<F> {
        let mut p = b.pis.clone();
        p[idx] = if delta >= 0 { p[idx] + F::from_canonical_u64(delta as u64) } else { p[idx] - F::from_canonical_u64((-delta) as u64) };
        p
    };
    for (what, idx, d) in [
        ("payload +1", PI_PAYLOAD_LEN, 1i64), ("payload −1", PI_PAYLOAD_LEN, -1),
        ("payload + one release (152)", PI_PAYLOAD_LEN, RELEASE_VBYTES as i64),
        ("payload − one release (152)", PI_PAYLOAD_LEN, -(RELEASE_VBYTES as i64)),
        ("payload + one coinbase output (56)", PI_PAYLOAD_LEN, COINBASE_OUTPUT_VBYTES as i64),
        ("payload − one coinbase output (56)", PI_PAYLOAD_LEN, -(COINBASE_OUTPUT_VBYTES as i64)),
        ("load +1", PI_BLOCK_LOAD, 1), ("load −1", PI_BLOCK_LOAD, -1),
    ] {
        common::assert_constraint_rejected(
            &format!("{tag} altered occupancy PI ({what}) MUST be rejected by the last-row weld"),
            holds(&b, &tamper(idx, d), &b.trace),
        );
    }
    if n_rel > 0 {
        let mut t = b.trace.clone();
        let last = t.values.len() / WIDTH - 1;
        t.values[last * WIDTH + RELACC_COL] -= F::one();
        let p = tamper(PI_PAYLOAD_LEN, -(RELEASE_VBYTES as i64));
        common::assert_constraint_rejected(
            &format!("{tag} an altered release accumulator (RELACC −1, PI priced to match) MUST be rejected"),
            holds(&b, &p, &t),
        );
    }
    eprintln!("{tag} OK: valid trace accepted (payload_vbytes {want_pl}, load {want_ld}); 8 PI tampers + accumulator tamper rejected");
}

#[test] fn occupancy_air_one_coinbase_no_release() { check_shape(1, 0, 0x0CC1); }
#[test] fn occupancy_air_two_coinbase_outputs() { check_shape(2, 0, 0x0CC2); }
#[test] fn occupancy_air_one_release() { check_shape(1, 1, 0x0CC3); }
#[test] fn occupancy_air_two_coinbase_and_two_releases() { check_shape(2, 2, 0x0CC4); }
