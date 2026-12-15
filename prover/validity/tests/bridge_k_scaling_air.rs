//! Block AIR (`block_tx24`) constraints for multiple bridge operations in one block.
//! A v2 `BRIDGE_LOCK` floating change must be at least FLOOR (21,000); a v1 one-output
//! consolidation stays FLOOR-exempt. Lock amount is at least MIN_LOCK_AMOUNT (21,084).
//! A `BRIDGE_RELEASE` derives `release_fee`, requires `net == gross - fee >= FLOOR` and
//! `gross <= MAX_RELEASE_AMOUNT`, binds gross into op-word limbs 4-5 (the 21,249 / 21,250
//! rounding pair), and accumulates fees into coinbase `AREL`; release-free blocks pin
//! every release witness column to 0. A two-output coinbase totaling `A_MAX + 1` passes;
//! +-1 over/under-claim rejects. Bridge txs form a contiguous suffix of the body.
//! Run with `--release` (debug `check_constraints` panics on intended negatives).

mod common;

use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{
    self as block, BlockAir, Op, Seg, AREL_COL, RELF_LO_COL, RELG_LO_COL, REL_WIT_LO, WIDTH,
};
use specie_prover::bridge_register::REGISTRATION_FEE;
use specie_prover::hash::{
    bridge_derived_salt_12, coinbase_salt_12, commitment_of_12, A_MAX,
};
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{
    emission, realized_fee, release_fee, release_net, sec_fee, vsize, AGG_LAG, BASE_FEE_GENESIS,
    FLOOR, F_FEE, HALVING_INTERVAL, MAX_RELEASE_AMOUNT, MIN_LOCK_AMOUNT,
};

const DEPTH: usize = 14;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() % 0x7F00_0001))
}

fn check_at_height(
    c: &Consts24,
    segs: &[Seg],
    height: u64,
    emission: u64,
    patch: impl FnOnce(&mut Vec<F>),
) -> (common::Outcome, Vec<F>) {
    let (air, trace, pis) = trace_at_height(c, segs, height, emission, DEPTH);
    let mut vals = trace.values;
    patch(&mut vals);
    let patched = RowMajorMatrix::new(vals, WIDTH);
    let out = common::constraint_outcome(&air, &patched, &pis);
    (out, pis)
}

fn trace_at_height(c: &Consts24, segs: &[Seg], height: u64, emission: u64, depth: usize)
    -> (BlockAir, RowMajorMatrix<F>, Vec<F>)
{
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for s in segs {
        if matches!(s.op, Op::InputDelete | Op::InputDeleteLock) {
            tree.insert(commitment_of_12(c, s.amount, &s.owner, &s.salt));
        }
    }
    let ops: Vec<Op> = segs
        .iter()
        .enumerate()
        .map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op })
        .collect();
    let (trace, r_old, r_new) = block::build_trace_on_height(c, depth, emission, segs, &tree, height);
    let mut pis = block::public_inputs_fee(c, &r_old, &r_new, emission, BASE_FEE_GENESIS, segs);
    pis[block::PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    let air = BlockAir {
        c: c.clone(),
        depth,
        segs: segs.len(),
        ops,
        economics: true,
        derive_emission: false,
        height,
    };
    (air, trace, pis)
}

fn check_compact_bridge_schedule(c: &Consts24, segs: &[Seg], height: u64, emission: u64) {
    use block::compact::{pack_trace, CompactBlockAir};
    let (air, wide, pis) = trace_at_height(c, segs, height, emission, 30);
    let compact = pack_trace(&air, wide.clone());
    let compact_air = CompactBlockAir(&air);
    common::assert_proves("compact K=32 mixed block", common::constraint_outcome(&compact_air, &compact, &pis));
    let (used, lane4, lane5) = check_shared_rows(c, segs, &wide, &compact, air.depth);
    assert_eq!(used, [true, false, true, true, true, true, true]);
    assert_eq!(lane4, [true; 4]);
    assert_eq!(lane5, [true; 3]);
    let segment_height = air.depth + 2;
    let mut observed = [false; 4];
    let mut active_tag = None;
    let mut earlier_delete = false;
    let idle = specie_prover::poseidon2_w24::perm_block(c, &[F::zero(); 24]).0;
    for (r, (old, new)) in wide.values.chunks_exact(wide.width)
        .zip(compact.values.chunks_exact(compact.width)).enumerate() {
        let op = segs.get(r / segment_height).map(|s| s.op);
        let pos = r % segment_height;
        let release = matches!(op, Some(Op::BridgeRelease { .. }));
        let key = (op == Some(Op::BridgeLock) && (pos < 2 || pos + 2 == segment_height))
            || (op == Some(Op::BridgeRegister) && pos == 0);
        let tag = op == Some(Op::OutputInsert) && pos == 1
            && earlier_delete && segs.get(r / segment_height + 1).map(|s| s.op) != Some(Op::OutputInsert);
        let requests = [release, key, tag];
        assert_eq!([new[3745], new[3750], new[3755]], requests.map(|b| F::new(u32::from(b))), "row {r}");
        assert!(requests.iter().filter(|&&b| b).count() <= 1);
        let owner = requests.iter().position(|&b| b).unwrap_or(3);
        observed[owner] = true;
        let reference = if owner < 3 {
            let base = block::PERM_BASES[[6, 11, 16][owner]];
            &old[base..base+idle.len()]
        } else {
            assert!(new[3695..3719].iter().all(|&v| v == F::zero()), "lane 6 idle inputs, row {r}");
            &idle[..]
        };
        assert_eq!(&new[3193..3193+idle.len()], reference, "lane 6 permutation, row {r}");
        earlier_delete |= matches!(op, Some(Op::InputDelete | Op::InputDeleteLock)) && pos+1 == segment_height;
        assert_eq!(new[3756], F::new(u32::from(tag)), "lane 7 request, row {r}");
        let change_cells = if tag {
            active_tag = Some(r);
            assert_eq!(new[3719..3731], new[3384..3396], "tag input, row {r}");
            assert_eq!(new[3731..3743], new[12..24], "salt input, row {r}");
            assert_eq!(new[421..433], new[3599..3611], "digest consumer, row {r}");
            let prev = &compact.values[(r-1)*compact.width..r*compact.width];
            assert_eq!(new[436..448], prev[12..24], "latched owner, row {r}");
            let base = block::PERM_BASES[17];
            &old[base..base+idle.len()]
        } else {
            assert!(new[3719..3743].iter().all(|&v| v == F::zero()), "lane 7 idle inputs, row {r}");
            &idle[..]
        };
        assert_eq!(&new[3408..3408+idle.len()], change_cells, "lane 7 permutation, row {r}");
    }
    assert!(observed.into_iter().all(|seen| seen));
    let release_row = segs.iter().position(|seg| matches!(seg.op, Op::BridgeRelease(..))).unwrap()
        * segment_height + 1;
    let mut wrong_leaf = compact.clone();
    let offset = release_row * wrong_leaf.width;
    assert_eq!(&wrong_leaf.values[offset + 3746..offset + 3749], &[F::one(); 3]);
    wrong_leaf.values[offset + 3746] = F::zero();
    common::assert_constraint_rejected("disabled shared release leaf",
        common::constraint_outcome(&compact_air, &wrong_leaf, &pis));
    wrong_leaf.values[offset + 3746] = F::one();
    wrong_leaf.values[offset + 3623 + 5] += F::one();
    common::assert_constraint_rejected("altered high gross limb in the shared leaf",
        common::constraint_outcome(&compact_air, &wrong_leaf, &pis));
    let mut changed = compact;
    let row = active_tag.unwrap();
    changed.values[row * changed.width + 3695] += F::one();
    common::assert_constraint_rejected("wrong tag input on active shared lane",
        common::constraint_outcome(&compact_air, &changed, &pis));
}

fn check_shared_rows(c: &Consts24, segs: &[Seg], wide: &RowMajorMatrix<F>,
    compact: &RowMajorMatrix<F>, depth: usize) -> ([bool; 7], [bool; 4], [bool; 3]) {
    use specie_prover::poseidon2_w24::{perm_block, PB2, W2};
    let sites = [3, 4, 7, 10, 12, 13, 18];
    let flags = [3743, 3744, 3746, 3749, 3751, 3752, 3757];
    let base = 2548;
    let h = depth + 2;
    let idle = perm_block(c, &[F::zero(); W2]).0;
    let mut used = [false; 7];
    let mut lane4_seen = [false; 4];
    let mut lane5_seen = [false; 3];
    let mut earlier_delete = false;
    let mut saw_idle = false;
    for (r, (old, new)) in wide.values.chunks_exact(wide.width)
        .zip(compact.values.chunks_exact(compact.width)).enumerate() {
        let seg = r / h;
        let pos = r % h;
        let op = segs.get(seg).map(|s| s.op);
        for (i, start) in [1903, 2118, 2333].into_iter().enumerate() {
            let from = block::PERM_BASES[i];
            assert_eq!(&new[start..start+PB2], &old[from..from+PB2], "dedicated lane {i}, row {r}");
        }
        if matches!(op, Some(Op::BridgeRelease(..))) {
            assert_eq!(new[3745], F::one(), "release request, row {r}");
            assert_eq!(&new[3695..3707], &old[263..275], "PO to release pair, row {r}");
            assert_eq!(&new[3707..3719], &old[2216..2228], "nullifier to release pair, row {r}");
        }
        let gross = match op { Some(Op::BridgeRelease(_, gross)) => gross, _ => 0 };
        let limbs = [F::new((gross & 0xffff) as u32), F::new(((gross >> 16) & 0xffff) as u32)];
        assert_eq!(&old[RELG_LO_COL..RELG_LO_COL + 2], &limbs, "wide release gross on row {r}");
        assert_eq!(&new[1756..1758], &limbs, "compact release gross on row {r}");
        if pos == 1 && matches!(op, Some(Op::BridgeRelease(..))) {
            assert_eq!(&new[3623 + 4..3623 + 6], &limbs, "release leaf input on row {r}");
        }
        let next = segs.get(seg + 1).map(|s| s.op);
        let coinbase = op == Some(Op::CoinbaseInsert);
        let delete = matches!(op, Some(Op::InputDelete | Op::InputDeleteLock));
        let out = op == Some(Op::OutputInsert);
        let lock_host = (out || delete) && next == Some(Op::BridgeLock);
        let reg_host = out && next == Some(Op::BridgeRegister);
        let end = (out && next != Some(Op::OutputInsert)) || (delete && lock_host);
        let seed_final = (out && end && !lock_host && !reg_host)
            || matches!(op, Some(Op::BridgeLock | Op::BridgeRegister));
        let lane4 = [
            op.is_some() && !coinbase && pos == 1, delete && pos == 0,
            seed_final && h >= 19 && (2..18).contains(&pos),
        ];
        let enables = [new[3747], new[3753], new[3758]];
        assert_eq!(enables, lane4.map(|on| F::new(u32::from(on))), "lane 4 flags, row {r}");
        let mut active = lane4.iter().enumerate().filter(|(_, on)| **on);
        let source = if let Some((site, _)) = active.next() {
            assert!(active.next().is_none(), "multiple lane 4 requests, row {r}");
            lane4_seen[site] = true;
            if site == 0 {
                assert_eq!(&new[3647+12..3647+24], &new[2739..2751], "leaf to digest, row {r}");
            }
            let start = block::PERM_BASES[[8, 14, 19][site]];
            &old[start..start+PB2]
        } else {
            lane4_seen[3] = true;
            assert!(new[3647..3647+W2].iter().all(|v| *v == F::zero()));
            &idle[..]
        };
        assert_eq!(&new[2763..2763+PB2], source, "lane 4 permutation, row {r}");
        let bridge = pos == 1 && matches!(op, Some(Op::BridgeLock | Op::BridgeRelease(..) | Op::BridgeRegister));
        let digest = (pos == 1 && (delete || (out && earlier_delete)))
            || (lock_host && (2..=4).contains(&pos)) || (reg_host && pos == 2);
        assert_eq!([new[3748], new[3754]], [bridge, digest].map(F::from_bool), "lane 5 flags, row {r}");
        let lane5_cells = match (bridge, digest) {
            (true, false) => {
                lane5_seen[0] = true;
                assert_eq!(&new[3683..3695], &new[2739..2751], "leaf to bridge fold, row {r}");
                let start = block::PERM_BASES[9];
                &old[start..start+PB2]
            }
            (false, true) => {
                lane5_seen[1] = true;
                let start = block::PERM_BASES[15];
                &old[start..start+PB2]
            }
            (false, false) => {
                lane5_seen[2] = true;
                assert!(new[3671..3671+W2].iter().all(|v| *v == F::zero()));
                &idle[..]
            }
            (true, true) => panic!("multiple lane 5 requests, row {r}"),
        };
        assert_eq!(&new[2978..2978+PB2], lane5_cells, "lane 5 permutation, row {r}");
        earlier_delete |= delete && pos + 1 == h;
        let expected = [
            coinbase && seg == 0 && pos == 1, coinbase && seg == 1 && pos == 1,
            op.is_some() && !coinbase && pos == 1,
            (lock_host && (2..=4).contains(&pos)) || (reg_host && pos == 2),
            end && pos + 1 == h, delete && pos == 0, seed_final && pos == 2 && h >= 19,
        ];
        let mut reference: &[F] = &idle;
        let mut active = None;
        for i in 0..sites.len() {
            assert_eq!(new[flags[i]], F::from_bool(expected[i]), "row {r}, site {}", sites[i]);
            if expected[i] {
                assert!(active.replace(i).is_none(), "shared-lane overlap at row {r}");
                used[i] = true;
                let start = block::PERM_BASES[sites[i]];
                reference = &old[start..start + PB2];
            }
        }
        saw_idle |= active.is_none();
        assert_eq!(&new[base..base + PB2], reference, "lane-3 cells at row {r}");
    }
    assert!(saw_idle);
    (used, lane4_seen, lane5_seen)
}

#[test]
fn v2_lock_change_floor_boundary() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let rfee_v2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let a_lock = MIN_LOCK_AMOUNT + 10_000;

    let build_v2 = |target_change: u64, seed: u64| -> Vec<Seg> {
        let mut r = SmallRng::seed_from_u64(seed);
        let needed = a_lock + rfee_v2 + target_change;
        let mut a_in = needed;
        while a_in - sec_fee(0, a_in) < needed {
            a_in += 1;
        }
        assert_eq!(a_in - sec_fee(0, a_in), needed);
        let sec = sec_fee(0, a_in);
        vec![
            Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r), salt: coinbase_salt_12(&c, 0, 0) },
            Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: target_change, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 },
        ]
    };

    let (o_ok, _) = check_at_height(&c, &build_v2(FLOOR, 0x91_01), 0, emission, |_| {});
    common::assert_proves("v2 lock with change == FLOOR (21,000) must pass", o_ok);

    let (o_bad, _) = check_at_height(&c, &build_v2(FLOOR - 1, 0x91_02), 0, emission, |_| {});
    common::assert_constraint_rejected("v2 lock with change == FLOOR - 1 (20,999) must reject", o_bad);

    let mut r = SmallRng::seed_from_u64(0x91_03);
    let rfee_v1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let needed = (FLOOR - 1) + rfee_v1;
    let mut a_in = needed;
    while a_in - sec_fee(0, a_in) < needed {
        a_in += 1;
    }
    let sec = sec_fee(0, a_in);
    let v1_segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r), salt: coinbase_salt_12(&c, 0, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_in - sec - rfee_v1, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let (o_v1, _) = check_at_height(&c, &v1_segs, 0, emission, |_| {});
    common::assert_proves("v1 1-output consolidation below FLOOR remains exempt", o_v1);
}

#[test]
fn lock_minimum_boundary() {
    let c = Consts24::frozen();
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let change = 50_000u64;

    let build = |a_lock: u64, seed: u64| -> Vec<Seg> {
        let mut r = SmallRng::seed_from_u64(seed);
        let a_in = a_lock + rfee + change;
        let sec = sec_fee(0, a_in);
        vec![
            Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r), salt: coinbase_salt_12(&c, 0, 0) },
            Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::OutputInsert, amount: change - sec, owner: nd12(&mut r), salt: nd12(&mut r) },
            Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(&mut r), salt: ZERO12 },
        ]
    };

    common::assert_proves(
        "a_lock == MIN_LOCK_AMOUNT (21,084) passes",
        check_at_height(&c, &build(MIN_LOCK_AMOUNT, 1), 0, emission, |_| {}).0,
    );
    common::assert_constraint_rejected(
        "a_lock == MIN_LOCK_AMOUNT - 1 (21,083) rejects",
        check_at_height(&c, &build(MIN_LOCK_AMOUNT - 1, 2), 0, emission, |_| {}).0,
    );
    common::assert_constraint_rejected(
        "old minimum F_FEE + FLOOR (21,002) rejects",
        check_at_height(&c, &build(F_FEE + FLOOR, 3), 0, emission, |_| {}).0,
    );
}

#[test]
fn release_rounding_pair_caps_and_off_gate_determinacy() {
    let c = Consts24::frozen();
    let h_term = 11 * HALVING_INTERVAL;
    let emission = emission(h_term);
    let mut r = SmallRng::seed_from_u64(0x92_40);
    let cb_owner = nd12(&mut r);
    let nf = nd12(&mut r);
    let dest = nd12(&mut r);

    assert_eq!(release_fee(h_term, 21_249), 84);
    assert_eq!(release_fee(h_term, 21_250), 85);
    assert_eq!(release_net(h_term, 21_249), Some(21_165));
    assert_eq!(release_net(h_term, 21_250), Some(21_165));

    let mk_rel = |gross: u64, net_override: Option<u64>, fee_override: Option<u64>| -> Vec<Seg> {
        let fee = fee_override.unwrap_or_else(|| release_fee(h_term, gross));
        let net = net_override.unwrap_or_else(|| gross.saturating_sub(fee));
        vec![
            Seg {
                op: Op::CoinbaseInsert,
                amount: emission + fee,
                owner: cb_owner,
                salt: coinbase_salt_12(&c, h_term, 0),
            },
            Seg {
                op: Op::BridgeRelease(nf, gross),
                amount: net,
                owner: dest,
                salt: bridge_derived_salt_12(&c, &nf),
            },
        ]
    };

    let (o_249, pis_249) = check_at_height(&c, &mk_rel(21_249, None, None), h_term, emission, |_| {});
    let (o_250, pis_250) = check_at_height(&c, &mk_rel(21_250, None, None), h_term, emission, |_| {});
    common::assert_proves("rounding pair: gross=21,249 (fee=84, net=21,165) passes", o_249);
    common::assert_proves("rounding pair: gross=21,250 (fee=85, net=21,165) passes", o_250);

    assert_ne!(
        &pis_249[3 * 12 + 6..4 * 12 + 6],
        &pis_250[3 * 12 + 6..4 * 12 + 6],
        "executionRoot must distinguish gross=21,249 from gross=21,250 despite identical net=21,165"
    );
    assert_ne!(
        &pis_249[block::PI_BRIDGE_OP_DIGEST..block::PI_BRIDGE_OP_DIGEST + 12],
        &pis_250[block::PI_BRIDGE_OP_DIGEST..block::PI_BRIDGE_OP_DIGEST + 12],
        "bridgeOpDigest must distinguish gross=21,249 from gross=21,250 despite identical net=21,165"
    );

    common::assert_constraint_rejected(
        "gross=21,249 over-claiming coinbase fee=85 rejects",
        check_at_height(&c, &mk_rel(21_249, Some(21_165), Some(85)), h_term, emission, |_| {}).0,
    );
    common::assert_constraint_rejected(
        "gross=21,250 under-claiming coinbase fee=84 rejects",
        check_at_height(&c, &mk_rel(21_250, Some(21_165), Some(84)), h_term, emission, |_| {}).0,
    );
    common::assert_constraint_rejected(
        "gross=21,250 claiming net=21,166 (off by +1) rejects",
        check_at_height(&c, &mk_rel(21_250, Some(21_166), Some(85)), h_term, emission, |_| {}).0,
    );

    common::assert_proves(
        "tight lower bound: gross=MIN_LOCK_AMOUNT (21,084) -> net=21,000 == FLOOR passes",
        check_at_height(&c, &mk_rel(MIN_LOCK_AMOUNT, None, None), h_term, emission, |_| {}).0,
    );
    common::assert_constraint_rejected(
        "below lower bound: gross=MIN_LOCK_AMOUNT-1 (21,083) -> net=20,999 < FLOOR rejects",
        check_at_height(&c, &mk_rel(MIN_LOCK_AMOUNT - 1, None, None), h_term, emission, |_| {}).0,
    );

    common::assert_proves(
        "upper bound: gross == MAX_RELEASE_AMOUNT (1,000,000,000) passes",
        check_at_height(&c, &mk_rel(MAX_RELEASE_AMOUNT, None, None), h_term, emission, |_| {}).0,
    );
    common::assert_constraint_rejected(
        "above upper bound: gross == MAX_RELEASE_AMOUNT + 1 rejects",
        check_at_height(&c, &mk_rel(MAX_RELEASE_AMOUNT + 1, None, None), h_term, emission, |_| {}).0,
    );

    let cb_only = vec![Seg {
        op: Op::CoinbaseInsert,
        amount: emission,
        owner: cb_owner,
        salt: coinbase_salt_12(&c, h_term, 0),
    }];
    common::assert_proves(
        "release-free control passes",
        check_at_height(&c, &cb_only, h_term, emission, |_| {}).0,
    );
    let mid_row = 3usize;
    for (label, col) in [
        ("RELG_LO", RELG_LO_COL),
        ("RELF_LO", RELF_LO_COL),
        ("AREL", AREL_COL),
        ("RELG_BITS[0]", REL_WIT_LO),
        ("RELMAX_DLO[0]", REL_WIT_LO + 32),
        ("RELMAX_B1", REL_WIT_LO + 64),
        ("RELFB[0]", REL_WIT_LO + 65),
        ("RELR[0]", REL_WIT_LO + 97),
        ("RELC[0]", REL_WIT_LO + 125),
        ("RELNC", REL_WIT_LO + 140),
    ] {
        let (o, _) = check_at_height(&c, &cb_only, h_term, emission, |v| {
            v[mid_row * WIDTH + col] = F::one();
        });
        common::assert_constraint_rejected(
            &format!("off-gate determinacy: nonzero {label} on release-free block must reject"),
            o,
        );
    }
}

#[test]
fn issue2_coinbase_amax_plus_one_split_across_two_outputs() {
    let c = Consts24::frozen();
    let h = 11 * HALVING_INTERVAL;
    let emission = emission(h);
    let rfee_v1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let _ = (emission, rfee_v1);
    let rel_gross = MAX_RELEASE_AMOUNT;
    let rel_f = release_fee(h, rel_gross);
    assert_eq!(rel_f, 4_000_000);
    let em_for_amax_plus_1: u64 = (A_MAX + 1) - rel_f;
    assert!(em_for_amax_plus_1 <= A_MAX, "emission fits in 2×16-bit PI limbs");

    let build = |cb0: u64, cb1: u64| -> Vec<Seg> {
        let mut r = SmallRng::seed_from_u64(0xA4A8_0001);
        let nf = nd12(&mut r);
        vec![
            Seg { op: Op::CoinbaseInsert, amount: cb0, owner: nd12(&mut r), salt: coinbase_salt_12(&c, h, 0) },
            Seg { op: Op::CoinbaseInsert, amount: cb1, owner: nd12(&mut r), salt: coinbase_salt_12(&c, h, 1) },
            Seg::bridge_release(&c, nf, rel_gross, h, nd12(&mut r)),
        ]
    };

    {
        use block::compact::{pack_trace, CompactBlockAir};
        let segs = build(A_MAX, 1);
        let (air, wide, pis) = trace_at_height(&c, &segs, h, em_for_amax_plus_1, 30);
        let compact = pack_trace(&air, wide.clone());
        assert_eq!(check_shared_rows(&c, &segs, &wide, &compact, air.depth),
            ([true, true, true, false, false, false, false], [true, false, false, true], [true, false, true]));
        common::assert_proves("both compact coinbase salt sites",
            common::constraint_outcome(&CompactBlockAir(&air), &compact, &pis));
    }
    common::assert_proves(
        "coinbase total A_MAX + 1 split as (A_MAX, 1) passes",
        check_at_height(&c, &build(A_MAX, 1), h, em_for_amax_plus_1, |_| {}).0,
    );
    common::assert_proves(
        "coinbase total A_MAX + 1 split evenly passes",
        check_at_height(&c, &build(1u64 << 31, 1u64 << 31), h, em_for_amax_plus_1, |_| {}).0,
    );
    common::assert_constraint_rejected(
        "coinbase over-claim A_MAX + 2 rejects",
        check_at_height(&c, &build(A_MAX, 2), h, em_for_amax_plus_1, |_| {}).0,
    );
    common::assert_constraint_rejected(
        "coinbase under-claim A_MAX rejects",
        check_at_height(&c, &build(A_MAX - 1, 1), h, em_for_amax_plus_1, |_| {}).0,
    );
}

#[test]
fn contiguous_bridge_tx_suffix_and_multi_ops() {
    let c = Consts24::frozen();
    let h = AGG_LAG + 1;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0x96_0032);

    let mk_v1 = |r: &mut SmallRng| -> Vec<Seg> {
        let a_in = 200_000u64;
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
        vec![
            Seg { op: Op::InputDelete, amount: a_in, owner: nd12(r), salt: nd12(r) },
            Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(r), salt: nd12(r) },
        ]
    };
    let mk_v2 = |r: &mut SmallRng, a_lock: u64| -> Vec<Seg> {
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
        let change = 100_000u64;
        let a_in = a_lock + rfee + change;
        vec![
            Seg { op: Op::InputDeleteLock, amount: a_in, owner: nd12(r), salt: nd12(r) },
            Seg { op: Op::OutputInsert, amount: change, owner: nd12(r), salt: nd12(r) },
            Seg { op: Op::BridgeLock, amount: a_lock, owner: nd12(r), salt: nd12(r) },
        ]
    };
    let mk_v3 = |r: &mut SmallRng| -> Vec<Seg> {
        let rfee = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
        let change = 100_000u64;
        let a_in = REGISTRATION_FEE + rfee + change;
        let chain = nd12(r);
        vec![
            Seg { op: Op::InputDelete, amount: a_in, owner: nd12(r), salt: nd12(r) },
            Seg { op: Op::OutputInsert, amount: change, owner: nd12(r), salt: nd12(r) },
            Seg { op: Op::BridgeRegister, amount: 0, owner: chain, salt: chain },
        ]
    };
    let mk_cb = |r: &mut SmallRng| -> Seg {
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(r), salt: coinbase_salt_12(&c, h, 0) }
    };

    let mut good = vec![mk_cb(&mut r)];
    good.extend(mk_v1(&mut r));
    good.extend(mk_v2(&mut r, MIN_LOCK_AMOUNT));
    good.extend(mk_v3(&mut r));
    good.extend(mk_v2(&mut r, 50_000));
    use specie_prover::tx_wire::{deserialize_releases_gross, serialize_releases_gross, WireReleaseGross};
    let records: Vec<_> = [25_000, 100_000, 1_000_000].into_iter().enumerate()
        .map(|(i, gross)| WireReleaseGross {
            chain_id: ZERO12, gross, dest: nd12(&mut r), nf: nd12(&mut r), idx: i as u32,
        })
        .collect();
    let decoded = deserialize_releases_gross(&serialize_releases_gross(&records)).unwrap();
    assert_eq!(decoded, records);
    for record in decoded {
        good.push(Seg::bridge_release(&c, record.nf, record.gross, h, record.dest));
    }
    block::balance_sec_fees_for_test(&mut good, h);
    let (o_good, _) = check_at_height(&c, &good, h, emission, |_| {});
    common::assert_proves("[v1, v2, v3, v2] + 3 releases (K=6) must pass", o_good);

    check_compact_bridge_schedule(&c, &good, h, emission);

    let mut bad_v2_v1 = vec![mk_cb(&mut r)];
    bad_v2_v1.extend(mk_v2(&mut r, 30_000));
    bad_v2_v1.extend(mk_v1(&mut r));
    block::balance_sec_fees_for_test(&mut bad_v2_v1, h);
    common::assert_constraint_rejected(
        "[v2, v1] violates contiguous bridge-tx suffix",
        check_at_height(&c, &bad_v2_v1, h, emission, |_| {}).0,
    );

    let mut bad_v3_v1 = vec![mk_cb(&mut r)];
    bad_v3_v1.extend(mk_v3(&mut r));
    bad_v3_v1.extend(mk_v1(&mut r));
    block::balance_sec_fees_for_test(&mut bad_v3_v1, h);
    common::assert_constraint_rejected(
        "[v3, v1] violates contiguous bridge-tx suffix",
        check_at_height(&c, &bad_v3_v1, h, emission, |_| {}).0,
    );

    let mut bad_interleaved = vec![mk_cb(&mut r)];
    bad_interleaved.extend(mk_v1(&mut r));
    bad_interleaved.extend(mk_v2(&mut r, 30_000));
    bad_interleaved.extend(mk_v1(&mut r));
    bad_interleaved.extend(mk_v3(&mut r));
    block::balance_sec_fees_for_test(&mut bad_interleaved, h);
    common::assert_constraint_rejected(
        "[v1, v2, v1, v3] violates contiguous bridge-tx suffix",
        check_at_height(&c, &bad_interleaved, h, emission, |_| {}).0,
    );

    let mut bad_rel_first = vec![mk_cb(&mut r)];
    let nf = nd12(&mut r);
    bad_rel_first.push(Seg::bridge_release(&c, nf, 25_000, h, nd12(&mut r)));
    bad_rel_first.extend(mk_v1(&mut r));
    block::balance_sec_fees_for_test(&mut bad_rel_first, h);
    common::assert_constraint_rejected(
        "[BridgeRelease, v1] must reject: no transaction may start after a release",
        check_at_height(&c, &bad_rel_first, h, emission, |_| {}).0,
    );

    let mut bad_rel_mid = vec![mk_cb(&mut r)];
    bad_rel_mid.extend(mk_v1(&mut r));
    let nf2 = nd12(&mut r);
    bad_rel_mid.push(Seg::bridge_release(&c, nf2, 25_000, h, nd12(&mut r)));
    bad_rel_mid.extend(mk_v2(&mut r, 30_000));
    block::balance_sec_fees_for_test(&mut bad_rel_mid, h);
    common::assert_constraint_rejected(
        "[v1, BridgeRelease, v2] must reject: no transaction may start after a release",
        check_at_height(&c, &bad_rel_mid, h, emission, |_| {}).0,
    );
}
