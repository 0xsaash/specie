//! Lightweight witness-uniqueness fuzzer: automated single-cell under-constraint detection.
//! For each AIR, one witness cell of an honest trace is perturbed and every constraint re-evaluated on
//! every row against the same public inputs (the native check a proof attests). A cell that still verifies is a free degree of freedom (an under-constraint).
//! Padding and unused cells may be free; the tests assert the load-bearing region is fully pinned.
//! Limit: only the single-cell class is found; multi-cell or semantic gaps need the symbolic and
//! Lean-proof tiers. Run with `--release`.

use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_uni_stark::{check_constraints, DebugConstraintBuilder};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};

/// Counts sampled cells that stay valid after a +1 perturbation, plus offending columns.
fn fuzz<A>(air: &A, trace: &p3_matrix::dense::RowMajorMatrix<F>, pis: &[F], width: usize, n_sample: usize) -> (usize, Vec<usize>)
where
    A: for<'a> Air<DebugConstraintBuilder<'a, F>> + BaseAir<F>,
{
    let pv = pis.to_vec();
    let holds = |t: &p3_matrix::dense::RowMajorMatrix<F>| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check_constraints(air, t, &pv))).is_ok()
    };
    assert!(holds(trace), "the honest trace must satisfy every constraint");
    let total = trace.values.len();
    let step = (total / n_sample).max(1);
    let mut free = 0usize;
    let mut offenders = Vec::new();
    let mut j = 0usize;
    while j < total {
        let mut t = trace.clone();
        t.values[j] += F::one();
        if holds(&t) {
            free += 1;
            if offenders.len() < 8 {
                offenders.push(j % width);
            }
        }
        j += step;
    }
    let _ = width;
    (free, offenders)
}

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

#[test]
fn witness_fuzz_fix_airs_are_fully_pinned() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xF0_2F);
    let n = 120;

    {
        use specie_prover::air::mono_advance24 as ma;
        let air = ma::MonoAdvance24Air;
        let pis = ma::public_inputs(41, 100);
        let trace = ma::build_trace(41, 100, 2);
        let (free, off) = fuzz(&air, &trace, &pis, ma::WIDTH, n);
        assert_eq!(free, 0, "mono_advance24 has {free} under-constrained sampled cells (cols {off:?})");
    }
    {
        use specie_prover::air::balance_weld24 as bw;
        let air = bw::BalanceWeld24Air;
        let pis = bw::public_inputs(100_000, 150_000, 50_000, false);
        let trace = bw::build_trace(100_000, 150_000, 50_000, false, 2);
        let (free, off) = fuzz(&air, &trace, &pis, bw::WIDTH, n);
        assert_eq!(free, 0, "balance_weld24 has {free} under-constrained sampled cells (cols {off:?})");
    }
    {
        use specie_prover::air::word_cmp24 as wc;
        let air = wc::WordCmp24Air;
        let a: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let b: Word12 = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let lt = {
            use p3_field::PrimeField32;
            let mut res = false;
            for i in (0..N2).rev() {
                let (x, y) = (a[i].as_canonical_u32(), b[i].as_canonical_u32());
                if x != y { res = x < y; break; }
            }
            res
        };
        let pis = wc::public_inputs(&a, &b, lt);
        let trace = wc::build_trace(&a, &b, 2);
        let (free, off) = fuzz(&air, &trace, &pis, wc::WIDTH, n);
        assert_eq!(free, 0, "word_cmp24 has {free} under-constrained sampled cells (cols {off:?})");
    }
    {
        use specie_prover::air::nonmem_order24 as no;
        use specie_prover::nullifier_w24::leaf_hash_12;
        let low_v: Word12 = core::array::from_fn(|i| F::from_canonical_u32(1 + i as u32));
        let key: Word12 = core::array::from_fn(|i| F::from_canonical_u32(1000 + i as u32));
        let low_next: Word12 = core::array::from_fn(|i| F::from_canonical_u32(9_000_000 + i as u32));
        let idx = 3u32;
        let leaf = leaf_hash_12(&c, &low_v, &low_next, idx);
        let air = no::NonmemOrder24Air { c: c.clone() };
        let pis = no::public_inputs(&leaf, &low_v, &key, &low_next, idx);
        let trace = no::build_trace(&c, &low_v, &key, &low_next, idx, 2);
        let (free, off) = fuzz(&air, &trace, &pis, no::WIDTH, n);
        assert_eq!(free, 0, "nonmem_order24 has {free} under-constrained sampled cells (cols {off:?})");
    }
    let _ = nd12;
}

#[test]
fn witness_fuzz_core_airs_are_fully_pinned() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xC0_2E);
    let n = 60;

    {
        use specie_prover::air::nullifier_leaf24 as nl;
        let air = nl::NullifierLeaf24Air { c: c.clone() };
        let cid = nd12(&mut r);
        let nf = nd12(&mut r);
        let next_value = nd12(&mut r);
        let pis = nl::public_inputs(&c, &cid, &nf, &next_value, 7);
        let trace = nl::build_trace(&c, &cid, &nf, &next_value, 7, 2);
        let (free, off) = fuzz(&air, &trace, &pis, nl::WIDTH, n);
        assert_eq!(free, 0, "nullifier_leaf24 under-constrained: {free} (cols {off:?})");
    }
    {
        use specie_prover::air::mint_commitment24 as mc;
        let air = mc::MintCommitment24Air { c: c.clone() };
        let cid = nd12(&mut r);
        let dest = nd12(&mut r);
        let nonce = nd12(&mut r);
        let pis = mc::public_inputs(&c, &cid, 42, &dest, &nonce);
        let trace = mc::build_trace(&c, &cid, 42, &dest, &nonce, 2);
        let (free, off) = fuzz(&air, &trace, &pis, mc::WIDTH, n);
        assert_eq!(free, 0, "mint_commitment24 under-constrained: {free} (cols {off:?})");
    }
    {
        use specie_prover::air::bridge_release_coin24 as bc;
        let air = bc::BridgeReleaseCoin24Air { c: c.clone() };
        let dest = nd12(&mut r);
        let nf = nd12(&mut r);
        let (trace, coin) = bc::build_trace(&c, 900, &dest, &nf, 2);
        let pis = bc::public_inputs(900, &dest, &nf, &coin);
        let (free, off) = fuzz(&air, &trace, &pis, bc::WIDTH, n);
        assert_eq!(free, 0, "bridge_release_coin24 under-constrained: {free} (cols {off:?})");
    }
    {
        use specie_prover::air::registry_transition24 as rt;
        use specie_prover::registry_w24::DEPTH;
        let air = rt::RegistryTransition24Air { c: c.clone() };
        let leaf_old = nd12(&mut r);
        let leaf_new = nd12(&mut r);
        let path: Vec<Word12> = (0..DEPTH).map(|_| nd12(&mut r)).collect();
        let bits: Vec<bool> = (0..DEPTH).map(|_| r.random::<bool>()).collect();
        let (o, nn) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
        let pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &nn, &bits);
        let trace = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
        let (free, off) = fuzz(&air, &trace, &pis, rt::WIDTH, n);
        assert_eq!(free, 0, "registry_transition24 under-constrained: {free} (cols {off:?})");
    }
    let _ = N2;
}
