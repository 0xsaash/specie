//! Exhaustive single-cell under-constraint fuzz using `check_constraints`, which evaluates all
//! constraints on a perturbed trace without FRI, so every cell is affordable to test.
//! Each cell of an honest trace is perturbed in turn and re-checked against the same public inputs;
//! a cell whose perturbation still satisfies every constraint is a free degree of freedom.
//! Limit: only the single-cell class; multi-cell or semantic gaps are covered by other tiers.
//! Run with `--release`. Caught constraint-violation panics print to stderr by design.

use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::{check_constraints, DebugConstraintBuilder};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

/// Result of perturbing every cell: baseline pass, free active cells, free pad cells.
struct FuzzRes { base: bool, free_active: usize, free_pad: usize }

fn fuzz_all<A>(air: &A, trace: &RowMajorMatrix<F>, pis: &[F], width: usize) -> FuzzRes
where
    A: for<'a> Air<DebugConstraintBuilder<'a, F>> + BaseAir<F>,
{
    let pv = pis.to_vec();
    let base = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check_constraints(air, trace, &pv))).is_ok();
    let h = trace.values.len() / width;
    let (mut free_active, mut free_pad) = (0usize, 0usize);
    if base {
        for j in 0..trace.values.len() {
            let mut t = trace.clone();
            t.values[j] += F::one();
            if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check_constraints(air, &t, &pv))).is_ok() {
                if j / width == h - 1 { free_pad += 1; } else { free_active += 1; }
            }
        }
    }
    FuzzRes { base, free_active, free_pad }
}

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

#[test]
fn witness_fuzz_exhaustive_all_cells() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xE0_F2);
    let mut results: Vec<(&str, FuzzRes)> = Vec::new();

    {
        use specie_prover::air::registry_transition24 as rt;
        use specie_prover::registry_w24::DEPTH;
        let air = rt::RegistryTransition24Air { c: c.clone() };
        let (lo, ln) = (nd12(&mut r), nd12(&mut r));
        let path: Vec<Word12> = (0..DEPTH).map(|_| nd12(&mut r)).collect();
        let bits: Vec<bool> = (0..DEPTH).map(|_| r.random::<bool>()).collect();
        let (o, n) = rt::roots(&c, &lo, &ln, &path, &bits);
        let trace = rt::build_trace(&c, &lo, &ln, &path, &bits);
        let res = fuzz_all(&air, &trace, &rt::public_inputs(&lo, &ln, &o, &n, &bits), rt::WIDTH);
        results.push(("registry_transition24", res));
    }
    {
        use specie_prover::air::membership24 as mem;
        let air = mem::Membership24Air { c: c.clone() };
        let leaf = nd12(&mut r);
        let sibs: Vec<Word12> = (0..16).map(|_| nd12(&mut r)).collect();
        let bits: Vec<bool> = (0..16).map(|_| r.random::<bool>()).collect();
        let root = mem::compute_root(&c, &leaf, &sibs, &bits);
        let mut pis = leaf.to_vec(); pis.extend_from_slice(&root);
        let trace = mem::build_trace(&c, &leaf, &sibs, &bits);
        let res = fuzz_all(&air, &trace, &pis, mem::WIDTH);
        results.push(("membership24", res));
    }
    {
        use specie_prover::air::ring24 as ring;
        use specie_prover::ring_w24::RING_DEPTH;
        let air = ring::Ring24Air::new(c.clone());
        let (lo, ln) = (nd12(&mut r), nd12(&mut r));
        let sibs: Vec<Word12> = (0..RING_DEPTH).map(|_| nd12(&mut r)).collect();
        let bits: Vec<bool> = (0..RING_DEPTH).map(|_| r.random::<bool>()).collect();
        let (q, qn) = ring::roots(&c, &lo, &ln, &sibs, &bits);
        let slot: u64 = bits.iter().enumerate().map(|(i, &b)| (b as u64) << i).sum();
        let trace = ring::build_trace(&c, &lo, &ln, &sibs, &bits);
        let res = fuzz_all(&air, &trace, &ring::public_inputs(&lo, &ln, &q, &qn, slot), ring::WIDTH);
        results.push(("ring24", res));
    }
    {
        use specie_prover::air::nullifier_leaf24 as nl;
        let air = nl::NullifierLeaf24Air { c: c.clone() };
        let (cid, nf, nv) = (nd12(&mut r), nd12(&mut r), nd12(&mut r));
        let res = fuzz_all(&air, &nl::build_trace(&c, &cid, &nf, &nv, 7, 2), &nl::public_inputs(&c, &cid, &nf, &nv, 7), nl::WIDTH);
        results.push(("nullifier_leaf24", res));
    }
    {
        use specie_prover::air::mint_commitment24 as mc;
        let air = mc::MintCommitment24Air { c: c.clone() };
        let (cid, dest, nonce) = (nd12(&mut r), nd12(&mut r), nd12(&mut r));
        let res = fuzz_all(&air, &mc::build_trace(&c, &cid, 42, &dest, &nonce, 2), &mc::public_inputs(&c, &cid, 42, &dest, &nonce), mc::WIDTH);
        results.push(("mint_commitment24", res));
    }
    {
        use specie_prover::air::bridge_release_coin24 as bc;
        let air = bc::BridgeReleaseCoin24Air { c: c.clone() };
        let (dest, nf) = (nd12(&mut r), nd12(&mut r));
        let (trace, coin) = bc::build_trace(&c, 900, &dest, &nf, 2);
        let res = fuzz_all(&air, &trace, &bc::public_inputs(900, &dest, &nf, &coin), bc::WIDTH);
        results.push(("bridge_release_coin24", res));
    }

    let mut out = String::new();
    for (name, r) in &results {
        out.push_str(&format!(
            "{name} baseline_ok={} free_active={} free_pad={}\n",
            r.base, r.free_active, r.free_pad
        ));
    }
    std::fs::write("/tmp/fuzz_result.txt", &out).ok();
    for (name, r) in &results {
        assert!(r.base, "{name}: honest trace failed check_constraints baseline");
        assert_eq!(r.free_active, 0, "{name}: {} under-constrained LOAD-BEARING cells", r.free_active);
    }
}
