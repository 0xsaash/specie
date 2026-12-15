//! Under-constraint fuzz for the tx-expiry in-circuit gadgets (digest24, cmp_ge24, digest_var24).
//! Each first-row cell of an honest trace is perturbed by +1 and every constraint is re-evaluated on
//! every row against the same public inputs. A cell whose perturbation still satisfies all constraints
//! is a free degree of freedom, i.e. a single-cell under-constraint. A fully pinned AIR has none in its
//! load-bearing region, which a new consensus AIR must show before it is trusted. The check is the
//! native constraint evaluation a proof would attest, so no proof is built per cell.

use p3_air::{Air, BaseAir};
use p3_field::AbstractField;
use p3_uni_stark::{check_constraints, DebugConstraintBuilder};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};

fn holds<A>(air: &A, trace: &p3_matrix::dense::RowMajorMatrix<F>, pis: &Vec<F>) -> bool
where
    A: for<'a> Air<DebugConstraintBuilder<'a, F>> + BaseAir<F>,
{
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check_constraints(air, trace, pis))).is_ok()
}

fn fuzz<A>(air: &A, trace: &p3_matrix::dense::RowMajorMatrix<F>, pis: &[F], width: usize) -> (usize, Vec<usize>)
where
    A: for<'a> Air<DebugConstraintBuilder<'a, F>> + BaseAir<F>,
{
    let pis = pis.to_vec();
    assert!(holds(air, trace, &pis), "the honest trace must satisfy every constraint");
    let mut free = 0usize;
    let mut offenders = Vec::new();
    for j in 0..width {
        let mut t = trace.clone();
        t.values[j] += F::one();
        if holds(air, &t, &pis) {
            free += 1;
            if offenders.len() < 16 {
                offenders.push(j);
            }
        }
    }
    (free, offenders)
}

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_mul(2654435761).wrapping_add(i as u32) & 0x7FFF_FFFF | 1))
}

#[test]
fn cmp_ge24_fully_pinned() {
    use specie_prover::air::cmp_ge24::{build_trace, public_inputs, CmpGe24Air, WIDTH};
    let air = CmpGe24Air;
    let pis = public_inputs(0x2345, 0x0001, 0x9999, 0);
    let trace = build_trace(0x2345, 0x0001, 0x9999, 0, 2);
    let (free, off) = fuzz(&air, &trace, &pis, WIDTH);
    assert_eq!(free, 0, "cmp_ge24 under-constrained cells at columns {off:?}");
}

#[test]
fn digest24_fully_pinned() {
    use specie_prover::air::digest24::{build_trace, public_inputs, Digest24Air, WIDTH};
    let c = Consts24::frozen();
    let air = Digest24Air { c: c.clone() };
    let c_in = [w(3), w(5)];
    let c_out = [w(7), w(9)];
    let (fee, expiry) = (250_000u64, 987_654u64);
    let pis = public_inputs(&c, fee, expiry, &c_in, &c_out);
    let trace = build_trace(&c, fee, expiry, &c_in, &c_out, 2);
    let (free, off) = fuzz(&air, &trace, &pis, WIDTH);
    assert_eq!(free, 0, "digest24 under-constrained cells at columns {off:?}");
}

#[test]
fn digest_var24_fully_pinned() {
    use specie_prover::air::digest_var24::{build_trace, public_inputs, DigestVar24Air, M, MAX_IN, WIDTH};
    let c = Consts24::frozen();
    let air = DigestVar24Air { c: c.clone() };
    let (fee, expiry, ni, no) = (100u64, 1_000_000u64, 2, 3);
    let mut cc = [ZERO12; M];
    for k in 0..ni {
        cc[k] = w(100 + k as u32);
    }
    for k in 0..no {
        cc[MAX_IN + k] = w(200 + k as u32);
    }
    let pis = public_inputs(&c, fee, expiry, ni, no, &cc);
    let trace = build_trace(&c, fee, expiry, ni, no, &cc, 2);
    let (free, off) = fuzz(&air, &trace, &pis, WIDTH);
    assert_eq!(free, 0, "digest_var24 under-constrained cells at columns {off:?}");
}

#[test]
fn expand_msg24_fully_pinned() {
    use specie_prover::air::expand_msg24::{build_trace, public_inputs, ExpandMsg24Air, WIDTH};
    let c = Consts24::frozen();
    let air = ExpandMsg24Air { c: c.clone() };
    let seed: Word12 = core::array::from_fn(|i| F::new((42u32).wrapping_mul(2654435761).wrapping_add(i as u32) & 0x7FFF_FFFF | 1));
    let pis = public_inputs(&c, &seed);
    let trace = build_trace(&c, &seed, 2);
    let (free, off) = fuzz(&air, &trace, &pis, WIDTH);
    assert_eq!(free, 0, "expand_msg24 under-constrained cells at columns {off:?}");
}
