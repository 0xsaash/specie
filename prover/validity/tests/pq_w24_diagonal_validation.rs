//! Checks the Poseidon2 security criteria of the width-24 internal layer for the matrix actually used.
//! The consensus internal layer is upstream Plonky3's KoalaBear-24 diffusion matrix, written in
//! canonical field arithmetic as M_I = rho*J + Diag(beta), out_i = rho*(sum_j x_j) + beta_i*x_i, with
//! rho = (2^32)^-1 mod p and beta = rho * [-2, 2^0, ..., 2^21, 2^23].
//!
//! rho appears because upstream stores the small diagonal in Montgomery form (R = 2^32). Scaling by a
//! nonzero constant keeps the matrix valid and is required for byte-identity with upstream.
//! Criteria: 0 provenance (rho, beta derived, not copied), 1 distinct nonzero entries, 2 invertible,
//! 3 non-derogatory (minimal polynomial of degree 24). A negative control proves the rank check bites.
//! Run: cargo test --release --test pq_w24_diagonal_validation -- --nocapture

use p3_field::{AbstractField, Field};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{internal_diag_u32, internal_linear_layer, INTERNAL_SUM_COEFF24, W2};

const P: u64 = 2_130_706_433;

fn inv_mod_p(a: u64) -> u64 {
    let mut result = 1u64;
    let mut base = a % P;
    let mut exp = P - 2;
    while exp > 0 {
        if exp & 1 == 1 {
            result = result * base % P;
        }
        base = base * base % P;
        exp >>= 1;
    }
    result
}

fn upstream_small_diag() -> [u64; W2] {
    let shifts: Vec<u32> = (0u32..=21).chain(std::iter::once(23)).collect();
    assert_eq!(shifts.len(), W2 - 1, "upstream shift table must have 23 entries");
    core::array::from_fn(|i| if i == 0 { P - 2 } else { 1u64 << shifts[i - 1] })
}

fn derived_rho() -> u64 {
    inv_mod_p((1u64 << 32) % P)
}

fn derived_beta() -> [u64; W2] {
    let rho = derived_rho();
    let v = upstream_small_diag();
    core::array::from_fn(|i| rho * v[i] % P)
}

fn beta_f() -> [F; W2] {
    let beta = derived_beta();
    core::array::from_fn(|i| F::from_canonical_u32(beta[i] as u32))
}

#[test]
fn w24_matrix_coefficients_are_derived_from_upstream() {
    let rho = derived_rho();
    assert_eq!(rho * ((1u64 << 32) % P) % P, 1, "rho must invert 2^32 mod p");
    assert_eq!(
        rho as u32, INTERNAL_SUM_COEFF24,
        "live INTERNAL_SUM_COEFF24 must be the derived (2^32)^-1 mod p"
    );
    assert_ne!(rho, 1, "rho = 1 would be the retired custom profile, not upstream's matrix");

    let beta = derived_beta();
    let live = internal_diag_u32();
    for i in 0..W2 {
        assert_eq!(beta[i] as u32, live[i], "live diagonal entry {i} must be rho*V_{i}");
    }

    let rho_inv = inv_mod_p(rho);
    let v = upstream_small_diag();
    for i in 0..W2 {
        assert_eq!(beta[i] * rho_inv % P, v[i], "beta_{i}/rho must be the published entry");
    }
    assert_eq!(v[0], P - 2, "upstream entry 0 must be p-2");
}

#[test]
fn w24_live_internal_layer_is_the_validated_matrix() {
    let beta = beta_f();
    let rho = F::from_canonical_u32(INTERNAL_SUM_COEFF24);
    for seed in 0..6u32 {
        let x: [F; W2] =
            core::array::from_fn(|i| F::new(seed.wrapping_mul(2_654_435_761).wrapping_add(i as u32 * 31 + 1)));
        let total: F = x.iter().copied().sum();
        let expected: [F; W2] = core::array::from_fn(|i| rho * total + beta[i] * x[i]);
        let mut live = x;
        internal_linear_layer(&mut live);
        assert_eq!(live, expected, "live internal layer must be rho*Σx + beta_i*x_i (seed {seed})");
    }
}

#[test]
fn w24_diag_entries_distinct_and_nonzero() {
    let beta = derived_beta();
    for (i, b) in beta.iter().enumerate() {
        assert_ne!(*b, 0, "diagonal entry {i} must be nonzero");
    }
    let mut s = beta;
    s.sort_unstable();
    for w in s.windows(2) {
        assert_ne!(w[0], w[1], "diagonal entries must be distinct");
    }
}

#[test]
fn w24_internal_matrix_invertible() {
    let beta = beta_f();
    let rho = F::from_canonical_u32(INTERNAL_SUM_COEFF24);
    let mut prod = F::one();
    let mut sum_inv = F::zero();
    for x in beta.iter() {
        assert_ne!(*x, F::zero(), "no diagonal entry may be zero");
        prod *= *x;
        sum_inv += x.inverse();
    }
    let det = prod * (F::one() + rho * sum_inv);
    assert_ne!(det, F::zero(), "M_I = rho*J + Diag(beta) must be invertible (det ≠ 0)");
}

fn apply(rho: F, beta: &[F; W2], x: &[F; W2]) -> [F; W2] {
    let s: F = x.iter().copied().sum();
    core::array::from_fn(|i| rho * s + beta[i] * x[i])
}

fn rank_24(mut rows: Vec<[F; W2]>) -> usize {
    let mut rank = 0usize;
    for col in 0..W2 {
        let mut piv = None;
        for r in rank..W2 {
            if rows[r][col] != F::zero() {
                piv = Some(r);
                break;
            }
        }
        let Some(p) = piv else { continue };
        rows.swap(rank, p);
        let inv = rows[rank][col].inverse();
        for c in 0..W2 {
            rows[rank][c] *= inv;
        }
        for r in 0..W2 {
            if r != rank && rows[r][col] != F::zero() {
                let f = rows[r][col];
                for c in 0..W2 {
                    rows[r][c] = rows[r][c] - f * rows[rank][c];
                }
            }
        }
        rank += 1;
    }
    rank
}

#[test]
fn w24_internal_matrix_non_derogatory() {
    let beta = beta_f();
    let rho = F::from_canonical_u32(INTERNAL_SUM_COEFF24);
    let mut e = [F::zero(); W2];
    e[0] = F::one();
    let mut rows: Vec<[F; W2]> = Vec::with_capacity(W2);
    let mut cur = e;
    for _ in 0..W2 {
        rows.push(cur);
        cur = apply(rho, &beta, &cur);
    }
    assert_eq!(
        rank_24(rows),
        W2,
        "M_I must be non-derogatory (Krylov rank = 24 ⇒ min-poly degree 24)"
    );
}

#[test]
fn w24_rank_check_detects_a_derogatory_matrix() {
    let mut beta = beta_f();
    beta[23] = beta[22];
    let rho = F::from_canonical_u32(INTERNAL_SUM_COEFF24);
    let mut e = [F::zero(); W2];
    e[0] = F::one();
    let mut rows: Vec<[F; W2]> = Vec::with_capacity(W2);
    let mut cur = e;
    for _ in 0..W2 {
        rows.push(cur);
        cur = apply(rho, &beta, &cur);
    }
    assert!(rank_24(rows) < W2, "the rank check must detect a derogatory matrix");
}
