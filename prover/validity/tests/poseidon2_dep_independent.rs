//! Checks that a self-contained Poseidon2 implementation reproduces the consensus permutation.
//! The linear layers `ext_ll` and `int_ll` below use only field arithmetic and import nothing from
//! `p3_koala_bear`. Run with the same frozen round constants, they must match `perm_block`
//! byte for byte on 2000 pseudo-random inputs, so the consensus permutation stays identical
//! to the ported math.

use p3_field::AbstractField;

#[inline]
fn xorshift(s: &mut u64) -> u32 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    (*s % 0x7F00_0001) as u32
}
use specie_prover::poseidon2::{perm_block, Consts, F};

const W: usize = 16;
const HF: usize = 4;
const PR: usize = 20;

const INTERNAL_DIAG: [u32; 16] = [
    0x7EFFFFFF, 0x00000001, 0x00000002, 0x3F800001, 0x00000003, 0x00000004, 0x3F800000, 0x7EFFFFFE,
    0x7EFFFFFD, 0x7E810001, 0x6F200001, 0x7EFFFF82, 0x007F0000, 0x0FE00000, 0x07F00000, 0x0000007F,
];

#[inline]
fn fu32(x: u32) -> F {
    F::from_canonical_u32(x)
}

fn ext_ll(state: &mut [F; W]) {
    for c in 0..4 {
        let b = c * 4;
        let (x0, x1, x2, x3) = (state[b], state[b + 1], state[b + 2], state[b + 3]);
        let t01 = x0 + x1;
        let t23 = x2 + x3;
        let t0123 = t01 + t23;
        let t01123 = t0123 + x1;
        let t01233 = t0123 + x3;
        state[b + 3] = t01233 + x0.double();
        state[b + 1] = t01123 + x2.double();
        state[b] = t01123 + t01;
        state[b + 2] = t01233 + t23;
    }
    let sums: [F; 4] = core::array::from_fn(|k| (0..W).step_by(4).map(|j| state[j + k]).sum());
    for i in 0..W {
        state[i] += sums[i % 4];
    }
}

fn int_ll(state: &mut [F; W]) {
    let full_sum: F = state.iter().copied().sum();
    for i in 0..W {
        state[i] = full_sum + state[i] * fu32(INTERNAL_DIAG[i]);
    }
}

fn specie_perm(c: &Consts, input: &[F; W]) -> [F; 8] {
    let mut state = *input;
    ext_ll(&mut state);
    for k in 0..HF {
        for i in 0..W {
            state[i] = (state[i] + c.beg[k][i]).cube();
        }
        ext_ll(&mut state);
    }
    for k in 0..PR {
        state[0] = (state[0] + c.part[k]).cube();
        int_ll(&mut state);
    }
    for k in 0..HF {
        for i in 0..W {
            state[i] = (state[i] + c.end[k][i]).cube();
        }
        ext_ll(&mut state);
    }
    core::array::from_fn(|i| state[i])
}

#[test]
fn specie_dep_independent_perm_matches_consensus_perm() {
    let c = Consts::frozen();
    let mut s: u64 = 0x9E37_79B9_7F4A_7C15;
    for _ in 0..2000 {
        let input: [F; W] = core::array::from_fn(|_| fu32(xorshift(&mut s)));
        let (_, want) = perm_block(&c, &input);
        let got = specie_perm(&c, &input);
        assert_eq!(
            &got[..],
            &want[..],
            "Specie dep-independent linear layers must reproduce the consensus perm byte-for-byte"
        );
    }
    println!("specie_dep_independent_perm_matches_consensus_perm: 2000 random inputs byte-identical.");
}
