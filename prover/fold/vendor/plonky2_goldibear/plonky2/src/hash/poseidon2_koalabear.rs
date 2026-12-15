// SPECIE LOCAL MODIFICATION (PLONKY2-MODIFICATIONS.md #13). Native KoalaBear Poseidon2 hashing.
//! Native Poseidon2-over-KoalaBear hash for the GoldiBear recursion engine — Specie's FROZEN width-16
//! COMMITMENT permutation: the STARK/MMCS hash, NOT the consensus digest (that is width-24, 12 limbs /
//! 372-bit). Ported verbatim from the prover's committed, green `prover/src/poseidon2.rs`
//! (`permute16` + the dep-independent external/internal linear layers + the canonical-u32 round
//! constants + the optimized `INTERNAL_DIAG`). cf7bd91 ships no `Poseidon2KoalaBear` and its
//! `DiffusionMatrixKoalaBear` carries a different, powers-of-2 internal diagonal, so the permutation is
//! hand-implemented here to match the prover's width-16 `perm_block` byte-for-byte — the fold verifies
//! the block STARK's FRI in-circuit, so an MMCS-hash mismatch breaks verification.
//!
//! Part of the tracked `recursion-integration/goldibear-overlay` (bootstrap copies this in).

use core::fmt::Debug;

use p3_field::{AbstractField, PrimeField64, TwoAdicField};
use p3_koala_bear::KoalaBear;
use plonky2_field::types::HasExtension;

use super::hash_types::{HashOut, RichField};
use super::hashing::{compress, hash_n_to_hash_no_pad, PlonkyPermutation};
use crate::gates::poseidon2_koalabear::Poseidon2KoalaBearGate;
use crate::iop::target::{BoolTarget, Target};
use crate::plonk::circuit_builder::CircuitBuilder;
use crate::plonk::config::{AlgebraicHasher, Hasher};

pub const SPONGE_WIDTH: usize = 16;
pub(crate) const SPONGE_RATE: usize = 8;
pub(crate) const SPONGE_CAPACITY: usize = 8;
pub(crate) const HALF_N_FULL_ROUNDS: usize = 4;
pub(crate) const N_FULL_ROUNDS_TOTAL: usize = 2 * HALF_N_FULL_ROUNDS;
pub(crate) const N_PARTIAL_ROUNDS: usize = 20;

/// Specie's frozen optimized KoalaBear-16 internal diagonal as canonical u32
/// `[-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/2^8, 1/8, 1/2^24, -1/2^8, -1/8, -1/16, -1/2^24]`.
#[rustfmt::skip]
pub(crate) const INTERNAL_DIAG: [u32; SPONGE_WIDTH] = [
    0x7EFFFFFF, 0x00000001, 0x00000002, 0x3F800001, 0x00000003, 0x00000004, 0x3F800000, 0x7EFFFFFE,
    0x7EFFFFFD, 0x7E810001, 0x6F200001, 0x7EFFFF82, 0x007F0000, 0x0FE00000, 0x07F00000, 0x0000007F,
];

/// Frozen canonical (NUMS) round constants, AIR layout: rows 0..4 beginning full, 4..8 ending full.
#[rustfmt::skip]
pub(crate) const EXTERNAL_CONSTANTS: [[u32; SPONGE_WIDTH]; 8] = [
    [0x7EE56A48,0x11367045,0x12E41941,0x7EBBC12B,0x1970B7D5,0x662B60E8,0x3E4990C6,0x679F91F5,0x350813BB,0x00874AD4,0x28A0081A,0x18FA5872,0x5F25B071,0x5E5D5998,0x5E6FD3E7,0x5B2E2660],
    [0x6F1837BF,0x3FE6182B,0x1EDD7AC5,0x57470D00,0x43D486D5,0x1982C70F,0x0EA53AF9,0x61D6165B,0x51639C00,0x2DEC352C,0x2950E531,0x2D2CB947,0x08256CEF,0x1A0109F6,0x1F51FAF3,0x5CEF1C62],
    [0x3D65E50E,0x33D91626,0x133D5A1E,0x0FF49B0D,0x38900CD1,0x2C22CC3F,0x28852BB2,0x06C65A02,0x7B2CF7BC,0x68016E1A,0x15E16BC0,0x5248149A,0x6DD212A0,0x18D6830A,0x5001BE82,0x64DAC34E],
    [0x5902B287,0x426583A0,0x0C921632,0x3FE028A5,0x245F8E49,0x43BB297E,0x7873DBD9,0x3CC987DF,0x286BB4CE,0x640A8DCD,0x512A8E36,0x03A4CF55,0x481837A2,0x03D6DA84,0x73726AC7,0x760E7FDF],
    [0x43E7DC24,0x259A5D61,0x27E85A3B,0x1B9133FA,0x343E5628,0x485CD4C2,0x16E269F5,0x165B60C6,0x25F683D9,0x124F81F9,0x174331F9,0x77344DC5,0x5A821DBA,0x5FC4177F,0x54153BF5,0x5E3F1194],
    [0x3BDBF191,0x088C84A3,0x68256C9B,0x3C90BBC6,0x6846166A,0x03F4238D,0x463335FB,0x5E3D3551,0x6E59AE6F,0x32D06CC0,0x596293F3,0x6C87EDB2,0x08FC60B5,0x34BCCA80,0x24F007F3,0x62731C6F],
    [0x1E1DB6C6,0x0CA409BB,0x585C1E78,0x56E94EDC,0x16D22734,0x18E11467,0x7B2C3730,0x770075E4,0x35D1B18C,0x22BE3DB5,0x4FB1FBB7,0x477CB3ED,0x7D5311C6,0x5B62AE7D,0x559C5FA8,0x77F15048],
    [0x3211570B,0x490FEF6A,0x77EC311F,0x2247171B,0x4E0AC711,0x2EDF69C9,0x3B5A8850,0x65809421,0x5619B4AA,0x362019A7,0x6BF9D4ED,0x5B413DFF,0x617E181E,0x5E7AB57B,0x33AD7833,0x3466C7CA],
];
#[rustfmt::skip]
pub(crate) const INTERNAL_CONSTANTS: [u32; N_PARTIAL_ROUNDS] = [
    0x54DFEB5D,0x7D40AFD6,0x722CB316,0x106A4573,0x45A7CCDB,0x44061375,0x154077A5,0x45744FAA,
    0x4EB5E5EE,0x3794E83F,0x47C7093C,0x5694903C,0x69CB6299,0x373DF84C,0x46A0DF58,0x46B8758A,
    0x3241EBCB,0x0B09D233,0x1AF42357,0x1E66CEC2,
];

/// Specie-OWN external linear layer = `mds_light_permutation` (4×4-block MDS + outer circulant).
pub fn external_linear_layer<A: AbstractField>(state: &mut [A; SPONGE_WIDTH]) {
    for c in 0..4 {
        let b = c * 4;
        let (x0, x1, x2, x3) =
            (state[b].clone(), state[b + 1].clone(), state[b + 2].clone(), state[b + 3].clone());
        let t01 = x0.clone() + x1.clone();
        let t23 = x2.clone() + x3.clone();
        let t0123 = t01.clone() + t23.clone();
        let t01123 = t0123.clone() + x1;
        let t01233 = t0123 + x3;
        state[b + 3] = t01233.clone() + x0.double();
        state[b + 1] = t01123.clone() + x2.double();
        state[b] = t01123 + t01;
        state[b + 2] = t01233 + t23;
    }
    let sums: [A; 4] = core::array::from_fn(|k| {
        (0..SPONGE_WIDTH).step_by(4).map(|j| state[j + k].clone()).fold(A::zero(), |a, x| a + x)
    });
    for i in 0..SPONGE_WIDTH {
        state[i] = state[i].clone() + sums[i % 4].clone();
    }
}

/// Specie-OWN internal linear layer = M_internal = J + Diag(V), optimized diagonal.
pub fn internal_linear_layer<A: AbstractField>(state: &mut [A; SPONGE_WIDTH]) {
    let full_sum: A = state.iter().cloned().fold(A::zero(), |a, x| a + x);
    for i in 0..SPONGE_WIDTH {
        state[i] = full_sum.clone() + state[i].clone() * A::from_canonical_u32(INTERNAL_DIAG[i]);
    }
}

/// Full width-16 Poseidon2 permutation over KoalaBear, in place — Specie's frozen COMMITMENT perm
/// (the STARK/MMCS hash; the consensus digest is width-24)
/// (byte-identical to `prover::poseidon2::permute16` / `perm_block`).
pub fn permute16(state: &mut [KoalaBear; SPONGE_WIDTH]) {
    let beg: [[KoalaBear; SPONGE_WIDTH]; HALF_N_FULL_ROUNDS] =
        core::array::from_fn(|k| core::array::from_fn(|i| KoalaBear::from_canonical_u32(EXTERNAL_CONSTANTS[k][i])));
    let part: [KoalaBear; N_PARTIAL_ROUNDS] =
        core::array::from_fn(|k| KoalaBear::from_canonical_u32(INTERNAL_CONSTANTS[k]));
    let end: [[KoalaBear; SPONGE_WIDTH]; HALF_N_FULL_ROUNDS] =
        core::array::from_fn(|k| core::array::from_fn(|i| KoalaBear::from_canonical_u32(EXTERNAL_CONSTANTS[4 + k][i])));

    external_linear_layer(state);
    for k in 0..HALF_N_FULL_ROUNDS {
        for i in 0..SPONGE_WIDTH { state[i] = (state[i] + beg[k][i]).cube(); }
        external_linear_layer(state);
    }
    for k in 0..N_PARTIAL_ROUNDS {
        state[0] = (state[0] + part[k]).cube();
        internal_linear_layer(state);
    }
    for k in 0..HALF_N_FULL_ROUNDS {
        for i in 0..SPONGE_WIDTH { state[i] = (state[i] + end[k][i]).cube(); }
        external_linear_layer(state);
    }
}

#[derive(Copy, Clone, Default, Debug, PartialEq)]
pub struct Poseidon31Permutation<T> {
    state: [T; SPONGE_WIDTH],
}
impl<T: Eq> Eq for Poseidon31Permutation<T> {}
impl<T> AsRef<[T]> for Poseidon31Permutation<T> {
    fn as_ref(&self) -> &[T] {
        &self.state
    }
}

pub(crate) trait Permuter31: Sized {
    fn permute(input: [Self; SPONGE_WIDTH]) -> [Self; SPONGE_WIDTH];
}
impl Permuter31 for Target {
    fn permute(_input: [Self; SPONGE_WIDTH]) -> [Self; SPONGE_WIDTH] {
        panic!("Call `permute_swapped()` instead of `permute()`");
    }
}

impl<T: Copy + Debug + Default + Eq + Permuter31 + Send + Sync> PlonkyPermutation<T>
    for Poseidon31Permutation<T>
{
    const RATE: usize = SPONGE_RATE;
    const WIDTH: usize = SPONGE_WIDTH;

    fn new<I: IntoIterator<Item = T>>(elts: I) -> Self {
        let mut perm = Self { state: [T::default(); SPONGE_WIDTH] };
        perm.set_from_iter(elts, 0);
        perm
    }
    fn set_elt(&mut self, elt: T, idx: usize) {
        self.state[idx] = elt;
    }
    fn set_from_slice(&mut self, elts: &[T], start_idx: usize) {
        let begin = start_idx;
        let end = start_idx + elts.len();
        self.state[begin..end].copy_from_slice(elts);
    }
    fn set_from_iter<I: IntoIterator<Item = T>>(&mut self, elts: I, start_idx: usize) {
        for (s, e) in self.state[start_idx..].iter_mut().zip(elts) {
            *s = e;
        }
    }
    fn permute(&mut self) {
        self.state = T::permute(self.state);
    }
    fn squeeze(&self) -> &[T] {
        &self.state[..Self::RATE]
    }
}

impl<F: RichField> Permuter31 for F {
    fn permute(input: [Self; SPONGE_WIDTH]) -> [Self; SPONGE_WIDTH] {
        // RichField only guarantees PrimeField64; KoalaBear is 31-bit so the u64 round-trip is exact.
        let mut res = input
            .map(|x| <F as PrimeField64>::as_canonical_u64(&x))
            .map(KoalaBear::from_canonical_u64);
        permute16(&mut res);
        res.map(|x| <KoalaBear as PrimeField64>::as_canonical_u64(&x))
            .map(F::from_canonical_u64)
    }
}

/// Poseidon2-KoalaBear hash (8-element / 248-bit digest).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Poseidon2KoalaBearHash;
impl<F: RichField> Hasher<F> for Poseidon2KoalaBearHash {
    const HASH_SIZE: usize = 4 * 8;
    type Hash = HashOut<F, 8>;
    type Permutation = Poseidon31Permutation<F>;

    fn hash_no_pad(input: &[F]) -> Self::Hash {
        hash_n_to_hash_no_pad::<F, Self::Permutation, 8>(input)
    }
    fn two_to_one(left: Self::Hash, right: Self::Hash) -> Self::Hash {
        compress::<F, Self::Permutation, 8>(left, right)
    }
}

impl<F: RichField> AlgebraicHasher<F, 8> for Poseidon2KoalaBearHash {
    type AlgebraicPermutation = Poseidon31Permutation<Target>;

    fn permute_swapped<const D: usize>(
        inputs: Self::AlgebraicPermutation,
        swap: BoolTarget,
        builder: &mut CircuitBuilder<F, D, 8>,
    ) -> Self::AlgebraicPermutation
    where
        F: RichField + HasExtension<D>,
        <F as HasExtension<D>>::Extension: TwoAdicField,
    {
        let gate_type: Poseidon2KoalaBearGate<F, D> = Poseidon2KoalaBearGate::<F, D>::new(&builder.config);
        let (row, op) = builder.find_slot(gate_type.clone(), &[], &[]);

        let swap_wire = Poseidon2KoalaBearGate::<F, D>::wire_swap(op);
        let swap_wire = Target::wire(row, swap_wire);
        builder.connect(swap.target, swap_wire);

        let inputs = inputs.as_ref();
        for i in 0..SPONGE_WIDTH {
            let in_wire = Poseidon2KoalaBearGate::<F, D>::wire_input(op, i);
            let in_wire = Target::wire(row, in_wire);
            builder.connect(inputs[i], in_wire);
        }
        Self::AlgebraicPermutation::new(
            (0..SPONGE_WIDTH).map(|i| Target::wire(row, Poseidon2KoalaBearGate::<F, D>::wire_output(op, i))),
        )
    }
}
