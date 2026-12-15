//! Width-16 Poseidon2 over KoalaBear (S-box x^3, 8 full rounds, 20 partial rounds). This is the
//! proof-system hash: the STARK MMCS and FRI challenger permutation. It is not the consensus digest,
//! which is the width-24 hash in [`crate::poseidon2_w24`].
//!
//! `Consts::frozen()` holds the canonical KoalaBear Poseidon2 round constants. `perm_block` is the
//! native permutation and `emit_perm` emits the in-AIR constraints over a row's committed round
//! post-states (degree <= 3). The round math is written out here independently and imports nothing
//! from `p3_koala_bear`; equality with the reference permutation is tested.

use p3_field::AbstractField;
use p3_air::AirBuilder;
use p3_koala_bear::KoalaBear;

pub use crate::poseidon2_w24::F;
pub const W: usize = 16;
pub const HF: usize = 4;
pub const PR: usize = 20;
pub const N: usize = 8;
pub const PB: usize = 148;

pub type Word = [F; N];
pub const ZERO: Word = [KoalaBear::new(0); N];

/// Frozen Poseidon2 round constants in the AIR layout (beginning full, partial, ending full).
#[derive(Clone)]
pub struct Consts {
    pub beg: [[F; W]; HF],
    pub part: [F; PR],
    pub end: [[F; W]; HF],
}

impl Consts {
    /// The canonical KoalaBear width-16 Poseidon2 round constants.
    pub fn frozen() -> Self {
        #[rustfmt::skip]
        const EXT: [[u32; W]; 8] = [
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
        const INT: [u32; PR] = [
            0x54DFEB5D,0x7D40AFD6,0x722CB316,0x106A4573,0x45A7CCDB,0x44061375,0x154077A5,0x45744FAA,
            0x4EB5E5EE,0x3794E83F,0x47C7093C,0x5694903C,0x69CB6299,0x373DF84C,0x46A0DF58,0x46B8758A,
            0x3241EBCB,0x0B09D233,0x1AF42357,0x1E66CEC2,
        ];
        Consts {
            beg: core::array::from_fn(|k| core::array::from_fn(|i| F::from_canonical_u32(EXT[k][i]))),
            part: core::array::from_fn(|k| F::from_canonical_u32(INT[k])),
            end: core::array::from_fn(|k| core::array::from_fn(|i| F::from_canonical_u32(EXT[4 + k][i]))),
        }
    }
}

#[inline] pub fn pbeg(k: usize, i: usize) -> usize { k * W + i }
#[inline] pub fn ppart(k: usize) -> usize { 64 + k }
#[inline] pub fn pend(k: usize, i: usize) -> usize { 84 + k * W + i }
#[inline] pub fn pend_out(i: usize) -> usize { pend(HF - 1, i) }

#[rustfmt::skip]
const INTERNAL_DIAG: [u32; W] = [
    0x7EFFFFFF, 0x00000001, 0x00000002, 0x3F800001, 0x00000003, 0x00000004, 0x3F800000, 0x7EFFFFFE,
    0x7EFFFFFD, 0x7E810001, 0x6F200001, 0x7EFFFF82, 0x007F0000, 0x0FE00000, 0x07F00000, 0x0000007F,
];
#[inline]

/// External linear layer: 4x4-block MDS plus outer circulant.
pub fn external_linear_layer<A: AbstractField>(state: &mut [A; W]) {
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
        (0..W).step_by(4).map(|j| state[j + k].clone()).fold(A::zero(), |a, x| a + x)
    });
    for i in 0..W {
        state[i] = state[i].clone() + sums[i % 4].clone();
    }
}

/// Internal linear layer J + Diag(V) with the optimized diagonal.
pub fn internal_linear_layer<A: AbstractField>(state: &mut [A; W]) {
    let full_sum: A = state.iter().cloned().fold(A::zero(), |a, x| a + x);
    for i in 0..W {
        state[i] = full_sum.clone() + state[i].clone() * A::from_canonical_u32(INTERNAL_DIAG[i]);
    }
}

/// Native permutation of a width-16 input; returns the 148-column trace block and output[8].
pub fn perm_block(c: &Consts, input: &[F; W]) -> ([F; PB], Word) {
    let mut blk = [F::zero(); PB];
    let mut state = *input;
    external_linear_layer(&mut state);
    for k in 0..HF {
        let mut t = [F::zero(); W];
        for i in 0..W { t[i] = (state[i] + c.beg[k][i]).cube(); }
        external_linear_layer(&mut t);
        for i in 0..W { blk[pbeg(k, i)] = t[i]; }
        state = t;
    }
    for k in 0..PR {
        let s0 = (state[0] + c.part[k]).cube();
        blk[ppart(k)] = s0;
        state[0] = s0;
        internal_linear_layer(&mut state);
    }
    for k in 0..HF {
        let mut t = [F::zero(); W];
        for i in 0..W { t[i] = (state[i] + c.end[k][i]).cube(); }
        external_linear_layer(&mut t);
        for i in 0..W { blk[pend(k, i)] = t[i]; }
        state = t;
    }
    let mut out = ZERO;
    out.copy_from_slice(&state[..N]);
    (blk, out)
}

#[inline]
// One generic body serves the scalar and every packed (SIMD) field, so they cannot drift apart.
fn permute16_into<A>(state: &mut [A; W], c: &Consts)
where
    A: AbstractField + core::ops::Add<F, Output = A>,
{
    external_linear_layer(state);
    for k in 0..HF {
        for i in 0..W { state[i] = (state[i].clone() + c.beg[k][i]).cube(); }
        external_linear_layer(state);
    }
    for k in 0..PR {
        state[0] = (state[0].clone() + c.part[k]).cube();
        internal_linear_layer(state);
    }
    for k in 0..HF {
        for i in 0..W { state[i] = (state[i].clone() + c.end[k][i]).cube(); }
        external_linear_layer(state);
    }
}

/// In-place width-16 permutation used as the STARK MMCS perm (non-consensus).
pub fn permute16(state: &mut [F; W]) {
    static FROZEN: std::sync::OnceLock<Consts> = std::sync::OnceLock::new();
    permute16_into(state, FROZEN.get_or_init(Consts::frozen));
}

#[cfg(target_arch = "aarch64")]
pub fn permute16_packed(state: &mut [p3_koala_bear::PackedKoalaBearNeon; W]) {
    static FROZEN: std::sync::OnceLock<Consts> = std::sync::OnceLock::new();
    permute16_into(state, FROZEN.get_or_init(Consts::frozen));
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(all(feature = "simd-avx512", target_feature = "avx512f"))))]
pub fn permute16_packed(state: &mut [p3_koala_bear::PackedKoalaBearAVX2; W]) {
    static FROZEN: std::sync::OnceLock<Consts> = std::sync::OnceLock::new();
    permute16_into(state, FROZEN.get_or_init(Consts::frozen));
}

#[cfg(all(target_arch = "x86_64", feature = "simd-avx512", target_feature = "avx512f"))]
pub fn permute16_packed(state: &mut [p3_koala_bear::PackedKoalaBearAVX512; W]) {
    static FROZEN: std::sync::OnceLock<Consts> = std::sync::OnceLock::new();
    permute16_into(state, FROZEN.get_or_init(Consts::frozen));
}

/// 2-to-1 compression: the first 8 output elements of Poseidon2([a ‖ b]).
pub fn hash_two(c: &Consts, a: &Word, b: &Word) -> Word {
    let mut input = [F::zero(); W];
    input[..N].copy_from_slice(a);
    input[N..].copy_from_slice(b);
    perm_block(c, &input).1
}

/// Constrains the row's committed round states to the permutation of `state`; returns the output.
pub fn emit_perm<AB, G>(b: &mut AB, c: &Consts, mut state: [AB::Expr; W], base: usize, l: &G) -> [AB::Expr; N]
where
    AB: AirBuilder<F = F>,
    G: Fn(usize) -> AB::Expr,
{
    external_linear_layer(&mut state);
    for k in 0..HF {
        for i in 0..W { state[i] = (state[i].clone() + c.beg[k][i]).cube(); }
        external_linear_layer(&mut state);
        for i in 0..W { b.assert_eq(state[i].clone(), l(base + pbeg(k, i))); state[i] = l(base + pbeg(k, i)); }
    }
    for k in 0..PR {
        let s0 = (state[0].clone() + c.part[k]).cube();
        b.assert_eq(s0, l(base + ppart(k)));
        state[0] = l(base + ppart(k));
        internal_linear_layer(&mut state);
    }
    for k in 0..HF {
        for i in 0..W { state[i] = (state[i].clone() + c.end[k][i]).cube(); }
        external_linear_layer(&mut state);
        for i in 0..W { b.assert_eq(state[i].clone(), l(base + pend(k, i))); state[i] = l(base + pend(k, i)); }
    }
    core::array::from_fn(|i| l(base + pend_out(i)))
}
