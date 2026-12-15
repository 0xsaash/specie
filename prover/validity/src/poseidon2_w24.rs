//! Width-24 KoalaBear Poseidon2 permutation for the 12-limb (372-bit) consensus digest.
//! It uses 8 full rounds, 23 partial rounds, S-box x^3, the 4x4-block MDS external layer and
//! Plonky3's width-24 internal matrix written in canonical field arithmetic. `hash_two_n12`
//! compresses two 12-limb Words (24 elements, the full width) in one permutation, giving a
//! collision floor of about 2^124.
//!
//! Round constants come from `Xoroshiro128Plus::seed_from_u64(1)` sampled as Plonky3's
//! `Poseidon2::new_from_rng_128` does. The internal matrix is Plonky3's KoalaBear-24 matrix; the
//! upstream KAT, this scalar path, the circuit and the C++ mirror must agree bit for bit.
//! The STARK proof system keeps using the width-16 permutation in [`crate::poseidon2`].

use p3_air::AirBuilder;
use p3_field::AbstractField;

use p3_koala_bear::KoalaBear;

/// The consensus field: KoalaBear, p = 2^31 - 2^24 + 1.
pub type F = KoalaBear;

pub const W2: usize = 24;
pub const HF2: usize = 4;
pub const PR2: usize = 23;
pub const N2: usize = 12;
pub const PB2: usize = 215;

pub type Word12 = [F; N2];
pub const ZERO12: Word12 = [F::new(0); N2];

#[rustfmt::skip]
const EXT24: [[u32; W2]; 8] = [
    [149982203,704414938,1392344226,1491294829,197688581,899311491,1056162890,764723777,449808672,1084903689,171434081,1641662408,655935650,1228113479,1508774146,1421170583,1274387589,403072570,1601967553,1752628859,39886939,2011156828,27642459,208322461],
    [2080282783,836237753,763905965,1984915582,565126060,1782274063,2038996442,1721684758,544756088,815114208,2065774539,1228994480,491926639,1319383600,1898187379,180331270,1723031861,1400175095,397994274,49971757,306272827,1831912802,468535188,1544568889],
    [1114243593,1410646647,1032561517,343087019,1817069394,1629401981,1037947417,1451211528,1719077331,1008116199,734732114,1925215432,1767196516,317664581,1162076651,714677,782036973,428695191,166795905,251324149,1103635030,783239254,2122012652,1204190581],
    [1366222545,1944129258,1481028382,1490120284,927634381,1304512256,527518981,871185958,1388426043,651902213,164257100,579720568,1072663191,495166891,1948505502,455511753,1491155752,1540891214,78341207,592039221,1411255569,1510245508,501808767,480067908],
    [1327703114,1757388607,84722148,2116982772,1456644483,395103279,2099510668,1579956393,1124496440,344620540,564154863,505995716,1783534630,1452085293,478537061,497166395,590069616,941298206,121360795,1710918950,58295855,1966656716,823903742,46772869],
    [2008800701,1933724967,547645206,2084431637,404710466,690580977,1142837322,1086691669,720145094,266900184,2102775952,887192108,1763870627,480187560,324128881,1537830600,1924419105,589108367,697206274,1954012515,314288859,1339645712,1276967891,2115334499],
    [1239850264,250968678,1057884600,161806160,1843058192,530796905,1176208999,869853041,589419483,993129614,187245783,1247582504,1082674459,1081297823,2125883299,1754113479,1409813241,38283386,657125044,651327182,77222010,771629145,1230937996,1673178804],
    [1973291092,1367328506,152530862,1960858500,1937801510,1782469632,562192210,797204431,71145990,1943544917,413305647,453630530,1387751024,207418466,476826975,831136080,1616958391,1127269632,864278847,1589448247,344003410,859186698,1194280755,53810370],
];
#[rustfmt::skip]
const INT24: [u32; PR2] = [
    1475309711,1604913442,85068631,1444129279,1414889795,653614125,1182643810,1388372356,1946013790,
    268183366,686147078,2043777806,729291779,1169374074,1584014400,1759655381,866044459,182405952,
    1590589192,1891900223,1966378364,678570106,1655410529,
];

/// Canonical coefficient on the state sum in the internal matrix: R^-1 mod p, R = 2^32.
pub const INTERNAL_SUM_COEFF24: u32 = 1057030144;

#[rustfmt::skip]
const INTERNAL_DIAG24: [u32; W2] = [
    16646145, 1057030144, 2114060288, 2097414143, 2064121853, 1997537273, 1864368113, 1598029793,
    1065353153, 2130706306, 2130706179, 2130705925, 2130705417, 2130704401, 2130702369, 2130698305,
    2130690177, 2130673921, 2130641409, 2130576385, 2130446337, 2130186241, 2129666049, 2126544897,
];

/// The consensus internal diagonal as canonical u32, for validation and the circuit.
pub fn internal_diag_u32() -> [u32; W2] {
    INTERNAL_DIAG24
}

/// Frozen width-24 round constants in the AIR layout (beginning full, partial, ending full).
#[derive(Clone)]
pub struct Consts24 {
    pub beg: [[F; W2]; HF2],
    pub part: [F; PR2],
    pub end: [[F; W2]; HF2],
}

impl Consts24 {
    pub fn frozen() -> Self {
        Consts24 {
            beg: core::array::from_fn(|k| core::array::from_fn(|i| F::from_canonical_u32(EXT24[k][i]))),
            part: core::array::from_fn(|k| F::from_canonical_u32(INT24[k])),
            end: core::array::from_fn(|k| core::array::from_fn(|i| F::from_canonical_u32(EXT24[4 + k][i]))),
        }
    }
}

#[inline] pub fn pbeg(k: usize, i: usize) -> usize { k * W2 + i }
#[inline] pub fn ppart(k: usize) -> usize { 96 + k }
#[inline] pub fn pend(k: usize, i: usize) -> usize { 119 + k * W2 + i }
#[inline] pub fn pend_out(i: usize) -> usize { pend(HF2 - 1, i) }

/// External linear layer: 4x4-block MDS plus outer circulant over six blocks.
pub fn external_linear_layer<A: AbstractField>(state: &mut [A; W2]) {
    for c in 0..(W2 / 4) {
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
        (0..W2).step_by(4).map(|j| state[j + k].clone()).fold(A::zero(), |a, x| a + x)
    });
    for i in 0..W2 {
        state[i] = state[i].clone() + sums[i % 4].clone();
    }
}

/// Plonky3's width-24 internal linear layer in canonical field arithmetic.
pub fn internal_linear_layer<A: AbstractField>(state: &mut [A; W2]) {
    let full_sum: A = state.iter().cloned().fold(A::zero(), |a, x| a + x);
    let scaled_sum = full_sum * A::from_canonical_u32(INTERNAL_SUM_COEFF24);
    for i in 0..W2 {
        state[i] = scaled_sum.clone() + state[i].clone() * A::from_canonical_u32(INTERNAL_DIAG24[i]);
    }
}

/// Native permutation of a width-24 input; returns the 215-column trace block and output[12].
pub fn perm_block(c: &Consts24, input: &[F; W2]) -> ([F; PB2], Word12) {
    let mut blk = [F::zero(); PB2];
    let mut state = *input;
    external_linear_layer(&mut state);
    for k in 0..HF2 {
        let mut t = [F::zero(); W2];
        for i in 0..W2 { t[i] = (state[i] + c.beg[k][i]).cube(); }
        external_linear_layer(&mut t);
        for i in 0..W2 { blk[pbeg(k, i)] = t[i]; }
        state = t;
    }
    for k in 0..PR2 {
        let s0 = (state[0] + c.part[k]).cube();
        blk[ppart(k)] = s0;
        state[0] = s0;
        internal_linear_layer(&mut state);
    }
    for k in 0..HF2 {
        let mut t = [F::zero(); W2];
        for i in 0..W2 { t[i] = (state[i] + c.end[k][i]).cube(); }
        external_linear_layer(&mut t);
        for i in 0..W2 { blk[pend(k, i)] = t[i]; }
        state = t;
    }
    let mut out = ZERO12;
    out.copy_from_slice(&state[..N2]);
    (blk, out)
}

/// 2-to-1 compression: the first 12 elements of Poseidon2_24([a ‖ b]), one permutation.
pub fn hash_two_n12(c: &Consts24, a: &Word12, b: &Word12) -> Word12 {
    let mut input = [F::zero(); W2];
    input[..N2].copy_from_slice(a);
    input[N2..].copy_from_slice(b);
    perm_block(c, &input).1
}

/// KAT display: each limb as 8 hex digits, concatenated (96 hex characters).
pub fn hexw(w: &Word12) -> String {
    use p3_field::PrimeField32;
    w.iter().map(|l| format!("{:08x}", l.as_canonical_u32())).collect()
}

/// Packs two Words into the permutation input [a ‖ b].
pub fn pack_w2(a: &Word12, b: &Word12) -> [F; W2] {
    let mut x = [F::zero(); W2];
    x[..N2].copy_from_slice(a);
    x[N2..].copy_from_slice(b);
    x
}

/// Runs one compression, writes its trace block to row[off..off+PB2], returns the output.
pub fn perm_into(c: &Consts24, row: &mut [F], off: usize, a: &Word12, b: &Word12) -> Word12 {
    let (blk, out) = perm_block(c, &pack_w2(a, b));
    row[off..off + PB2].copy_from_slice(&blk);
    out
}

/// Constrains the row's committed round states to the permutation of `state`; returns the output.
pub fn emit_perm<AB, G>(b: &mut AB, c: &Consts24, mut state: [AB::Expr; W2], base: usize, l: &G) -> [AB::Expr; N2]
where
    AB: AirBuilder<F = F>,
    G: Fn(usize) -> AB::Expr,
{
    external_linear_layer(&mut state);
    for k in 0..HF2 {
        for i in 0..W2 { state[i] = (state[i].clone() + c.beg[k][i]).cube(); }
        external_linear_layer(&mut state);
        for i in 0..W2 { b.assert_eq(state[i].clone(), l(base + pbeg(k, i))); state[i] = l(base + pbeg(k, i)); }
    }
    for k in 0..PR2 {
        let s0 = (state[0].clone() + c.part[k]).cube();
        b.assert_eq(s0, l(base + ppart(k)));
        state[0] = l(base + ppart(k));
        internal_linear_layer(&mut state);
    }
    for k in 0..HF2 {
        for i in 0..W2 { state[i] = (state[i].clone() + c.end[k][i]).cube(); }
        external_linear_layer(&mut state);
        for i in 0..W2 { b.assert_eq(state[i].clone(), l(base + pend(k, i))); state[i] = l(base + pend(k, i)); }
    }
    core::array::from_fn(|i| l(base + pend_out(i)))
}
