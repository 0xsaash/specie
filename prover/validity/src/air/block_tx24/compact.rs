//! Experimental eight-lane layout of the K=32 block AIR. The wide block AIR gives each of its twenty
//! Poseidon2 permutation sites its own columns; the compact layout keeps the first three sites on
//! dedicated lanes and time-shares five lanes among the rest by request flags, at most one request
//! per lane per row. The RCFOLD site has no consumer and is omitted. Each shared lane's routed input
//! is constrained to the active site's input. `pack_trace` converts an honest wide trace into this
//! layout.
use super::*;

pub struct CompactBlockAir<'a>(pub &'a BlockAir);

impl BaseAir<F> for CompactBlockAir<'_> {
    fn width(&self) -> usize {
        WIDTH_COMPACT
    }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        self.0.preprocessed_trace()
    }
}
impl<AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder> Air<AB> for CompactBlockAir<'_> {
    fn eval(&self, builder: &mut AB) {
        self.0.eval_layout::<true, AB>(builder)
    }
}
pub(super) fn constrain_schedule<AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder>(
    builder: &mut AB,
    constants: &Consts24,
    row: &[AB::Var],
) {
    let local = LayoutRow::<_, true>(row);

    let pre = builder.preprocessed();
    let pp = pre.row_slice(0);
    let pn = pre.row_slice(1);
    let req = requests::<AB::Expr>(|i| local[i].into(), |i| pp[i].into(), pn[SMLAST].into());
    let flag = |i: usize| -> AB::Expr { row[FLAGS + flag_index(i)].into() };
    for s in 3..20 {
        if s == 5 {
            continue;
        }
        let f = flag(s);
        let expected = if s == 7 {
            flag(8) + flag(9) - flag(8) * flag(9)
        } else {
            req[s].clone()
        };
        builder.assert_eq(f.clone(), expected);
        builder.assert_bool(f);
    }
    for lane in 3..8 {
        let mut count = AB::Expr::zero();
        for s in 3..20 {
            if LANE[s] == lane {
                count = count + flag(s);
            }
        }
        builder.assert_bool(count);
        let input = core::array::from_fn(|j| row[BASE_INPUT + (lane - 3) * W2 + j].into());
        let _ = emit_perm(builder, constants, input, PLAIN + lane * PB2, &|i| {
            row[i].into()
        });
    }
}
const PLAIN: usize = WIDTH - 20 * PB2;
const BASE_INPUT: usize = PLAIN + 8 * PB2;
const FLAGS: usize = BASE_INPUT + 5 * W2;
pub const WIDTH_COMPACT: usize = FLAGS + 16;
const UNUSED_LANE: usize = usize::MAX;
const LANE: [usize; 20] = [
    0,
    1,
    2,
    3,
    3,
    UNUSED_LANE,
    6,
    3,
    4,
    5,
    3,
    6,
    3,
    3,
    4,
    5,
    6,
    7,
    3,
    4,
];
const fn flag_index(s: usize) -> usize {
    if s < 5 {
        s - 3
    } else {
        s - 4
    }
}
const fn indexes() -> [usize; WIDTH] {
    let mut out = [0; WIDTH];
    let mut pos = 0;
    let mut dst = 0;
    while pos < WIDTH {
        let mut site = 0;
        while site < 20 && PERM_BASES[site] != pos {
            site += 1;
        }
        if site == 20 {
            out[pos] = dst;
            dst += 1;
            pos += 1;
            continue;
        }
        let mut k = 0;
        while k < PB2 {
            out[pos + k] = if site == 5 {
                usize::MAX
            } else {
                PLAIN + PB2 * LANE[site] + k
            };
            k += 1;
        }
        pos += PB2;
    }
    assert!(dst == PLAIN);
    out
}
static COLUMN_MAP: [usize; WIDTH] = indexes();
pub(super) struct LayoutRow<'a, T, const COMPACT: bool>(pub(super) &'a [T]);
impl<T, const COMPACT: bool> std::ops::Index<usize> for LayoutRow<'_, T, COMPACT> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        &self.0[if COMPACT { COLUMN_MAP[i] } else { i }]
    }
}
fn requests<E: AbstractField>(
    l: impl Fn(usize) -> E,
    p: impl Fn(usize) -> E,
    next_last: E,
) -> [E; 20] {
    let d = (p(SC1) - p(SCBC1) - l(SCB2C1)) * l(ISACT);
    let b = p(SC1) * (l(SLOCKW) + l(SRELW) + l(SREGW));
    let change = (l(SDIGFOLD) - l(SLF)) * l(SLASTOUT);
    let owner = l(DCM0) * l(ISACT);
    [
        E::one(),
        E::one(),
        E::one(),
        p(SCB) * p(SC1),
        l(SCB2C1),
        E::zero(),
        l(SRELW),
        E::zero(),
        d,
        b,
        l(SLF),
        l(SLOCKW) * (p(SC0) + p(SC1) + next_last) + l(SREGW) * p(SC0),
        l(STXEW),
        owner.clone(),
        owner,
        l(SDIGFOLD),
        change.clone(),
        change,
        l(SLO_SEG) * p(LEXP),
        l(SLO_SEG) * p(LFOLD),
    ]
}
pub(super) fn bind<AB: AirBuilder<F = F>>(
    builder: &mut AB,
    input: [AB::Expr; W2],
    site: usize,
    row: &[AB::Var],
) -> [AB::Expr; N2] {
    let lane = LANE[site];
    let req: AB::Expr = row[FLAGS + flag_index(site)].into();
    for (i, x) in input.into_iter().enumerate() {
        let routed: AB::Expr = row[BASE_INPUT + (lane - 3) * W2 + i].into();
        builder.assert_zero(req.clone() * (routed - x));
    }
    core::array::from_fn(|i| row[PLAIN + lane * PB2 + pend_out(i)].into())
}
// Recovers routed raw inputs from the existing witness, only for active sites; the proof
// constrains the forward relation independently for each of the 24 inputs.
fn inverse_matrix() -> [[F; W2]; W2] {
    use crate::poseidon2_w24::external_linear_layer;
    let mut m = [[F::zero(); 2 * W2]; W2];
    for i in 0..W2 {
        let mut e = [F::zero(); W2];
        e[i] = F::one();
        external_linear_layer(&mut e);
        for j in 0..W2 {
            m[j][i] = e[j];
        }
        m[i][W2 + i] = F::one();
    }
    for i in 0..W2 {
        let j = (i..W2).find(|&j| m[j][i] != F::zero()).unwrap();
        m.swap(i, j);
        let inv = m[i][i].inverse();
        for v in &mut m[i] {
            *v *= inv;
        }
        let piv = m[i];
        for j in 0..W2 {
            if j != i {
                let t = m[j][i];
                for k in 0..2 * W2 {
                    m[j][k] -= t * piv[k];
                }
            }
        }
    }
    core::array::from_fn(|i| core::array::from_fn(|j| m[i][W2 + j]))
}
/// Packs an honest wide block trace, with or without signature columns, into the compact layout.
pub fn pack_trace(air: &BlockAir, wide: RowMajorMatrix<F>) -> RowMajorMatrix<F> {
    use crate::poseidon2_w24::perm_block;
    assert!(wide.width == WIDTH || wide.width == super::super::block_wots24::WOTS_WIDTH);
    let pp = air.preprocessed_trace().unwrap();
    let rows = wide.values.len() / wide.width;
    let w = wide.width - WIDTH + WIDTH_COMPACT;
    let mut v = vec![F::zero(); rows * w];
    // Cube roots in KoalaBear use 3⁻¹ mod (p − 1); undoing the two linear layers and the first
    // S-box recovers the input to the first full round.
    const CUBE_ROOT_EXPONENT: u64 = 1_420_470_955;
    let inv = inverse_matrix();
    let mul =
        |s: &[F]| -> [F; W2] { core::array::from_fn(|i| (0..W2).map(|j| inv[i][j] * s[j]).sum()) };
    let idle = perm_block(&air.c, &[F::zero(); W2]).0;
    let mut runs = Vec::new();
    let mut i = 0;
    while i < WIDTH {
        if let Some(s) = PERM_BASES.iter().position(|&b| b == i) {
            if s < 3 {
                runs.push((i, COLUMN_MAP[i], PB2));
            }
            i += PB2;
        } else {
            let k = i;
            i += 1;
            while i < WIDTH && !PERM_BASES.contains(&i) {
                i += 1;
            }
            runs.push((k, COLUMN_MAP[k], i - k));
        }
    }
    for (r, (src, dst)) in wide
        .values
        .chunks_exact(wide.width)
        .zip(v.chunks_exact_mut(w))
        .enumerate()
    {
        for &(a, b, n) in &runs {
            dst[b..b + n].copy_from_slice(&src[a..a + n]);
        }
        dst[WIDTH_COMPACT..].copy_from_slice(&src[WIDTH..]);
        let get = |r: usize, c: usize| pp.values.get(r * PRE + c).copied().unwrap_or(F::zero());
        let mut req = requests(|i| src[i], |i| get(r, i), get((r + 1) % rows, SMLAST));
        req[7] = req[8] + req[9] - req[8] * req[9];
        let mut occupied = [false; 8];
        for s in 3..20 {
            if s == 5 {
                continue;
            }
            let f = req[s];
            dst[FLAGS + flag_index(s)] = f;
            if f == F::zero() {
                continue;
            }
            assert_eq!(f, F::one());
            let lane = LANE[s];
            assert!(!occupied[lane], "overlap at row {r} site {s}");
            occupied[lane] = true;
            let b = PERM_BASES[s];
            let start = PLAIN + lane * PB2;
            dst[start..start + PB2].copy_from_slice(&src[b..b + PB2]);
            let t = mul(&src[b..b + W2]);
            let x = mul(&core::array::from_fn::<_, W2, _>(|j| {
                t[j].exp_u64(CUBE_ROOT_EXPONENT) - air.c.beg[0][j]
            }));
            let dest = BASE_INPUT + (lane - 3) * W2;
            dst[dest..dest + W2].copy_from_slice(&x);
        }
        for lane in 3..8 {
            if !occupied[lane] {
                let start = PLAIN + lane * PB2;
                dst[start..start + PB2].copy_from_slice(&idle);
            }
        }
    }
    RowMajorMatrix::new(v, w)
}
