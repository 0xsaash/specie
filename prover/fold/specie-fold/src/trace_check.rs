//! Non-panicking trace check, run before `prove` on the production block path.
//!
//! In release builds the STARK prover does not check the trace against the constraints, so an
//! unsatisfiable block trace would be proven into a bogus proof that fails much later in the class
//! wrap with a panic, poisoning the prover. This checker evaluates every constraint on every row and
//! returns the first violation as a typed value, so the caller can reject before spending the prove.
//!
//! It is an `AirBuilder` over base-field values with public values and preprocessed columns. Rows are
//! checked in parallel and the reported row is the minimum violating one, so results are deterministic.
use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir, PairBuilder};
use p3_field::{AbstractField, PrimeField32};
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixView};
use p3_matrix::stack::VerticalPair;
use p3_matrix::Matrix;

type F = KoalaBear;

/// The first violated constraint: row, constraint index, nonzero residual and assertion site.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TraceViolation {
    pub row: usize,
    pub constraint: usize,
    pub residual: u32,
    pub site_file: &'static str,
    pub site_line: u32,
}

/// An `AirBuilder` that evaluates constraints on one row pair and records the first violation.
pub struct RowCheckBuilder<'a> {
    main: VerticalPair<RowMajorMatrixView<'a, F>, RowMajorMatrixView<'a, F>>,
    preprocessed: VerticalPair<RowMajorMatrixView<'a, F>, RowMajorMatrixView<'a, F>>,
    public_values: &'a [F],
    is_first_row: F,
    is_last_row: F,
    is_transition: F,
    idx: usize,
    first_violation: Option<(usize, F, &'static core::panic::Location<'static>)>,
}

impl RowCheckBuilder<'_> {
    fn record(&mut self, v: F, loc: &'static core::panic::Location<'static>) {
        if v != F::zero() && self.first_violation.is_none() {
            self.first_violation = Some((self.idx, v, loc));
        }
        self.idx += 1;
    }
}

impl<'a> AirBuilder for RowCheckBuilder<'a> {
    type F = F;
    type Expr = F;
    type Var = F;
    type M = VerticalPair<RowMajorMatrixView<'a, F>, RowMajorMatrixView<'a, F>>;
    fn main(&self) -> Self::M { self.main }
    fn is_first_row(&self) -> Self::Expr { self.is_first_row }
    fn is_last_row(&self) -> Self::Expr { self.is_last_row }
    fn is_transition_window(&self, size: usize) -> Self::Expr {
        debug_assert_eq!(size, 2, "only the 2-row transition window is supported");
        self.is_transition
    }
    #[track_caller]
    fn assert_zero<I: Into<Self::Expr>>(&mut self, x: I) {
        self.record(x.into(), core::panic::Location::caller());
    }
    #[track_caller]
    fn assert_eq<I1: Into<Self::Expr>, I2: Into<Self::Expr>>(&mut self, x: I1, y: I2) {
        self.record(x.into() - y.into(), core::panic::Location::caller());
    }
}
impl AirBuilderWithPublicValues for RowCheckBuilder<'_> {
    type PublicVar = F;
    fn public_values(&self) -> &[F] { self.public_values }
}
impl PairBuilder for RowCheckBuilder<'_> {
    fn preprocessed(&self) -> Self::M { self.preprocessed }
}

/// Checks every constraint on every row; Ok iff all hold, never panics on a bad trace.
pub fn check_trace<A>(air: &A, main: &RowMajorMatrix<F>, public_values: &[F]) -> Result<(), TraceViolation>
where
    A: BaseAir<F> + for<'a> Air<RowCheckBuilder<'a>> + Sync,
{
    let height = main.height();
    if height == 0 { return Ok(()); }
    let prep: RowMajorMatrix<F> = air.preprocessed_trace().unwrap_or_else(|| RowMajorMatrix::new(vec![], 0));
    let prep_width = prep.width();
    let check_row = |i: usize| -> Option<TraceViolation> {
        let i_next = (i + 1) % height;
        let (local, next) = (main.row_slice(i), main.row_slice(i_next));
        let mv = VerticalPair::new(RowMajorMatrixView::new_row(&*local), RowMajorMatrixView::new_row(&*next));
        let empty: [F; 0] = [];
        let (pl, pn): (&[F], &[F]) = if prep_width == 0 {
            (&empty, &empty)
        } else {
            (&prep.values[i * prep_width..(i + 1) * prep_width], &prep.values[i_next * prep_width..(i_next + 1) * prep_width])
        };
        let pv = VerticalPair::new(RowMajorMatrixView::new_row(pl), RowMajorMatrixView::new_row(pn));
        let mut b = RowCheckBuilder {
            main: mv, preprocessed: pv, public_values,
            is_first_row: F::from_bool(i == 0), is_last_row: F::from_bool(i == height - 1), is_transition: F::from_bool(i != height - 1),
            idx: 0, first_violation: None,
        };
        air.eval(&mut b);
        b.first_violation.map(|(constraint, residual, loc)| TraceViolation {
            row: i, constraint, residual: residual.as_canonical_u32(), site_file: loc.file(), site_line: loc.line(),
        })
    };
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).clamp(1, 64);
    let chunk = height.div_ceil(threads);
    let first = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                let lo = t * chunk;
                let hi = ((t + 1) * chunk).min(height);
                let check_row = &check_row;
                s.spawn(move || (lo..hi).find_map(|i| check_row(i)))
            })
            .collect();
        handles.into_iter().filter_map(|h| h.join().expect("trace-check worker")).min_by_key(|v| v.row)
    });
    match first { Some(v) => Err(v), None => Ok(()) }
}
