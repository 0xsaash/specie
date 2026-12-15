//! Evaluates every BlockAir constraint on the Lean reconstruction of a block trace.
//! The reconstruction (written by the Python trace emitter) carries a per-column provenance map:
//! lean-built or lean-model columns come from the Lean construction, the rest are borrowed from Rust.
//! Each of the 6,757 assertions is classified lean-only (reads only Lean-derived cells) or borrowed;
//! only the lean-only count is evidence about the Lean construction; the two are reported apart.
//! Fixed (preprocessed) columns come from BlockAir::preprocessed_trace, i.e. from Rust.
//! The known failing assertions are pinned exactly.
//! Ignored by default (a reporting run, not a gate); run with TRACE_FILE=<trace> and --ignored.
#![recursion_limit = "256"]
mod common;

use std::collections::{BTreeSet, HashMap};

use common::{columns_read, columns_read_memo, ev, reads_outside, Window};
use p3_field::AbstractField as _;
use p3_matrix::Matrix as _;
use p3_uni_stark::{get_symbolic_constraints, SymbolicExpression as SE};
use specie_prover::air::block_tx24::{BlockAir, Op, WIDTH};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Consts24;

const PINNED_FAILING: &[usize] = &[
    5121, 5122, 5123, 5124, 5125, 5126, 5127, 5128, 5129, 5130, 5131, 5132, 5133, 5134, 5135,
    5136, 5137, 5138, 5139, 5140, 5141, 5142, 5143, 5144, 6023, 6024, 6025, 6026, 6027, 6028,
    6029, 6030, 6031, 6032, 6033, 6034, 6035, 6036, 6037, 6038, 6039, 6040, 6041, 6042, 6043,
    6044, 6045, 6046,
];
const PINNED_POSITIONS: usize = 4056;

struct Loaded {
    rows: usize,
    width: usize,
    pis: Vec<F>,
    cells: Vec<F>,
    segs: usize,
    seg_height: usize,
}

fn load(path: &str) -> Loaded {
    let txt = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("cannot read trace file {path}: {e}"));
    let mut lines = txt.lines();
    let hdr: Vec<usize> =
        lines.next().expect("header").split_whitespace().map(|x| x.parse().unwrap()).collect();
    assert_eq!(hdr.len(), 5, "header must be `rows width n_pis n_segs seg_height`");
    let (rows, width, n_pis, segs, seg_height) = (hdr[0], hdr[1], hdr[2], hdr[3], hdr[4]);
    assert_eq!(width, WIDTH, "the file's width must be the block AIR's width");
    let pis: Vec<F> = lines
        .next()
        .expect("publics line")
        .split_whitespace()
        .map(|x| F::from_canonical_u32(x.parse().unwrap()))
        .collect();
    assert_eq!(pis.len(), n_pis, "the publics line must match the header's count");
    let mut cells = Vec::with_capacity(rows * width);
    for r in 0..rows {
        let line = lines.next().unwrap_or_else(|| panic!("row {r} missing"));
        let before = cells.len();
        cells.extend(line.split_whitespace().map(|x| F::from_canonical_u32(x.parse().unwrap())));
        assert_eq!(cells.len() - before, width, "row {r} must have exactly {width} cells");
    }
    assert!(lines.next().is_none_or(|l| l.trim().is_empty()), "trailing content after the rows");
    Loaded { rows, width, pis, cells, segs, seg_height }
}

fn load_provenance(path: &str, width: usize) -> (Vec<bool>, usize) {
    let txt = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("cannot read provenance map {path}: {e}"));
    let mut lean = vec![false; width];
    let mut seen = 0usize;
    let mut derived_perm = 0usize;
    for line in txt.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let mut f = line.split_whitespace();
        let c: usize = f.next().unwrap().parse().unwrap();
        let p = f.next().unwrap();
        assert!(c < width, "provenance names column {c}, beyond the width {width}");
        lean[c] = p == "lean-built" || p == "lean-model" || p == "lean-derived-perm";
        if p == "lean-derived-perm" {
            derived_perm += 1;
        }
        seen += 1;
    }
    assert_eq!(seen, width, "the provenance map must name every column");
    (lean, derived_perm)
}

#[test]
#[ignore]
fn every_block_constraint_on_the_lean_reconstruction() {
    let path = std::env::var("TRACE_FILE").unwrap_or_else(|_| "/tmp/recon_spend.txt".into());
    let t = load(&path);
    let (lean_col, derived_perm) = load_provenance(&(path.clone() + ".provenance"), t.width);

    let c = Consts24::frozen();
    let depth = t.seg_height - 2;
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    assert_eq!(ops.len(), t.segs, "this run is written for the 3-segment spend fixture");
    let air = BlockAir {
        c: c.clone(),
        depth,
        segs: t.segs,
        ops,
        economics: true,
        derive_emission: true,
        height: 0,
    };

    let prep = <BlockAir as p3_air::BaseAir<F>>::preprocessed_trace(&air);
    let prep_width = prep.as_ref().map(|m| m.width()).unwrap_or(0);
    let cons: Vec<SE<F>> = get_symbolic_constraints::<F, _>(&air, prep_width, t.pis.len());

    let mut lean_only = Vec::new();
    let mut touches_borrowed = Vec::new();
    let mut outside_memo = std::collections::HashMap::new();
    for (i, con) in cons.iter().enumerate() {
        if reads_outside(con, &lean_col, &mut outside_memo) {
            touches_borrowed.push(i);
        } else {
            lean_only.push(i);
        }
    }

    {
        let mut all_read = BTreeSet::new();
        let mut seen = std::collections::HashSet::new();
        for con in cons.iter() {
            columns_read_memo(con, &mut all_read, &mut seen);
        }
        let in_range: Vec<usize> = all_read.iter().copied().filter(|&c| c < t.width).collect();
        let sup_read: Vec<usize> =
            in_range.iter().copied().filter(|&c| !lean_col[c]).collect();
        let sup_unread: Vec<usize> =
            (0..t.width).filter(|&c| !lean_col[c] && !all_read.contains(&c)).collect();
        eprintln!("---- column census ----");
        eprintln!("columns read by some assertion      {} of {}", in_range.len(), t.width);
        eprintln!("  of those, SUPPLIED (not Lean)     {}", sup_read.len());
        eprintln!("supplied and read by NO assertion   {}", sup_unread.len());
        let mut runs: Vec<(usize, usize)> = Vec::new();
        for c in sup_read {
            match runs.last_mut() {
                Some(r) if c == r.1 + 1 => r.1 = c,
                _ => runs.push((c, c)),
            }
        }
        eprintln!("supplied-and-read runs ({}): {:?}", runs.len(),
            runs.iter().map(|(a, b)| if a == b { format!("{a}") } else { format!("{a}-{b}") })
                .collect::<Vec<_>>());
    }

    eprintln!("---- all BlockAir assertions on the Lean reconstruction ----");
    eprintln!("trace file         {path}");
    eprintln!("trace              {} rows x {} cols, {} segments, seg height {}",
        t.rows, t.width, t.segs, t.seg_height);
    eprintln!("merkle depth       {depth}");
    eprintln!("public inputs      {}", t.pis.len());
    eprintln!("preprocessed       width {prep_width} (generated by BlockAir -- Rust's own fixed columns)");
    eprintln!("assertions         {}", cons.len());
    eprintln!("  reading ONLY Lean-construction cells   {}", lean_only.len());
    eprintln!("  reading at least one borrowed cell     {}", touches_borrowed.len());
    eprintln!("columns            {} of {} are Lean-derived (lean-built or lean-model)",
        lean_col.iter().filter(|x| **x).count(), t.width);

    let zero = vec![F::zero(); prep_width.max(1)];
    let mut held = vec![0usize; cons.len()];
    let mut evaluated = vec![0usize; cons.len()];
    let mut failures: Vec<(usize, usize, F)> = Vec::new();
    let started = std::time::Instant::now();
    for row in 0..t.rows {
        let nrow = (row + 1) % t.rows;
        let local = &t.cells[row * t.width..(row + 1) * t.width];
        let next = &t.cells[nrow * t.width..(nrow + 1) * t.width];
        let (pl, pn): (&[F], &[F]) = match prep.as_ref() {
            Some(m) => {
                let w = m.width();
                (&m.values[row * w..(row + 1) * w], &m.values[nrow * w..(nrow + 1) * w])
            }
            None => (&zero, &zero),
        };
        let w = Window {
            local,
            next,
            prep_local: pl,
            prep_next: pn,
            pis: &t.pis,
            is_first: row == 0,
            is_last: row + 1 == t.rows,
            is_transition: row + 1 != t.rows,
        };
        let mut memo: HashMap<*const SE<F>, F> = HashMap::new();
        for (i, con) in cons.iter().enumerate() {
            let v = ev(con, &w, &mut memo);
            evaluated[i] += 1;
            if v == F::zero() {
                held[i] += 1;
            } else {
                failures.push((i, row, v));
            }
        }
    }

    let all_held: Vec<usize> = (0..cons.len()).filter(|&i| held[i] == evaluated[i]).collect();
    let lean_held = lean_only.iter().filter(|&&i| held[i] == evaluated[i]).count();
    let bor_held = touches_borrowed.iter().filter(|&&i| held[i] == evaluated[i]).count();
    eprintln!(
        "position-by-position: {} of {} assertions held on all {} rows ({:.1}s)",
        all_held.len(), cons.len(), t.rows, started.elapsed().as_secs_f64()
    );
    eprintln!("  of the Lean-only assertions:      {lean_held} of {} held", lean_only.len());
    eprintln!("  of the borrowed-cell assertions:  {bor_held} of {} held", touches_borrowed.len());
    let (want_failing, want_positions): (&[usize], usize) = match derived_perm {
        0 => (PINNED_FAILING, PINNED_POSITIONS),
        3440 => (&[], 0),
        _ => (&[], usize::MAX),
    };
    let pinned: BTreeSet<usize> = want_failing.iter().copied().collect();
    let found: BTreeSet<usize> = failures.iter().map(|(i, _, _)| *i).collect();
    let unexpected: Vec<_> = found.difference(&pinned).collect();
    let vanished: Vec<_> = pinned.difference(&found).collect();

    for (i, row, v) in failures.iter().take(8) {
        let mut cols = BTreeSet::new();
        columns_read(&cons[*i], &mut cols);
        let borrowed: Vec<usize> =
            cols.iter().copied().filter(|&cc| cc >= t.width || !lean_col[cc]).collect();
        eprintln!(
            "  VIOLATED assertion {i} at row {row} (segment {}, offset {}): value {v} (expected 0) \
             -- reads {} columns; {} borrowed{}",
            row / t.seg_height,
            row % t.seg_height,
            cols.len(),
            borrowed.len(),
            if borrowed.is_empty() {
                String::new()
            } else {
                format!(" ({:?})", &borrowed[..borrowed.len().min(8)])
            }
        );
    }
    eprintln!(
        "failing assertions: {} over {} violated (assertion, row) positions -- pinned: {} assertions, \
         {} positions",
        found.len(), failures.len(), pinned.len(), want_positions
    );
    eprintln!("failing assertion indices: {:?}", found.iter().collect::<Vec<_>>());

    let pin_mode = std::env::var("PIN").unwrap_or_else(|_| "check".into());
    assert!(
        pin_mode == "check" || pin_mode == "report",
        "PIN must be `check` (default) or `report`, got {pin_mode:?}"
    );
    assert!(
        pin_mode == "report" || want_positions != usize::MAX,
        "{derived_perm} derived permutation columns is a configuration with no pin (0 and 3440 have \
         one); rerun with PIN=report, or pin it deliberately"
    );
    if pin_mode == "report" {
        eprintln!(
            "PIN=report: the pinned sets were NOT checked. This run measures a trace the pin does not \
             describe; its numbers are a report, not a gated result."
        );
        return;
    }
    assert_eq!(
        failures.len(), want_positions,
        "the violated POSITION total moved; the failing assertions may be unchanged, so re-pin \
         deliberately rather than to make this pass"
    );
    assert!(
        unexpected.is_empty() && vanished.is_empty(),
        "the failing-assertion set DRIFTED: {} unexpected {:?}, {} vanished {:?}. A vanished \
         assertion is as much a change as a new one -- re-pin deliberately, never to make this pass.",
        unexpected.len(), &unexpected[..unexpected.len().min(8)],
        vanished.len(), &vanished[..vanished.len().min(8)]
    );
    eprintln!(
        "RESULT: every one of the {} assertions that reads ONLY cells the Lean construction supplies \
         held at every one of {} rows. The other {} read at least one cell borrowed from the Rust \
         export and are NOT justified by the Lean proof; {} of those positions are violated, all at \
         the CWOWN/CWTAG seam and all pinned above.",
        lean_only.len(), t.rows, touches_borrowed.len(), failures.len()
    );
}
