//! Row-by-row differential of the block selector lanes: Rust trace builder vs Lean model vs golden.
//!
//! Compares the selector and sibling lane cells the block trace builder produces against the
//! committed golden table, and against the Lean model when it can run (set LEAN_REQUIRED=1 to make
//! a missing Lean toolchain a failure). Mutation controls flip single cells and require exactly
//! one mismatch to be reported, so the comparison cannot pass vacuously.

use p3_field::PrimeField32 as _;
use specie_prover::air::block_tx24::{
    self as block, BIT_COL, DEL_COL, HASNEXT_COL, HOSTW_COL, INS_COL, ISACT_COL, MAT_COL, Op,
    RPSIB_COL, SIB_COL, SCB2_COL, SLKTX_COL, SLO_SEG_COL, SLOCKW_COL, SREGW_COL, SRELW_COL, SRGTX_COL, STXEW_COL, Seg,
    WIDTH,
};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Consts24;
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

type Key = (String, usize, String);
type Cells = BTreeMap<Key, u32>;

const LANES: [(&str, usize); 15] = [
    ("ISACT", ISACT_COL),
    ("DEL", DEL_COL),
    ("INS", INS_COL),
    ("MAT", MAT_COL),
    ("SLOCKW", SLOCKW_COL),
    ("SRELW", SRELW_COL),
    ("SREGW", SREGW_COL),
    ("SLKTX", SLKTX_COL),
    ("SRGTX", SRGTX_COL),
    ("SCB2", SCB2_COL),
    ("SLO_SEG", SLO_SEG_COL),
    ("BIT", BIT_COL),
    ("HOSTW", HOSTW_COL),
    ("HASNEXT", HASNEXT_COL),
    ("STXEW", STXEW_COL),
];

const INO_LANES: [(&str, usize); 2] = [("INO0", 0), ("INO1", 1)];

fn parse_cells(source: &str) -> Cells {
    let mut cells = Cells::new();
    for (line_no, line) in source.lines().enumerate() {
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), 4, "line {}: {line}", line_no + 1);
        let key = (
            fields[0].to_owned(),
            fields[1].parse().unwrap(),
            fields[2].to_owned(),
        );
        let value = fields[3].parse().unwrap();
        assert!(
            cells.insert(key, value).is_none(),
            "duplicate line {}",
            line_no + 1
        );
    }
    cells
}

fn trace_cells() -> Cells {
    let c = Consts24::frozen();
    let prior_fee = block::set_trace_base_fee(0);
    let zero = [F::default(); 12];
    let seg = |op| Seg {
        op,
        amount: 0,
        owner: zero,
        salt: zero,
    };
    let mut cells = Cells::new();
    for (name, tail) in [
        ("spend", None),
        ("lock", Some(Op::BridgeLock)),
        ("register", Some(Op::BridgeRegister)),
    ] {
        let mut debit = seg(if name == "lock" {
            Op::InputDeleteLock
        } else {
            Op::InputDelete
        });
        let mut reward = seg(Op::CoinbaseInsert);
        if name == "register" {
            debit.amount = specie_prover::bridge_register::REGISTRATION_FEE + 84;
            reward.amount = specie_prover::state_machine::sec_fee(0, debit.amount);
            assert_eq!(
                debit.amount - specie_prover::bridge_register::REGISTRATION_FEE,
                specie_prover::state_machine::sec_fee(0, debit.amount)
            );
        }
        let mut segs = vec![
            reward,
            seg(Op::CoinbaseInsert),
            debit,
            seg(Op::OutputInsert),
        ];
        if let Some(op) = tail {
            segs.push(seg(op));
        }
        let (trace, _, _) = block::build_trace_msgs_min(&c, 2, 0, &segs, &[], 32);
        assert_eq!(trace.values.len() / WIDTH, 32, "{name}: trace height");
        for row in 0..32 {
            for (lane, column) in LANES {
                if lane == "BIT" && !(8..16).contains(&row) {
                    continue;
                }
                cells.insert(
                    (name.to_owned(), row, lane.to_owned()),
                    trace.values[row * WIDTH + column].as_canonical_u32(),
                );
            }
        }
    }
    let mk = |op, amount: u64, o: u32, s: u32| Seg {
        op,
        amount,
        owner: std::array::from_fn(|i| F::new(o + i as u32)),
        salt: std::array::from_fn(|i| F::new(s + i as u32)),
    };
    for (name, tail) in [
        ("ino", None),
        ("inolock", Some(mk(Op::BridgeLock, 777_777, 51, 61))),
        ("inoreg", Some(mk(Op::BridgeRegister, 0, 91, 1))),
    ] {
        let mut segs = vec![
            mk(Op::CoinbaseInsert, 305_419_896, 11, 101),
            mk(Op::CoinbaseInsert, 100_000, 21, 201),
            mk(if name == "inolock" { Op::InputDeleteLock } else { Op::InputDelete }, 2_000_000_000, 31, 301),
            mk(Op::OutputInsert, 1_234_567, 41, 401),
        ];
        if let Some(t) = tail {
            segs.push(t);
        }
        let (trace, _, _) = block::build_trace_msgs_min(&c, 2, 0, &segs, &[], 32);
        for seg in 0..segs.len() {
            for j in 0..2 {
                for (lane, column) in INO_LANES {
                    cells.insert(
                        (name.to_owned(), seg * 4 + j, lane.to_owned()),
                        trace.values[(seg * 4 + j) * WIDTH + column].as_canonical_u32(),
                    );
                }
            }
        }
        for (seg, s) in segs.iter().enumerate() {
            if name != "ino" || !matches!(s.op, Op::InputDelete | Op::InputDeleteLock | Op::OutputInsert) {
                continue;
            }
            for j in 2..4 {
                let row = seg * 4 + j;
                for (lane, column) in INO_LANES {
                    cells.insert(
                        (name.to_owned(), row, lane.to_owned()),
                        trace.values[row * WIDTH + column].as_canonical_u32(),
                    );
                }
                for l in 0..12 {
                    cells.insert(
                        (name.to_owned(), row, format!("SIB{l}")),
                        trace.values[row * WIDTH + SIB_COL + l].as_canonical_u32(),
                    );
                    cells.insert(
                        (name.to_owned(), row, format!("RPSIB{l}")),
                        trace.values[row * WIDTH + RPSIB_COL + l].as_canonical_u32(),
                    );
                }
            }
        }
    }
    block::set_trace_base_fee(prior_fee);
    cells
}

fn mismatches(expected: &Cells, actual: &Cells) -> Vec<String> {
    let keys: BTreeSet<_> = expected.keys().chain(actual.keys()).collect();
    keys.into_iter()
        .filter_map(|key| {
            let e = expected.get(key);
            let a = actual.get(key);
            (e != a).then(|| {
                format!(
                    "{} row {} lane {}: expected {e:?}, actual {a:?}",
                    key.0, key.1, key.2
                )
            })
        })
        .collect()
}

fn assert_same(label: &str, expected: &Cells, actual: &Cells) {
    let errors = mismatches(expected, actual);
    assert!(
        errors.is_empty(),
        "{label}: {} mismatch(es)\n{}",
        errors.len(),
        errors
            .iter()
            .take(24)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}

#[test]
fn witness_lanes_match_lean_and_rust() {
    let golden = parse_cells(include_str!("../../../formal/extracted/witness_lane_rows.tsv"));
    assert_eq!(
        golden.len(),
        3 * (32 * (LANES.len() - 1) + 8) + (4 + 5 + 5) * 2 * INO_LANES.len() + 2 * 2 * (INO_LANES.len() + 24),
        "fixture cell count"
    );
    let actual = trace_cells();
    assert_same("Rust builder vs golden", &golden, &actual);

    let formal_dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal");
    let lean = format!(
        "{}/.elan/bin/lake",
        std::env::var("HOME").unwrap_or_default()
    );
    match Command::new(&lean)
        .args(["env", "lean", "--run", "drivers/WitnessLaneDifferential.lean"])
        .current_dir(formal_dir)
        .output()
    {
        Ok(output) if output.status.success() => {
            let lean_cells = parse_cells(&String::from_utf8(output.stdout).unwrap());
            assert_same("Lean model vs golden", &golden, &lean_cells);
            assert_same("Lean model vs Rust builder", &lean_cells, &actual);
            eprintln!(
                "witness lane differential: {} cells, {} lanes, 6 fixtures",
                golden.len(),
                LANES.len() + INO_LANES.len() + 24
            );
        }
        other => {
            let detail = match other {
                Ok(output) => format!(
                    "exit {:?}: {}",
                    output.status,
                    String::from_utf8_lossy(&output.stderr)
                ),
                Err(e) => e.to_string(),
            };
            if std::env::var("LEAN_REQUIRED").ok().as_deref() == Some("1") {
                panic!("Lean model did not run: {detail}");
            }
            eprintln!("Lean model not run: {detail}");
        }
    }

    for (lane, _) in INO_LANES {
        let mut changed = actual.clone();
        *changed.get_mut(&("ino".to_owned(), 1, lane.to_owned())).unwrap() ^= 1;
        let errors = mismatches(&golden, &changed);
        assert_eq!(errors.len(), 1, "mutation control for {lane}: {errors:?}");
        assert!(errors[0].contains(&format!("lane {lane}:")), "{errors:?}");
    }
    for lane in ["INO0", "SIB0", "SIB11", "RPSIB0", "RPSIB11"] {
        let mut changed = actual.clone();
        *changed.get_mut(&("ino".to_owned(), 11, lane.to_owned())).unwrap() ^= 1;
        let errors = mismatches(&golden, &changed);
        assert_eq!(errors.len(), 1, "mutation control for {lane}: {errors:?}");
        assert!(errors[0].contains(&format!("lane {lane}:")), "{errors:?}");
    }
    for (lane, _) in LANES {
        let mut changed = actual.clone();
        let key = (
            "spend".to_owned(),
            if lane == "BIT" { 8 } else { 0 },
            lane.to_owned(),
        );
        *changed.get_mut(&key).unwrap() ^= 1;
        let errors = mismatches(&golden, &changed);
        assert_eq!(errors.len(), 1, "mutation control for {lane}: {errors:?}");
        assert!(errors[0].contains(&format!("lane {lane}:")), "{errors:?}");
    }
}
