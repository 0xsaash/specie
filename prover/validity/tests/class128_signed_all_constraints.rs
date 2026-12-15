//! Evaluates every constraint of the composed class-128 block+signature AIR, row by row, on the
//! production trace of one genuine signed ordinary spend.
//! The composed AIR is the width-24 block transition plus the embedded batched WOTS verify and the
//! inline XMSS region. The trace has the class-128 shape (coinbase plus 128 delete/insert pairs, padded
//! to 128 signature groups). Group 0 holds a real one-time signature; the other 127 are padding.
//! Two witness masks mark the real group: IS_ACTIVE on the block side and IS_REAL on the batch side.
//! The check is a Rust evaluator over main, preprocessed and public entries; it asserts on any other
//! entry kind. It does not check the MMCS/FRI layer and is not a kernel claim.
//!
//!     BUDGET_ROWS=256 cargo test --release --test class128_signed_all_constraints
//!     cargo test --release --test class128_signed_all_constraints
//!
//! The first form evaluates a prefix of the rows; the second evaluates all (about six minutes), and
//! is what the full gate runs. The fast gate skips the file (ci/validity_tests.tsv).
#![recursion_limit = "256"]
mod common;

use std::collections::HashMap;

use common::{ev, Window};
use p3_field::AbstractField as _;
use p3_field::PrimeField32 as _;
use p3_matrix::Matrix as _;
use p3_uni_stark::{get_symbolic_constraints, SymbolicExpression as SE};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::air::block_wots24::{
    build_trace_wots_nreal, xmss_root_from_leaf, BlockWotsAir, XmssWitness, WOTS_WIDTH,
};
use specie_prover::air::multi_wots_batch24 as mb;
use specie_prover::digest_w24 as txdig;
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, SIG_CLASSES};
use specie_prover::wots_w24::{keygen, sign, KpSeed, CHAINS};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

const FIXTURE_SEED: u64 = 0x_C1A55_128;

#[test]
fn every_composed_constraint_on_a_class128_signed_spend() {
    check_signed_spend(SIG_CLASSES[0] as usize, None, None);
}

#[test]
#[ignore]
fn export_compact_retained_fixture() {
    let path = std::env::var_os("COMPACT_REPLAY_OUT").expect("set COMPACT_REPLAY_OUT to the output file");
    let output = Some(std::path::Path::new(&path));
    match std::env::var("COMPACT_REPLAY_ADDRESS").as_deref() {
        Err(std::env::VarError::NotPresent) => check_signed_spend(1, output, None),
        Ok("nonzero") => {
            let auth = (0..specie_prover::xmss_w24::H)
                .map(|level| core::array::from_fn(|i| F::new((1 + 12 * level + i) as u32)))
                .collect();
            let witness = XmssWitness {
                auths: &[auth],
                leaf_indices: &[0xa55a],
                kps: &[core::array::from_fn(|i| F::new((i + 1) as u32))],
            };
            check_signed_spend(1, output, Some(&witness));
        }
        other => panic!("unsupported COMPACT_REPLAY_ADDRESS: {other:?}"),
    }
}

fn check_signed_spend(class: usize, replay: Option<&std::path::Path>, xmss: Option<&XmssWitness>) {
    let c = Consts24::frozen();
    let depth: usize = std::env::var("BUILDER_DEPTH")
        .ok()
        .and_then(|x| x.parse().ok())
        .unwrap_or(30);
    let n_real: usize = 1;
    let emission = specie_prover::state_machine::emission(0);
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_in = 500_000u64;
    assert!(
        rfee < a_in,
        "the fixture's fee must fit the amount it is taken from"
    );

    let mut ops = vec![Op::CoinbaseInsert];
    for _ in 0..class {
        ops.push(Op::InputDelete);
        ops.push(Op::OutputInsert);
    }
    let rows = core::cmp::max((1 + 2 * class) * (depth + 2), class * mb::GROUP).next_power_of_two();

    let mut r = SmallRng::seed_from_u64(FIXTURE_SEED);

    let keys: Vec<(specie_prover::wots_w24::Keypair, KpSeed)> = (0..class)
        .map(|_| {
            let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
            let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
            (keygen(&c, sk, kp), kp)
        })
        .collect();
    let empty_path = vec![ZERO12; specie_prover::xmss_w24::H];
    let owners: Vec<Word12> = keys
        .iter()
        .enumerate()
        .map(|(i, (kpr, _))| {
            xmss_root_from_leaf(
                &c,
                &kpr.owner,
                xmss.map_or(0, |w| w.leaf_indices[i]),
                xmss.map_or(&[F::zero(); 4], |w| &w.kps[i]),
                xmss.map_or(empty_path.as_slice(), |w| w.auths[i].as_slice()),
            )
        })
        .collect();
    let kps: Vec<KpSeed> = keys.iter().map(|(_, kp)| *kp).collect();

    let in_salt: Vec<Word12> = (0..n_real).map(|_| nd12(&mut r)).collect();
    let out_own: Vec<Word12> = (0..n_real).map(|_| nd12(&mut r)).collect();
    let out_salt: Vec<Word12> = (0..n_real).map(|_| nd12(&mut r)).collect();

    let mut segs = vec![Seg {
        op: Op::CoinbaseInsert,
        amount: emission,
        owner: nd12(&mut r),
        salt: standalone_cb_salt(&c, 0),
    }];
    for j in 0..class {
        if j < n_real {
            segs.push(Seg { op: Op::InputDelete, amount: a_in, owner: owners[j], salt: in_salt[j] });
            segs.push(Seg {
                op: Op::OutputInsert,
                amount: a_in - rfee,
                owner: out_own[j],
                salt: out_salt[j],
            });
        } else {
            segs.push(Seg { op: Op::InputDelete, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
            segs.push(Seg { op: Op::OutputInsert, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
        }
    }

    let sec_total = block::balance_sec_fees_for_test(&mut segs, 0);

    let fee_max = u32::MAX as u64;
    let expiry = u32::MAX as u64;
    assert!(
        rfee + specie_prover::state_machine::sec_fee(0, a_in) <= fee_max,
        "the signed ceiling must cover the realized fee plus the security fee"
    );
    let c_in: Vec<Word12> =
        (0..n_real).map(|j| commitment_of_12(&c, a_in, &owners[j], &in_salt[j])).collect();
    let c_out: Vec<Word12> =
        (0..n_real).map(|j| txdig::change_word(&c, &out_own[j], &out_salt[j])).collect();
    let dig = txdig::seed(
        &c,
        &c_in,
        &c_out,
        fee_max,
        expiry,
        specie_prover::signing_domain::Network::Mainnet.domain_limbs(0),
    );
    let real_digits = txdig::message_digits(&c, &dig);
    let sigmas: Vec<[Word12; CHAINS]> =
        keys.iter().map(|(kpr, _)| sign(&c, kpr, &real_digits).sigma).collect();
    let digits: Vec<[u32; CHAINS]> = vec![real_digits; class];

    let (trace, r_old, r_new) =
        build_trace_wots_nreal(&c, depth, emission, &segs, &sigmas, &digits, &kps, n_real, xmss);
    assert_eq!(
        trace.values.len() / WOTS_WIDTH,
        rows,
        "the built trace must be exactly the class-{class} VK height"
    );

    let msgs: Vec<Word12> = digits.iter().take(n_real).map(|d| mb::sig_message(&c, d)).collect();
    let active: Vec<bool> =
        segs.iter().enumerate().map(|(si, _)| si == 0 || (si - 1) / 2 < n_real).collect();
    let pis = block::public_inputs_msgs_active(&c, &r_old, &r_new, emission, &segs, &msgs, &active);

    let air = BlockWotsAir {
        inner: BlockAir {
            c: c.clone(),
            depth,
            segs: segs.len(),
            ops,
            economics: true,
            derive_emission: true,
            height: 0,
        },
        n_tx: class,
    };

    let prep = <BlockWotsAir as p3_air::BaseAir<F>>::preprocessed_trace(&air);
    if let Some(path) = replay {
        use std::io::Write;
        let packed = block::compact::pack_trace(&air.inner, trace.clone());
        assert_eq!(&packed.values[4442..4447], &kps[0][..]);
        for (i, sigma) in sigmas[0].iter().enumerate() {
            let start = i * packed.width + 3759;
            assert_eq!(&packed.values[start..start + sigma.len()], &sigma[..], "WOTS chain {i}");
        }
        let auth_path = xmss.map_or(empty_path.as_slice(), |x| x.auths[0].as_slice());
        for (level, sibling) in auth_path.iter().enumerate() {
            let start = (133 + level) * packed.width + 5574;
            assert_eq!(&packed.values[start..start + sibling.len()], &sibling[..], "XMSS level {level}");
        }
        for (i, word) in txdig::expand_seed_to_message(&c, &dig).iter().enumerate() {
            assert_eq!(packed.values[(8 * i + 7) * packed.width + 4890], *word, "message word {i}");
        }
        let ends = mb::ends_set_digest_nreal(&c, &sigmas, &digits, &kps, n_real);
        let esdl = 133 * packed.width + 4662;
        assert_eq!(&packed.values[esdl..esdl + ends.len()], &ends[..]);
        let scalar_columns: Vec<_> = (0..block::WIDTH)
            .filter(|col| !block::PERM_BASES.iter().any(|&base| {
                (base..base + specie_prover::poseidon2_w24::PB2).contains(col)
            }))
            .collect();
        assert_eq!(scalar_columns.len(), 1903);
        assert_eq!((trace.width, packed.width), (6203 + 2515, 3759 + 2515));
        assert_eq!(trace.height(), packed.height());
        for (row, (wide, compact)) in trace.values.chunks_exact(trace.width)
            .zip(packed.values.chunks_exact(packed.width)).enumerate()
        {
            for (j, &col) in scalar_columns.iter().enumerate() {
                assert_eq!(compact[j], wide[col], "row {row}, scalar {j}, wide column {col}");
            }
            assert!(compact[3759..] == wide[6203..], "signature suffix changed on row {row}");
        }
        let prep = prep.expect("signed AIR fixed columns");
        let mut out = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
        for line in std::iter::once(pis.as_slice())
            .chain(prep.values.chunks_exact(prep.width))
            .chain(packed.values.chunks_exact(packed.width))
        {
            for (i, v) in line.iter().enumerate() {
                if i > 0 { write!(out, " ").unwrap(); }
                write!(out, "{}", v.as_canonical_u32()).unwrap();
            }
            writeln!(out).unwrap();
        }
        out.flush().unwrap();
        return;
    }
    let prep_width = prep.as_ref().map(|m| m.width()).unwrap_or(0);
    let cons: Vec<SE<F>> = get_symbolic_constraints::<F, _>(&air, prep_width, pis.len());

    let block_only = BlockAir {
        c: c.clone(),
        depth,
        segs: segs.len(),
        ops: segs.iter().map(|s| s.op).collect(),
        economics: true,
        derive_emission: true,
        height: 0,
    };
    let block_prep = <BlockAir as p3_air::BaseAir<F>>::preprocessed_trace(&block_only);
    let block_prep_width = block_prep.as_ref().map(|m| m.width()).unwrap_or(0);
    let block_cons: Vec<SE<F>> =
        get_symbolic_constraints::<F, _>(&block_only, block_prep_width, pis.len());

    eprintln!("---- composed class-{class} signed spend ----");
    eprintln!("fixture            seed {FIXTURE_SEED:#x}, n_real {n_real}, class {class}");
    eprintln!("merkle depth       {depth}");
    eprintln!("trace              {rows} rows x {WOTS_WIDTH} cols  ({} MiB)",
        (trace.values.len() * core::mem::size_of::<F>()) >> 20);
    eprintln!("preprocessed width {prep_width}");
    eprintln!("public inputs      {}", pis.len());
    eprintln!("constraints        composed {}  |  block-only at this shape {}  |  added by the \
               signature composition {}",
        cons.len(), block_cons.len(), cons.len() as i64 - block_cons.len() as i64);
    eprintln!("signature groups   {class} of {} rows each; group 0 is REAL, groups 1..{} are padding",
        mb::GROUP, class - 1);
    eprintln!("active group rows  0..{} (group 0)", mb::GROUP);
    eprintln!("signed input       segs[1] = InputDelete, amount {a_in}, owner = XMSS root above the \
               signed WOTS leaf");
    eprintln!("security fee       {sec_total} (taken from the floating change, credited to the coinbase)");
    eprintln!("signed digest      dig(tx) = {:?}",
        dig.iter().map(|f| f.as_canonical_u32()).collect::<Vec<_>>());
    eprintln!("signed fee ceiling {fee_max}, expiry {expiry}, domain Mainnet");
    eprintln!("signed message     sig_message(digits[0]) = {:?}",
        msgs[0].iter().map(|f| f.as_canonical_u32()).collect::<Vec<_>>());
    assert!(
        !cons.is_empty() && rows >= 2,
        "nothing to evaluate: {} constraints over {rows} rows",
        cons.len()
    );

    let budget: usize = std::env::var("BUDGET_ROWS")
        .ok()
        .and_then(|x| x.parse().ok())
        .unwrap_or(rows)
        .min(rows);
    let partial = budget < rows;

    let zero = vec![F::zero(); prep_width.max(1)];
    let mut held = vec![0usize; cons.len()];
    let mut evaluated = vec![0usize; cons.len()];
    let mut failures: Vec<(usize, usize, F)> = Vec::new();
    let started = std::time::Instant::now();
    for row in 0..budget {
        let nrow = (row + 1) % rows;
        let local = &trace.values[row * WOTS_WIDTH..(row + 1) * WOTS_WIDTH];
        let next = &trace.values[nrow * WOTS_WIDTH..(nrow + 1) * WOTS_WIDTH];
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
            pis: &pis,
            is_first: row == 0,
            is_last: row + 1 == rows,
            is_transition: row + 1 != rows,
        };
        let mut memo: HashMap<*const SE<F>, F> = HashMap::new();
        for (i, con) in cons.iter().enumerate() {
            let v = ev(con, &w, &mut memo);
            evaluated[i] += 1;
            if v == F::zero() {
                held[i] += 1;
            } else if failures.len() < 32 {
                failures.push((i, row, v));
            }
        }
        if row == 0 || (row + 1) % 1024 == 0 {
            eprintln!(
                "  rows {}/{budget} evaluated, {:.1}s elapsed{}",
                row + 1,
                started.elapsed().as_secs_f64(),
                if partial { " (PREFIX)" } else { "" }
            );
        }
    }

    let all: Vec<usize> = (0..cons.len()).filter(|&i| held[i] == evaluated[i]).collect();
    eprintln!(
        "position-by-position: {} of {} composed constraints held on all {budget} evaluated rows \
         ({:.1}s)",
        all.len(),
        cons.len(),
        started.elapsed().as_secs_f64()
    );
    for (i, row, v) in &failures {
        let mut cols = std::collections::BTreeSet::new();
        common::columns_read(&cons[*i], &mut cols);
        let lo = cols.iter().next().copied().unwrap_or(0);
        let hi = cols.iter().next_back().copied().unwrap_or(0);
        let region = if lo >= specie_prover::air::block_wots24::XMSS_BASE {
            "XMSS inline"
        } else if lo >= specie_prover::air::block_tx24::WIDTH {
            "WOTS batch"
        } else {
            "block"
        };
        eprintln!(
            "  VIOLATED constraint {i} at row {row} (segment {}, offset {}): value {v} (expected 0) \
             -- {region} region, reads {} columns in [{lo}, {hi}]",
            row / (depth + 2),
            row % (depth + 2),
            cols.len()
        );
    }
    assert!(
        failures.is_empty(),
        "{} constraint/row position(s) violated; first {} listed above",
        (0..cons.len()).map(|i| evaluated[i] - held[i]).sum::<usize>(),
        failures.len().min(32)
    );
    if partial {
        eprintln!(
            "PARTIAL: {budget} of {rows} rows evaluated (BUDGET_ROWS). Rows {budget}..{rows} were \
             NOT checked; this is a costing run, not the finding's evidence."
        );
    } else {
        eprintln!(
            "ALL {} composed constraints held at every one of {rows} rows -- block transition, \
             batched WOTS verify and the inline XMSS region together, including the owner-digest and \
             message-digest welds that bind them.",
            cons.len()
        );
    }
}
