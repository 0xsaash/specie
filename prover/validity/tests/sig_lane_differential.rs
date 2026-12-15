//! Differential test of the signature-batch witness lanes against the Lean model.
//! The lanes (MB_A0/D0/D1/KPW/IS_REAL and XM_SIB/BIT/PIDX/KPX) are checked between the Lean model
//! (`SigLanes`) and the composed `block_wots24` trace, on a class-2 block with one real group
//! (non-degenerate XMSS path, odd mixed leaf index) and one class-padding group (the all-zero
//! message's signature, zero seeds).
//! `formal/extracted/sig_lane_fixture.tsv` holds the signature data and `sig_lane_rows.tsv` the
//! nonzero lane cells of the Rust trace. The test regenerates the trace, compares it with the
//! checked-in rows, and with LEAN_REQUIRED=1 also runs `formal/drivers/SigLaneDifferential.lean`, which
//! computes the same rows from the fixture alone. Regenerate the files with SIG_LANES_WRITE=1.
#![recursion_limit = "256"]
use p3_field::{AbstractField, PrimeField32 as _};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{standalone_cb_salt, Op, Seg, MSG_COL, WIDTH as BLOCK_WIDTH};
use specie_prover::air::block_wots24::{
    build_trace_wots_nreal, xmss_root_from_leaf, XmssWitness, WOTS_WIDTH, XMSS_BASE, XMSS_COLUMNS,
};
use specie_prover::air::multi_wots_batch24 as mb;
use specie_prover::dummy_bridge_chain::valid_digits;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::wots_w24::{keygen, sign, KpSeed, CHAINS};
use std::collections::BTreeMap;
use std::fmt::Write as _;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

fn xm(name: &str) -> usize {
    XMSS_BASE + XMSS_COLUMNS.iter().find(|(n, _)| *n == name).unwrap().1
}

fn lanes() -> Vec<(String, usize)> {
    let mut v = Vec::new();
    for i in 0..12 { v.push((format!("MSG_{i}"), MSG_COL + i)); }
    for i in 0..12 { v.push((format!("MB_A0_{i}"), BLOCK_WIDTH + i)); }
    v.push(("MB_D0".into(), BLOCK_WIDTH + mb::D0_COL));
    v.push(("MB_D1".into(), BLOCK_WIDTH + mb::D1_COL));
    for i in 0..5 { v.push((format!("MB_KPW_{i}"), BLOCK_WIDTH + mb::KPW_COL + i)); }
    v.push(("MB_IS_REAL".into(), BLOCK_WIDTH + mb::IS_REAL_COL));
    for i in 0..12 { v.push((format!("XM_SIB_{i}"), xm("XM_SIB") + i)); }
    v.push(("XM_BIT".into(), xm("XM_BIT")));
    v.push(("XM_PIDX".into(), xm("XM_PIDX")));
    v.push(("XM_GIDX".into(), xm("XM_GIDX")));
    for i in 0..4 { v.push((format!("XM_KPX_{i}"), xm("XM_KPX") + i)); }
    v
}

fn build() -> (String, BTreeMap<(usize, String), u32>, String) {
    let c = Consts24::frozen();
    let depth = 30usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let class = 2usize;
    let mut r = SmallRng::seed_from_u64(0x51_6A7E);
    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF));
    let kpr = keygen(&c, sk, kp);
    let d = valid_digits(&mut r);
    let sg = sign(&c, &kpr, &d).sigma;
    let auth: Vec<Word12> = (0..specie_prover::xmss_w24::H).map(|_| nd12(&mut r)).collect();
    let kp_tree: specie_prover::xmss_w24::KpSeed = core::array::from_fn(|_| F::new((r.random::<u32>() & 0x7FFF_FFFF) | 1));
    let idx: u32 = 0b1011_0110_1001_101 & ((1u32 << specie_prover::xmss_w24::H) - 1);
    let owner = xmss_root_from_leaf(&c, &kpr.owner, idx, &kp_tree, &auth);
    let mut dd = [0u32; CHAINS];
    dd[131] = 2;
    dd[132] = 1;
    let sigmas = vec![sg, [ZERO12; CHAINS]];
    let digits = vec![d, dd];
    let kps = vec![kp, [F::zero(); 5]];
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) }];
    segs.push(Seg { op: Op::InputDelete, amount: 100, owner, salt: nd12(&mut r) });
    segs.push(Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) });
    segs.push(Seg { op: Op::InputDelete, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
    segs.push(Seg { op: Op::OutputInsert, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
    let auths = vec![auth.clone()];
    let idxs = vec![idx];
    let kpxs = vec![kp_tree];
    let w = XmssWitness { auths: &auths, leaf_indices: &idxs, kps: &kpxs };
    let (trace, r_old, r_new) = build_trace_wots_nreal(&c, depth, emission, &segs, &sigmas, &digits, &kps, 1, Some(&w));
    let msgs: Vec<Word12> = digits.iter().take(1).map(|d| mb::sig_message(&c, d)).collect();
    let active: Vec<bool> = segs.iter().enumerate().map(|(si, _)| si == 0 || (si - 1) / 2 < 1).collect();
    let pis = specie_prover::air::block_tx24::public_inputs_msgs_active(&c, &r_old, &r_new, emission, &segs, &msgs, &active);
    let rows = trace.values.len() / WOTS_WIDTH;
    assert!(rows >= class * mb::GROUP);
    let mut fx = String::new();
    let word = |fx: &mut String, tag: &str, i: usize, wd: &Word12| {
        for (l, x) in wd.iter().enumerate() { writeln!(fx, "{tag}\t{}\t{}", i * 12 + l, x.as_canonical_u32()).unwrap(); }
    };
    writeln!(fx, "NREAL\t0\t1").unwrap();
    for i in 0..CHAINS { word(&mut fx, "SIGMA", i, &sigmas[0][i]); writeln!(fx, "DIGIT\t{i}\t{}", digits[0][i]).unwrap(); }
    for i in 0..5 { writeln!(fx, "KP\t{i}\t{}", kps[0][i].as_canonical_u32()).unwrap(); }
    for i in 0..4 { writeln!(fx, "KPX\t{i}\t{}", kp_tree[i].as_canonical_u32()).unwrap(); }
    for (h, a) in auth.iter().enumerate() { word(&mut fx, "SIB", h, a); }
    writeln!(fx, "IDX\t0\t{idx}").unwrap();
    let mut cells = BTreeMap::new();
    for (name, col) in lanes() {
        for row in 0..rows {
            let v = trace.values[row * WOTS_WIDTH + col].as_canonical_u32();
            if v != 0 { cells.insert((row, name.clone()), v); }
        }
    }
    let mut dump = String::new();
    writeln!(dump, "{rows} {WOTS_WIDTH} {} {} {} {class}", pis.len(), segs.len(), depth + 2).unwrap();
    writeln!(dump, "{}", pis.iter().map(|x| x.as_canonical_u32().to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    for row in 0..rows {
        writeln!(dump, "{}", (0..WOTS_WIDTH).map(|cc| trace.values[row * WOTS_WIDTH + cc].as_canonical_u32().to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    }
    (fx, cells, dump)
}

fn render(cells: &BTreeMap<(usize, String), u32>) -> String {
    let mut s = String::new();
    for ((row, lane), v) in cells { writeln!(s, "{row}\t{lane}\t{v}").unwrap(); }
    s
}

#[test]
fn sig_lane_model_matches_the_composed_trace() {
    let (fx, cells, dump) = build();
    if let Ok(out) = std::env::var("SIG_TRACE_OUT") { std::fs::write(out, &dump).unwrap(); }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal");
    let fxp = root.join("extracted/sig_lane_fixture.tsv");
    let rowsp = root.join("extracted/sig_lane_rows.tsv");
    let rendered = render(&cells);
    if std::env::var("SIG_LANES_WRITE").is_ok() {
        std::fs::write(&fxp, &fx).unwrap();
        std::fs::write(&rowsp, &rendered).unwrap();
    }
    assert_eq!(std::fs::read_to_string(&fxp).unwrap(), fx, "fixture drifted: regenerate with SIG_LANES_WRITE=1");
    assert_eq!(std::fs::read_to_string(&rowsp).unwrap(), rendered, "rows drifted: regenerate with SIG_LANES_WRITE=1");
    let real = cells.keys().filter(|(_, l)| l == "MB_IS_REAL").count();
    assert_eq!(real, mb::GROUP, "IS_REAL is on every row of the real group and none of the padding group");
    assert!(cells.keys().any(|(_, l)| l == "XM_BIT") && cells.keys().any(|(_, l)| l == "XM_PIDX"));
    let lean = std::process::Command::new("lake")
        .current_dir(&root)
        .args(["env", "lean", "--run", "drivers/SigLaneDifferential.lean"])
        .output();
    match lean {
        Ok(o) if o.status.success() => {
            assert_eq!(String::from_utf8_lossy(&o.stdout), rendered, "the Lean lane model disagrees with the Rust trace");
        }
        other => {
            assert!(std::env::var("LEAN_REQUIRED").is_err(), "Lean was required but did not run: {other:?}");
            eprintln!("Lean not run");
        }
    }
}
