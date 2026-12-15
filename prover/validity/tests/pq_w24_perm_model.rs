//! Checks that the Lean Poseidon2 model matches the production AIR: the equations stated about a
//! compression block are the constraints poseidon2_w24::emit_perm emits at that base and wiring.
//! The test compares the real symbolic constraints of bridge_lock_pair24, mint_commitment24 and
//! block_tx24 with the model_residuals function, a hand-written Rust transcription of the Lean
//! definitions, at fixed pseudo-random assignments. The link from that transcription to the Lean
//! text itself is manual review. A deterministic multiset comparison catches a wrong base offset,
//! input wiring, round constant or round structure. A negative control perturbs a round constant
//! and requires the comparison to fail. One test emits the block wiring table that
//! ci/lean/check_perm_wirings.py compares against the Lean premises. Run with --release; no proving.
use p3_air::BaseAir;
use p3_field::{AbstractField, Field};
use p3_uni_stark::{get_symbolic_constraints, Entry, SymbolicExpression as SE};
use specie_prover::air::bridge_lock_pair24::{BridgeLockPair24Air, NUM_PIS, WIDTH};
use specie_prover::air::mint_commitment24::{MintCommitment24Air, NUM_PIS as MINT_PIS, WIDTH as MINT_WIDTH};
use specie_prover::air::block_tx24::{BlockAir, Op};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{internal_diag_u32, Consts24, INTERNAL_SUM_COEFF24, N2, W2};

fn mds4(s: &[F; W2], i: usize) -> F {
    let b = 4 * (i / 4);
    let (x0, x1, x2, x3) = (s[b], s[b + 1], s[b + 2], s[b + 3]);
    let t01 = x0 + x1;
    let t23 = x2 + x3;
    let t0123 = t01 + t23;
    let t01123 = t0123 + x1;
    let t01233 = t0123 + x3;
    match i % 4 {
        0 => t01123 + t01,
        1 => t01123 + x2 + x2,
        2 => t01233 + t23,
        _ => t01233 + x0 + x0,
    }
}

fn col_sum(m: &[F; W2], k: usize) -> F { m[k] + m[k + 4] + m[k + 8] + m[k + 12] + m[k + 16] + m[k + 20] }

fn ext_lin(s: &[F; W2]) -> [F; W2] {
    let m: [F; W2] = core::array::from_fn(|i| mds4(s, i));
    core::array::from_fn(|i| m[i] + col_sum(&m, i % 4))
}

fn full_sum(s: &[F; W2]) -> F { s.iter().fold(F::zero(), |a, x| a + *x) }

fn int_lin(s: &[F; W2]) -> [F; W2] {
    let fs = full_sum(s) * F::from_canonical_u32(INTERNAL_SUM_COEFF24);
    let d = internal_diag_u32();
    core::array::from_fn(|i| fs + s[i] * F::from_canonical_u32(d[i]))
}

fn full_round(rc: &[F; W2], s: &[F; W2]) -> [F; W2] {
    ext_lin(&core::array::from_fn(|i| (s[i] + rc[i]).cube()))
}

#[allow(dead_code)]
fn part_round(c: F, s: &[F; W2]) -> [F; W2] {
    let mut u = *s;
    u[0] = (s[0] + c).cube();
    int_lin(&u)
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Var { Cell(usize), Pp(usize), Pub(usize) }

#[derive(Clone, Default)]
struct Lin { k: u32, terms: Vec<(Var, u32)> }

impl Lin {
    fn zero() -> Lin { Lin::default() }
    fn konst(k: u32) -> Lin { Lin { k, terms: vec![] } }
    fn cell(c: usize) -> Lin { Lin { k: 0, terms: vec![(Var::Cell(c), 1)] } }
    fn term(v: Var, k: u32) -> Lin { Lin { k: 0, terms: vec![(v, k)] } }
    fn add(mut self, o: Lin) -> Lin { self.k += o.k; self.terms.extend(o.terms); self.norm() }
    fn norm(mut self) -> Lin {
        self.terms.sort();
        let mut out: Vec<(Var, u32)> = Vec::new();
        for (v, k) in self.terms.into_iter() {
            match out.last_mut() {
                Some((v0, k0)) if *v0 == v => *k0 = ((*k0 as u64 + k as u64) % 2130706433) as u32,
                _ => out.push((v, k)),
            }
        }
        out.retain(|(_, k)| *k != 0);
        Lin { k: self.k % 2130706433, terms: out }
    }
    fn text(&self) -> String {
        let mut parts: Vec<String> = self.terms.iter().map(|(v, k)| match v {
            Var::Cell(c) => format!("{k}*c{c}"),
            Var::Pp(c) => format!("{k}*p{c}"),
            Var::Pub(i) => format!("{k}*P{i}"),
        }).collect();
        if self.k != 0 || parts.is_empty() { parts.push(format!("{}", self.k)); }
        parts.join("+")
    }
    fn eval(&self, row: &[F], pp: &[F], pis: &[F]) -> F {
        let mut acc = F::from_canonical_u32(self.k);
        for (v, k) in &self.terms {
            let x = match v { Var::Cell(c) => row[*c], Var::Pp(c) => pp[*c], Var::Pub(i) => pis[*i] };
            acc += x * F::from_canonical_u32(*k);
        }
        acc
    }
}

type Half = Vec<Lin>;
fn wcols(col: usize) -> Half { (0..N2).map(|i| Lin::cell(col + i)).collect() }
fn zero12() -> Half { (0..N2).map(|_| Lin::zero()).collect() }
fn lane0(l: Lin) -> Half { (0..N2).map(|i| if i == 0 { l.clone() } else { Lin::zero() }).collect() }

struct Blk { air: &'static str, base: usize, lo: Half, hi: Half }

impl Blk {
    fn state(&self, row: &[F], pp: &[F], pis: &[F]) -> [F; W2] {
        core::array::from_fn(|i| if i < N2 { self.lo[i].eval(row, pp, pis) } else { self.hi[i - N2].eval(row, pp, pis) })
    }
}

fn height_w() -> Half {
    lane0(Lin::term(Var::Pub(118), 1).add(Lin::term(Var::Pub(119), 65536)))
}
fn op_word() -> Half {
    let op_type = Lin::cell(2955)
        .add(Lin::term(Var::Pp(6), 1))
        .add(Lin::cell(4608))
        .add(Lin::term(Var::Cell(2969), 2))
        .add(Lin::term(Var::Cell(4374), 3))
        .add(Lin::term(Var::Cell(4375), 3))
        .add(Lin::term(Var::Cell(4376), 5));
    (0..N2).map(|i| match i {
        0 => op_type.clone(), 1 => Lin::cell(4373), 2 => Lin::cell(5389), 3 => Lin::cell(5390),
        4 => Lin::cell(specie_prover::air::block_tx24::RELG_LO_COL),
        5 => Lin::cell(specie_prover::air::block_tx24::RELG_HI_COL), _ => Lin::zero(),
    }).collect()
}
fn single_low16() -> Half {
    lane0((0..16).fold(Lin::zero(), |a, k| a.add(Lin::term(Var::Cell(3690 + k), 1u32 << k))))
}
fn dom_word() -> Half {
    (0..N2).map(|i| match i { 0 => Lin::konst(1112362580), 1 => Lin::cell(12), _ => Lin::zero() }).collect()
}

fn blocks() -> Vec<Blk> {
    let b = |air, base, lo, hi| Blk { air, base, lo, hi };
    vec![
        b("bridge_lock_pair24", 0,
          (0..N2).map(|i| match i { 0 => Lin::term(Var::Pub(0), 1), 1 => Lin::term(Var::Pub(1), 1), _ => Lin::zero() }).collect(),
          (0..N2).map(|i| Lin::term(Var::Pub(2 + i), 1)).collect()),
        b("mint_commitment24", 37, dom_word(), wcols(0)),
        b("mint_commitment24", 252, wcols(228), wcols(13)),
        b("mint_commitment24", 467, wcols(443), wcols(25)),
        b("block_tx24", 72, wcols(0), wcols(12)),
        b("block_tx24", 287, wcols(24), wcols(36)),
        b("block_tx24", 1774, wcols(1762), wcols(3431)),
        b("block_tx24", 2001, wcols(1989), wcols(5396)),
        b("block_tx24", 3001, wcols(2977), wcols(3431)),
        b("block_tx24", 5551, lane0(Lin::konst(specie_prover::digest_w24::DOM_LAST_OUTPUT)), wcols(3446)),
        b("block_tx24", 3216, wcols(5742), wcols(12)),
        b("block_tx24", 3733, wcols(3721), single_low16()),
        b("block_tx24", 1078, wcols(1054), wcols(1066)),
        b("block_tx24", 576, op_word(), wcols(1018)),
        b("block_tx24", 791, wcols(1006), wcols(767)),
        b("block_tx24", 4393, wcols(4381), wcols(767)),
        b("block_tx24", 1305, wcols(1293), wcols(12)),
        b("block_tx24", 1544, wcols(1532), wcols(1520)),
        b("block_tx24", 4158, height_w(), zero12()),
        b("block_tx24", 4609, height_w(), lane0(Lin::konst(1))),
        b("block_tx24", 2443, wcols(263), wcols(2216)),
    ]
}

/// Residuals the Lean permutation-block structure prescribes, one per equation, for a wired block.
fn model_residuals(c: &Consts24, off: usize, x: &[F; W2], cell: &dyn Fn(usize) -> F) -> Vec<F> {
    let pbeg = |k: usize, i: usize| off + k * W2 + i;
    let ppart = |k: usize| off + 96 + k;
    let pend = |k: usize, i: usize| off + 119 + k * W2 + i;
    let mut out = Vec::new();
    let mut prev: [F; W2] = ext_lin(x);
    for k in 0..4 {
        let want = full_round(&c.beg[k], &prev);
        for i in 0..W2 { out.push(want[i] - cell(pbeg(k, i))); }
        prev = core::array::from_fn(|i| cell(pbeg(k, i)));
    }
    let mut ps = prev;
    for k in 0..23 {
        out.push((ps[0] + c.part[k]).cube() - cell(ppart(k)));
        let mut u = ps;
        u[0] = cell(ppart(k));
        ps = int_lin(&u);
    }
    let mut prev = ps;
    for k in 0..4 {
        let want = full_round(&c.end[k], &prev);
        for i in 0..W2 { out.push(want[i] - cell(pend(k, i))); }
        prev = core::array::from_fn(|i| cell(pend(k, i)));
    }
    out
}

fn eval(e: &SE<F>, row: &[F], pis: &[F], memo: &mut std::collections::HashMap<*const SE<F>, F>) -> F {
    let key = e as *const SE<F>;
    if let Some(v) = memo.get(&key) { return *v; }
    let out = match e {
        SE::Variable(v) => match v.entry {
            Entry::Main { offset: 0 } => row[v.index],
            Entry::Public => pis[v.index],
            _ => panic!("the lock-pair AIR reads only row 0 and the public inputs (got {:?})", v.entry),
        },
        SE::IsFirstRow => F::zero(),
        SE::IsLastRow => F::zero(),
        SE::IsTransition => F::one(),
        SE::Constant(k) => *k,
        SE::Add { x, y, .. } => eval(x, row, pis, memo) + eval(y, row, pis, memo),
        SE::Sub { x, y, .. } => eval(x, row, pis, memo) - eval(y, row, pis, memo),
        SE::Mul { x, y, .. } => eval(x, row, pis, memo) * eval(y, row, pis, memo),
        SE::Neg { x, .. } => -eval(x, row, pis, memo),
    };
    memo.insert(key, out);
    out
}

fn eval_rows(e: &SE<F>, row: &[F], w: usize, pp: &[F], pw: usize, pis: &[F],
             memo: &mut std::collections::HashMap<*const SE<F>, F>) -> F {
    let key = e as *const SE<F>;
    if let Some(v) = memo.get(&key) { return *v; }
    let out = match e {
        SE::Variable(v) => match v.entry {
            Entry::Main { offset } => row[offset * w + v.index],
            Entry::Preprocessed { offset } => pp[offset * pw + v.index],
            Entry::Public => pis[v.index],
            _ => panic!("unexpected entry {:?}", v.entry),
        },
        SE::IsFirstRow => F::zero(),
        SE::IsLastRow => F::zero(),
        SE::IsTransition => F::one(),
        SE::Constant(k) => *k,
        SE::Add { x, y, .. } => eval_rows(x, row, w, pp, pw, pis, memo) + eval_rows(y, row, w, pp, pw, pis, memo),
        SE::Sub { x, y, .. } => eval_rows(x, row, w, pp, pw, pis, memo) - eval_rows(y, row, w, pp, pw, pis, memo),
        SE::Mul { x, y, .. } => eval_rows(x, row, w, pp, pw, pis, memo) * eval_rows(y, row, w, pp, pw, pis, memo),
        SE::Neg { x, .. } => -eval_rows(x, row, w, pp, pw, pis, memo),
    };
    memo.insert(key, out);
    out
}

fn rand_f(state: &mut u64) -> F {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    F::from_canonical_u32(((*state >> 11) % 2130706433) as u32)
}

#[test]
fn lean_perm_model_matches_emit_perm() {
    let c = Consts24::frozen();
    let air = BridgeLockPair24Air { c: c.clone() };
    assert!(BaseAir::<F>::preprocessed_trace(&air).is_none(), "the lock-pair AIR has no preprocessed trace");
    let cons = get_symbolic_constraints::<F, _>(&air, 0, NUM_PIS);
    assert_eq!(cons.len(), 215 + N2, "unexpected constraint count for bridge_lock_pair24");
    let blk: Vec<Blk> = blocks().into_iter().filter(|b| b.air == "bridge_lock_pair24").collect();
    assert_eq!(blk.len(), 1);

    for trial in 0..16u64 {
        let mut st = 0x9E3779B97F4A7C15u64 ^ (trial.wrapping_mul(0xA24BAED4963EE407));
        for _ in 0..8 { rand_f(&mut st); }
        let row: Vec<F> = (0..WIDTH).map(|_| rand_f(&mut st)).collect();
        let pis: Vec<F> = (0..NUM_PIS).map(|_| rand_f(&mut st)).collect();
        let mut memo = std::collections::HashMap::new();
        let air_res: Vec<F> = cons.iter().map(|e| eval(e, &row, &pis, &mut memo)).collect();

        let cell = |i: usize| row[i];
        let mut model_res = model_residuals(&c, blk[0].base, &blk[0].state(&row, &[], &pis), &cell);
        for i in 0..N2 { model_res.push(row[119 + 3 * W2 + i] - pis[14 + i]); }

        let key = |v: &Vec<F>| {
            let mut k: Vec<u32> = v.iter().map(|x| <F as p3_field::PrimeField32>::as_canonical_u32(x)).collect();
            k.sort_unstable();
            k
        };
        assert_eq!(
            key(&air_res),
            key(&model_res),
            "trial {trial}: the Lean model's perm-block equations differ from emit_perm's constraints"
        );
    }
}

#[test]
fn lean_mint_perm_blocks_match_air() {
    let c = Consts24::frozen();
    let air = MintCommitment24Air { c: c.clone() };
    let cons = get_symbolic_constraints::<F, _>(&air, 0, MINT_PIS);
    assert_eq!(cons.len(), 3 * 215 + 49, "unexpected constraint count for mint_commitment24");
    let blks: Vec<Blk> = blocks().into_iter().filter(|b| b.air == "mint_commitment24").collect();
    assert_eq!(blks.len(), 3);
    for trial in 0..16u64 {
        let mut st = 0x2545F4914F6CDD1Du64 ^ (trial.wrapping_mul(0x9E3779B97F4A7C15));
        for _ in 0..8 { rand_f(&mut st); }
        let row: Vec<F> = (0..MINT_WIDTH).map(|_| rand_f(&mut st)).collect();
        let pis: Vec<F> = (0..MINT_PIS).map(|_| rand_f(&mut st)).collect();
        let mut memo = std::collections::HashMap::new();
        let air_res: Vec<F> = cons.iter().map(|e| eval(e, &row, &pis, &mut memo)).collect();

        let cell = |i: usize| row[i];
        let mut model_res = Vec::new();
        for b in &blks { model_res.extend(model_residuals(&c, b.base, &b.state(&row, &[], &pis), &cell)); }
        for i in 0..37 { model_res.push(cell(i) - pis[i]); }
        for i in 0..N2 { model_res.push(cell(658 + i) - pis[37 + i]); }

        let key = |v: &Vec<F>| {
            let mut k: Vec<u32> = v.iter().map(|x| <F as p3_field::PrimeField32>::as_canonical_u32(x)).collect();
            k.sort_unstable();
            k
        };
        assert_eq!(key(&air_res), key(&model_res),
            "trial {trial}: the Lean MintPermBlocks premise differs from mint_commitment24's constraints");
    }
}

#[test]
fn lean_block_perm_blocks_match_air() {
    let c = Consts24::frozen();
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    let air = BlockAir { c: c.clone(), depth: 2, segs: ops.len(), ops, economics: true, derive_emission: true, height: 0 };
    let prep_w = BaseAir::<F>::preprocessed_trace(&air).map(|m| m.width).unwrap_or(0);
    let width = BaseAir::<F>::width(&air);
    let cons = get_symbolic_constraints::<F, _>(&air, prep_w, 256);
    for trial in 0..4u64 {
        let mut st = 0x853C49E6748FEA9Bu64 ^ (trial.wrapping_mul(0xDA942042E4DD58B5));
        for _ in 0..8 { rand_f(&mut st); }
        let row: Vec<F> = (0..2 * width).map(|_| rand_f(&mut st)).collect();
        let pp: Vec<F> = (0..2 * prep_w.max(1)).map(|_| rand_f(&mut st)).collect();
        let pis: Vec<F> = (0..256).map(|_| rand_f(&mut st)).collect();
        let mut memo = std::collections::HashMap::new();
        let air_res: Vec<F> =
            cons.iter().map(|e| eval_rows(e, &row, width, &pp, prep_w, &pis, &mut memo)).collect();

        let cell = |i: usize| row[i];
        let blks: Vec<Blk> = blocks().into_iter().filter(|b| b.air == "block_tx24").collect();
        assert_eq!(blks.len(), 17, "the block_tx24 wiring table lost or gained a block");
        let mut model_res = Vec::new();
        for b in &blks { model_res.extend(model_residuals(&c, b.base, &b.state(&row, &pp, &pis), &cell)); }
        assert_eq!(model_res.len(), 17 * 215);

        let mut pool: std::collections::HashMap<u32, usize> = std::collections::HashMap::new();
        for v in &air_res { *pool.entry(<F as p3_field::PrimeField32>::as_canonical_u32(v)).or_insert(0) += 1; }
        for (n, v) in model_res.iter().enumerate() {
            let k = <F as p3_field::PrimeField32>::as_canonical_u32(v);
            let e = pool.get_mut(&k).unwrap_or_else(|| {
                panic!("trial {trial}: modelled block-perm equation {n} is not a block_tx24 constraint")
            });
            assert!(*e > 0, "trial {trial}: modelled block-perm equation {n} occurs more often than in the AIR");
            *e -= 1;
        }
    }
}

#[test]
fn emit_perm_block_wirings() {
    let mut o = String::from("# air base half lane expr — the WIRED INPUT LANES of every perm block the Lean premises model,\n# emitted from the same `blocks()` table this test builds its model states from (so the table cannot describe a\n# wiring the test does not use). `c<n>` = main cell, `p<n>` = preprocessed cell, `P<n>` = public input; each lane is\n# a linear form `k*var+…+const` in canonical coefficients. Checked against the Lean premise structures and their\n# helper DEFINITIONS by ci/lean/check_perm_wirings.py. Regenerate: EXTRACT_WRITE=1.\n");
    for b in blocks() {
        for (half, lanes) in [("lo", &b.lo), ("hi", &b.hi)] {
            for (i, l) in lanes.iter().enumerate() {
                o.push_str(&format!("{} {} {} {} {}\n", b.air, b.base, half, i, l.clone().norm().text()));
            }
        }
    }
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/extracted/perm_block_wirings.txt");
    if std::env::var("EXTRACT_WRITE").is_ok() {
        std::fs::write(path, &o).unwrap();
    } else {
        let golden = std::fs::read_to_string(path).expect("perm wiring table missing — run with EXTRACT_WRITE=1");
        assert_eq!(o, golden, "the perm wiring table drifted");
    }
}

#[test]
fn lean_perm_model_twin_is_discriminating() {
    let mut c = Consts24::frozen();
    let air = BridgeLockPair24Air { c: Consts24::frozen() };
    let cons = get_symbolic_constraints::<F, _>(&air, 0, NUM_PIS);
    c.part[7] += F::one();
    let mut st = 0xDEADBEEFCAFEBABEu64;
    let row: Vec<F> = (0..WIDTH).map(|_| rand_f(&mut st)).collect();
    let pis: Vec<F> = (0..NUM_PIS).map(|_| rand_f(&mut st)).collect();
    let mut memo = std::collections::HashMap::new();
    let air_res: Vec<F> = cons.iter().map(|e| eval(e, &row, &pis, &mut memo)).collect();
    let x: [F; W2] = core::array::from_fn(|i| {
        if i == 0 { pis[0] } else if i == 1 { pis[1] } else if i < N2 { F::zero() } else { pis[2 + (i - N2)] }
    });
    let mut model_res = model_residuals(&c, 0, &x, &|i| row[i]);
    for i in 0..N2 { model_res.push(row[119 + 3 * W2 + i] - pis[14 + i]); }
    let key = |v: &Vec<F>| {
        let mut k: Vec<u32> = v.iter().map(|x| <F as p3_field::PrimeField32>::as_canonical_u32(x)).collect();
        k.sort_unstable();
        k
    };
    assert_ne!(key(&air_res), key(&model_res), "the twin did not detect a perturbed round constant");
}
