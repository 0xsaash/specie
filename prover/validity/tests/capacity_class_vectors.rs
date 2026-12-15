//! Emits the block capacity ladder as test vectors so the C++ mirror can be checked against Rust.
//! The node's ledger header carries C++ copies of block_segment_count, block_capacity_segs,
//! block_capacity_load and block_capacity_class from state_machine.rs. Hand-typed expectations could be
//! wrong together with the formula, so this test dumps the Rust outputs for a grid of inputs.
//! A divergence matters most when the node accepts a block the circuit cannot represent, which is a
//! liveness hole. The grid is weighted to boundaries: every class edge, segment-per-signature edges,
//! the input/output limits, over-top values that map to no class, and a seeded pseudo-random spread.
//!
//!     cargo test --release --test capacity_class_vectors -- --ignored dump_capacity_vectors

use specie_prover::state_machine::{
    block_capacity_class, block_capacity_load, block_capacity_segs, block_segment_count,
    SEG_PER_SIG_EQUIV, SIG_CLASSES,
};

/// Values each parameter is swept over: small edges, class edges and over-top values.
fn axis() -> Vec<u64> {
    let mut v: Vec<u64> = vec![0, 1, 2, 7, 8, 9, 31, 32, 33];
    for &c in &SIG_CLASSES {
        for d in [0u64, 1] {
            v.push(c.saturating_sub(d));
            v.push(c + d);
        }
        let e = c * SEG_PER_SIG_EQUIV;
        v.push(e.saturating_sub(1));
        v.push(e);
        v.push(e + 1);
    }
    let top = *SIG_CLASSES.iter().max().unwrap();
    v.extend([top + 1, top * 2, top * SEG_PER_SIG_EQUIV]);
    v.sort_unstable();
    v.dedup();
    v
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn upto(&mut self, n: u64) -> u64 {
        self.next() % (n + 1)
    }
}

#[test]
#[ignore = "writes node/test/fixtures/capacity_class_vectors.txt for the C++ mirror check"]
fn dump_capacity_vectors() {
    let ax = axis();
    let mut rows: Vec<(u64, u64, u64, u64, u64, u64, u64)> = Vec::new();

    for &tin in &ax {
        for &tout in &ax {
            rows.push((1, tin, tout, 0, 0, 0, 0));
        }
    }
    for &v in &ax {
        rows.push((1, 1, 1, v, 0, 0, 0));
        rows.push((1, 1, 1, 0, v, 0, 0));
        rows.push((1, 1, 1, 0, 0, v, 0));
        rows.push((1, 1, 1, 0, 0, 0, v));
        rows.push((v, 1, 1, 0, 0, 0, 0));
    }
    let mut r = Rng(0x0CAC_1759_0FF1_CE11);
    for _ in 0..4096 {
        rows.push((
            r.upto(64),
            r.upto(1100),
            r.upto(1100),
            r.upto(64),
            r.upto(64),
            r.upto(64),
            r.upto(64),
        ));
    }
    rows.sort_unstable();
    rows.dedup();

    let mut out = String::new();
    out.push_str("# capacity ladder vectors -- Rust state_machine.rs is authoritative.\n");
    out.push_str("# cb tin tout v2 v3 matured releases | segs capacity_segs capacity_load class\n");
    out.push_str("# class 0 means NO class: the load exceeds the top SIG_CLASSES member.\n");
    out.push_str(&format!(
        "# SIG_CLASSES {:?}  SEG_PER_SIG_EQUIV {}\n",
        SIG_CLASSES, SEG_PER_SIG_EQUIV
    ));
    let mut no_class = 0usize;
    for &(cb, tin, tout, v2, v3, m, rel) in &rows {
        let segs = block_segment_count(cb, tin, tout, v2, v3, rel);
        let csegs = block_capacity_segs(cb, tin, tout, v2, v3, m, rel);
        let load = block_capacity_load(cb, tin, tout, v2, v3, m, rel);
        let class = block_capacity_class(load).unwrap_or(0);
        if class == 0 {
            no_class += 1;
        }
        out.push_str(&format!(
            "{cb} {tin} {tout} {v2} {v3} {m} {rel} {segs} {csegs} {load} {class}\n"
        ));
    }

    assert!(
        no_class > 0,
        "no vector exceeds the top class, so the ladder's refusal edge is untested"
    );
    assert!(
        rows.len() > 2000,
        "only {} vectors: the grid collapsed",
        rows.len()
    );
    let path = std::env::var("SPECIE_CAPACITY_VECTORS_OUT").unwrap_or_else(|_| {
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../node/test/fixtures/capacity_class_vectors.txt").to_string()
    });
    std::fs::write(&path, out).expect("write the capacity vectors");
    eprintln!(
        "wrote capacity vectors: {} rows ({} with NO class) to {}",
        rows.len(),
        no_class,
        path
    );
}
