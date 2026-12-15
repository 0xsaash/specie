//! Occupancy equivalence across independent implementations.
//! The block AIR's public-input builder (block_tx24::block_occupancy), whose values the fold welds to
//! the in-circuit VSACC and BLOAD accumulators, must reproduce conformance/occupancy_kats.json for
//! every pinned block shape: one or two coinbase outputs, v1 fans, v2 lock, v3 register, releases,
//! matured inserts and a mixed block. The Rust reference and the C++ engine
//! (state-trees/check_occupancy_kats.cpp) reproduce the same file, so the three derivations cannot
//! drift. Also checks that the active-mask path agrees with dropping the inactive transaction.
use p3_field::AbstractField;
use specie_prover::air::block_tx24::{block_occupancy, Op, Seg};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Word12;

fn seg(op: Op) -> Seg { let z: Word12 = [F::zero(); 12]; Seg { op, amount: 0, owner: z, salt: z } }

fn segs_for(cb: u64, txs: &[(u8, usize, usize)], rel: u64, matured: u64) -> Vec<Seg> {
    let mut v = Vec::new();
    for _ in 0..cb { v.push(seg(Op::CoinbaseInsert)); }
    for _ in 0..matured { v.push(seg(Op::MaturedCoinbaseInsert)); }
    for &(ver, n_in, n_out) in txs {
        for _ in 0..n_in { v.push(seg(if ver == 2 { Op::InputDeleteLock } else { Op::InputDelete })); }
        for _ in 0..n_out { v.push(seg(Op::OutputInsert)); }
        if ver == 2 { v.push(seg(Op::BridgeLock)); }
        if ver == 3 { v.push(seg(Op::BridgeRegister)); }
    }
    for _ in 0..rel { v.push(seg(Op::BridgeRelease([F::zero(); 12], 25_000))); }
    v
}

#[test]
fn air_pi_builder_reproduces_occupancy_kats_for_every_shape() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/occupancy_kats.json");
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let num = |s: &str| -> u64 { s.parse().unwrap() };
    let vecs = v["vectors"].as_array().unwrap();
    assert!(vecs.len() >= 15);
    for vec in vecs {
        let name = vec["name"].as_str().unwrap();
        let cb = num(vec["coinbase_outputs"].as_str().unwrap());
        let rel = num(vec["releases"].as_str().unwrap());
        let mat = num(vec["matured"].as_str().unwrap());
        let txs: Vec<(u8, usize, usize)> = vec["txs"].as_str().unwrap().split(',').filter(|s| !s.is_empty()).map(|s| {
            let p: Vec<u64> = s.split(':').map(|x| x.parse().unwrap()).collect();
            (p[0] as u8, p[1] as usize, p[2] as usize)
        }).collect();
        let segs = segs_for(cb, &txs, rel, mat);
        let (pl, ld) = block_occupancy(&segs, &[]);
        assert_eq!(pl, num(vec["payload_vbytes"].as_str().unwrap()), "AIR PI builder payload_vbytes ≠ KAT: {name}");
        assert_eq!(ld, num(vec["load"].as_str().unwrap()), "AIR PI builder block_load ≠ KAT: {name}");
        if !txs.is_empty() {
            let mut active = vec![true; segs.len()];
            let prefix = (cb + mat) as usize;
            let last_len = { let (ver, i, o) = *txs.last().unwrap(); i + o + (ver != 1) as usize };
            let start = segs.len() - rel as usize - last_len;
            for a in active.iter_mut().take(start + last_len).skip(start) { *a = false; }
            let _ = prefix;
            let (pl2, ld2) = block_occupancy(&segs, &active);
            let (pl3, ld3) = block_occupancy(&segs_for(cb, &txs[..txs.len() - 1], rel, mat), &[]);
            assert_eq!((pl2, ld2), (pl3, ld3), "active-mask path ≠ dropped-tx path: {name}");
        }
    }
}
