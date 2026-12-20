// Differential test: the recursive twin `producer_body_batch_v2_rec` against the production
// decoder `deserialize_producer_body_batch_v2` -- the decoder the fold actually calls -- on
// whole block bodies.
//
// The Lean correspondence is proved about the twin, so it says something about production only if
// the two decode every input identically. The Kani harnesses in wire_rec_patch.py cover inputs of
// at most 66 bytes. This test covers full bodies: the conformance KAT bodies, bodies built with the
// crate's serializers (every coinbase count up to MAXCB + 1, emission at the A_MAX and MAXCB * A_MAX
// boundaries, matured entries, every worked-example transaction, gross releases with batch
// witnesses), then truncations, byte flips and field rewrites of each, then random bytes. For
// every input it requires identical output, the whole 6-tuple, not only the same accept/reject.
//
// Never compiled into production. formal/wire/twin_differential.sh appends it, with the twin, to a
// throwaway copy of tx_wire.rs and runs it there.

use super::*;

/// Deterministic generator, so a failure reproduces from the printed case.
struct Mix(u64);
impl Mix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize { (self.next() % n.max(1) as u64) as usize }
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// Bodies from the conformance KATs (body_hex in parse_boundary_kats, serialized_hex in
/// producer_body_kats). The folder is TWIN_DIFF_CONFORMANCE, else ../../conformance from the crate.
fn kat_bodies() -> Vec<(String, Vec<u8>)> {
    let dir = std::env::var("TWIN_DIFF_CONFORMANCE")
        .unwrap_or_else(|_| format!("{}/../../conformance", env!("CARGO_MANIFEST_DIR")));
    let mut out = Vec::new();
    for (file, field) in [("parse_boundary_kats.json", "body_hex"), ("producer_body_kats.json", "serialized_hex")] {
        let path = format!("{dir}/{file}");
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
        let v: serde_json::Value = serde_json::from_str(&text).unwrap();
        let vectors = v["vectors"].as_array().unwrap_or_else(|| panic!("{path}: no vectors"));
        for x in vectors {
            let hex = x[field].as_str().unwrap_or_else(|| panic!("{path}: a vector has no {field}"));
            out.push((format!("kat:{}", x["name"].as_str().unwrap_or("?")), unhex(hex)));
        }
    }
    out
}

fn release(k: u8) -> WireReleaseGross {
    WireReleaseGross { chain_id: wd(10 + k), gross: 1_000 + k as u64, dest: wd(20 + k), nf: wd(30 + k), idx: 5 + k as u32 }
}

fn witness(k: u8) -> WireBatchWitness {
    WireBatchWitness { b_cnt: 1, proof_bytes: vec![7 ^ k; 40 + k as usize], vk_bytes: vec![9 ^ k; 20], param_words: [wd(40 + k); 5] }
}

/// The 9-byte header plus `n` coinbase pairs, with the emission written explicitly, so bodies the
/// serializer would refuse (count zero or above MAXCB, a wrong emission) are still produced.
fn raw_prefix(emission: u64, cb: &[(u64, Word12)]) -> Vec<u8> {
    let mut o = emission.to_le_bytes().to_vec();
    o.push(cb.len() as u8);
    for (a, w) in cb {
        o.extend_from_slice(&a.to_le_bytes());
        o.extend_from_slice(&word_to_bytes_12(w));
    }
    o
}

fn built_bodies() -> Vec<(String, Vec<u8>)> {
    let maxcb = crate::state_machine::MAXCB;
    let txs = [
        ("wex", worked_example()),
        ("wex5x3", worked_example_5in3out()),
        ("wex32x32", worked_example_32in32out()),
        ("lock", worked_example_bridge_lock()),
        ("register", worked_example_bridge_register()),
    ];
    let mut out = Vec::new();
    let amounts = [0u64, 1, A_MAX / 2, A_MAX - 1, A_MAX];
    // Coinbase sections: every count 0..=MAXCB+1 over the boundary amounts, so the coinbase total
    // ranges across A_MAX and up to MAXCB * A_MAX. Count 0 and MAXCB+1 exercise the batch
    // decoder's native 1 <= n_cb <= MAXCB reject.
    let mut cbs: Vec<Vec<(u64, Word12)>> = vec![vec![]];
    for n in 1..=maxcb + 1 {
        for (i, a) in amounts.iter().enumerate() {
            for b in amounts.iter() {
                let mut v = vec![(*a, wd(1 + i as u8))];
                for k in 1..n { v.push((*b, wd(50 + k as u8))); }
                cbs.push(v);
            }
        }
    }
    for (ci, cb) in cbs.iter().enumerate() {
        let sum: u128 = cb.iter().map(|(a, _)| *a as u128).sum();
        // Emission equal to the sum, one off either way, and the raw caps.
        for e in [sum, sum + 1, sum.saturating_sub(1), A_MAX as u128, A_MAX as u128 + 1,
                  maxcb as u128 * A_MAX as u128, maxcb as u128 * A_MAX as u128 + 1] {
            if e > u64::MAX as u128 { continue; }
            let mut b = raw_prefix(e as u64, cb);
            b.extend_from_slice(&0u32.to_le_bytes()); // matured
            b.extend_from_slice(&0u32.to_le_bytes()); // txs
            out.push((format!("cb{ci}:e{e}"), b));
        }
    }
    // Full bodies through the production serializers: the batch tail is the gross-release
    // section followed by the batch-witness section.
    let cb_ok = vec![(A_MAX, wd(1)), (A_MAX, wd(2))];
    let cb_one = vec![(50_000_000u64, wd(3))];
    for (cname, cb) in [("cb_max", &cb_ok), ("cb_one", &cb_one), ("cb_none", &vec![])] {
        for matured in [vec![], vec![7u32], vec![7u32, 9]] {
            for (tn, tx) in txs.iter() {
                let one = std::slice::from_ref(tx);
                let prefix = serialize_producer_body_v2(cb, &matured, one);
                out.push((format!("{cname}:m{}:{tn}", matured.len()), prefix.clone()));
                let mut b = prefix.clone();
                b.extend_from_slice(&serialize_releases_gross(&[release(0)]));
                b.extend_from_slice(&serialize_batch_witnesses(&[witness(0)]));
                out.push((format!("{cname}:m{}:{tn}:rel", matured.len()), b));
                // Two releases covered by one two-count batch witness.
                let mut b = prefix.clone();
                b.extend_from_slice(&serialize_releases_gross(&[release(0), release(1)]));
                let mut w2 = witness(2);
                w2.b_cnt = 2;
                b.extend_from_slice(&serialize_batch_witnesses(&[w2]));
                out.push((format!("{cname}:m{}:{tn}:rel2", matured.len()), b));
                // Releases whose witness count does not add up (covered != n_rel) and an empty
                // witness section against a nonzero release count.
                let mut b = prefix;
                b.extend_from_slice(&serialize_releases_gross(&[release(1)]));
                let mut w = witness(1);
                w.b_cnt = 2;
                b.extend_from_slice(&serialize_batch_witnesses(&[w]));
                out.push((format!("{cname}:m{}:{tn}:rel_bad", matured.len()), b));
            }
            let all: Vec<WireTx> = txs.iter().map(|(_, t)| t.clone()).collect();
            out.push((format!("{cname}:m{}:alltx", matured.len()), serialize_producer_body_v2(cb, &matured, &all)));
        }
    }
    out
}

/// Truncations, byte flips and field rewrites of one seed body.
fn mutants(name: &str, body: &[u8], rng: &mut Mix, out: &mut Vec<(String, Vec<u8>)>) {
    let n = body.len();
    // Every truncation of a short body; for a long one, the first 256 lengths, the last 256, and a
    // random sample between.
    let mut cuts: Vec<usize> = if n <= 2048 { (0..n).collect() } else {
        let mut v: Vec<usize> = (0..256).chain(n - 256..n).collect();
        for _ in 0..256 { v.push(rng.below(n)); }
        v
    };
    cuts.dedup();
    for c in cuts { out.push((format!("{name}:cut{c}"), body[..c].to_vec())); }
    // One appended byte, and one appended zero u32 (an empty trailing section).
    let mut b = body.to_vec(); b.push(0); out.push((format!("{name}:+1"), b));
    let mut b = body.to_vec(); b.extend_from_slice(&[0, 0, 0, 0]); out.push((format!("{name}:+u32"), b));
    // Byte flips, at every position of a short body, sampled for a long one.
    let flips = if n <= 512 { n } else { 512 };
    for k in 0..flips {
        let p = if n <= 512 { k } else { rng.below(n) };
        let mut b = body.to_vec();
        b[p] ^= 1 << rng.below(8);
        out.push((format!("{name}:flip{p}"), b));
    }
    // The header fields: emission and the coinbase count byte.
    if n >= 9 {
        for e in [0u64, A_MAX, A_MAX + 1, 2 * A_MAX, 2 * A_MAX + 1, u64::MAX, rng.next()] {
            let mut b = body.to_vec();
            b[..8].copy_from_slice(&e.to_le_bytes());
            out.push((format!("{name}:emit{e}"), b));
        }
        for c in [0u8, 1, 2, 3, 255] {
            let mut b = body.to_vec(); b[8] = c;
            out.push((format!("{name}:ncb{c}"), b));
        }
    }
}

#[test]
fn twin_differential() {
    let mut rng = Mix(0x5EED_7719_D1FF);
    let kats = kat_bodies();
    let built = built_bodies();
    let n_kat = kats.len();
    let n_built = built.len();
    let mut cases: Vec<(String, Vec<u8>)> = Vec::new();
    for (name, body) in kats.iter().chain(built.iter()) {
        cases.push((name.clone(), body.clone()));
        mutants(name, body, &mut rng, &mut cases);
    }
    // Random bytes, short and long, plus random tails after a valid header.
    for i in 0..20_000 {
        let len = if i % 10 == 0 { rng.below(4096) } else { rng.below(160) };
        let b: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        cases.push((format!("rand{i}"), b));
    }
    for i in 0..5_000 {
        let mut b = raw_prefix(50_000_000, &[(50_000_000, wd(3))]);
        let len = rng.below(600);
        b.extend((0..len).map(|_| rng.next() as u8));
        cases.push((format!("randtail{i}"), b));
    }

    let (mut both_accept, mut both_reject) = (0usize, 0usize);
    let mut diffs: Vec<String> = Vec::new();
    for (name, body) in &cases {
        let prod = deserialize_producer_body_batch_v2(body);
        let twin = producer_body_batch_v2_rec(body);
        match (&prod, &twin) {
            (Some(_), Some(_)) if prod == twin => both_accept += 1,
            (None, None) => both_reject += 1,
            _ => {
                let what = match (&prod, &twin) {
                    (Some(_), None) => "production ACCEPTS, twin rejects".to_string(),
                    (None, Some(_)) => "twin ACCEPTS, production rejects".to_string(),
                    _ => "both accept with DIFFERENT output".to_string(),
                };
                let emission = if body.len() >= 8 { u64::from_le_bytes(body[..8].try_into().unwrap()) } else { 0 };
                diffs.push(format!("{name} ({} bytes, emission {emission}): {what}", body.len()));
            }
        }
    }
    println!("twin differential: {} cases ({n_kat} KAT bodies, {n_built} built bodies, their mutants, \
              25000 random); both accept with identical output {both_accept}, both reject {both_reject}, \
              DIFFER {}", cases.len(), diffs.len());
    for d in diffs.iter().take(20) { println!("  DIFF {d}"); }
    if diffs.len() > 20 { println!("  ... {} more", diffs.len() - 20); }
    // Not vacuous: real bodies must be accepted, and the corpus must exercise the reject paths.
    // The batch decoder rejects n_cb = 0 and n_cb > MAXCB, so acceptance is concentrated in the
    // one- and two-coinbase bodies.
    assert!(both_accept >= n_built / 4 + 100, "too few accepted bodies ({both_accept}): the corpus is not exercising acceptance");
    assert!(both_reject >= 10_000, "too few rejected bodies ({both_reject})");
    assert!(diffs.is_empty(), "the twin and production decode {} input(s) differently", diffs.len());
}
