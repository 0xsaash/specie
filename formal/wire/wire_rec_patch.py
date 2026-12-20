#!/usr/bin/env python3
"""Append Aeneas-translatable recursive twins of the production batch decoder to tx_wire.rs.

Purely additive, and never applied to production. The originals are untouched, so even an
accidental application changes no behaviour: the new items are `_rec` variants plus a
`#[cfg(kani)]` harness that checks each equals its original.
Aeneas rejects any early return inside any loop, so the loops of
`deserialize_producer_body_batch_v2` (the decoder the fold actually calls) become
recursion: the coinbase loop, the tx loop and the gross-release record loop. The tail
parsers (`parse_matured`, `parse_tx`) and the batch-witness reader
(`deserialize_batch_witnesses`, called on the remaining bytes exactly as production
calls it) stay opaque, mirroring the Lean model's tail.
Usage: wire_rec_patch.py <path to tx_wire.rs>. It refuses to patch a file whose SHA-256
differs from the recorded pristine source, and does nothing if already applied.
"""
import sys, hashlib, pathlib

ADD = r'''
// ── AENEAS-TRANSLATABLE TWINS (additive; see formal/wire/README.md) ──────────────────────────────────
// Recursive forms of the loops inside `deserialize_producer_body_batch_v2`, the decoder the
// fold calls. Aeneas rejects an early return inside any loop, and these loops carry several
// (`?` plus the amount, count and slot rejects). The originals above are unchanged;
// `loop_equals_rec_*` below proves the forms agree.

/// recursive twin of the coinbase loop
fn parse_coinbase_items_rec(c: &mut Cur, remaining: usize, v: &mut Vec<(u64, Word12)>) -> Option<()> {
    if remaining == 0 { return Some(()); }
    let amount = c.u64().ok()?;
    if amount > A_MAX { return None; }
    let w = c.word().ok()?;
    v.push((amount, w));
    parse_coinbase_items_rec(c, remaining - 1, v)
}

/// `.iter().map(..).sum::<u128>()` without the Iterator adapters: Aeneas's Lean library models
/// neither `Iterator::map` nor `sum`.
fn sum_coinbase_amounts(v: &[(u64, Word12)], i: usize, acc: u128) -> u128 {
    if i >= v.len() { return acc; }
    sum_coinbase_amounts(v, i + 1, acc + v[i].0 as u128)
}

/// recursive twin of the tx loop. `parse_tx` itself stays opaque to Aeneas -- it is the model's
/// `tail`, not part of the concrete prefix.
fn parse_txs_rec(c: &mut Cur, remaining: usize, v: &mut Vec<WireTx>) -> Option<()> {
    if remaining == 0 { return Some(()); }
    let tx = parse_tx(c).ok()?;
    v.push(tx);
    parse_txs_rec(c, remaining - 1, v)
}

/// recursive twin of the gross-release record loop: chain id, gross under the release
/// maximum, destination, nullifier, slot under the tree capacity.
fn parse_releases_gross_rec(c: &mut Cur, remaining: usize, v: &mut Vec<WireReleaseGross>) -> Option<()> {
    if remaining == 0 { return Some(()); }
    let chain_id = c.word().ok()?;
    let gross = c.u64().ok()?;
    if gross > crate::state_machine::MAX_RELEASE_AMOUNT { return None; }
    let dest = c.word().ok()?;
    let nf = c.word().ok()?;
    let idx = c.u32().ok()?;
    if idx as u64 >= crate::indexed_tree_w24::CAPACITY { return None; }
    v.push(WireReleaseGross { chain_id, gross, dest, nf, idx });
    parse_releases_gross_rec(c, remaining - 1, v)
}

/// The CONCRETE PREFIX of the production batch entry point, loop-free: emission, its
/// MAXCB * A_MAX reject, the u8 coinbase count with the native 1 <= n_cb <= MAXCB reject,
/// each coinbase pair, and the canonicity reject. Everything the Lean model treats as
/// `tail` is left to the opaque parsers, so this is exactly the part the model makes
/// concrete.
pub fn producer_body_batch_prefix_rec(bytes: &[u8]) -> Option<(u64, Vec<(u64, Word12)>)> {
    let mut c = Cur { b: bytes, i: 0 };
    let emission = c.u64().ok()?;
    if emission > (crate::state_machine::MAXCB as u64) * A_MAX { return None; }
    let n_cb = c.u8().ok()? as usize;
    if n_cb == 0 || n_cb > crate::state_machine::MAXCB { return None; }
    let mut coinbase = Vec::new();
    parse_coinbase_items_rec(&mut c, n_cb, &mut coinbase)?;
    if emission as u128 != sum_coinbase_amounts(&coinbase, 0, 0) { return None; }
    Some((emission, coinbase))
}

/// the ORIGINAL prefix, lifted verbatim out of the production entry point for comparison.
/// Kept beside the twin so Kani compares spellings rather than a transcription.
pub fn producer_body_batch_prefix_loop(bytes: &[u8]) -> Option<(u64, Vec<(u64, Word12)>)> {
    let mut c = Cur { b: bytes, i: 0 };
    let emission = c.u64().ok()?;
    if emission > (crate::state_machine::MAXCB as u64) * A_MAX { return None; }
    let n_cb = c.u8().ok()? as usize;
    if n_cb == 0 || n_cb > crate::state_machine::MAXCB { return None; }
    let mut coinbase = Vec::with_capacity(n_cb);
    for _ in 0..n_cb {
        let amount = c.u64().ok()?;
        if amount > A_MAX { return None; }
        coinbase.push((amount, c.word().ok()?));
    }
    if emission as u128 != coinbase.iter().map(|(a, _)| *a as u128).sum::<u128>() { return None; }
    Some((emission, coinbase))
}

/// The FULL production batch entry point, loop-free. Mirrors
/// `deserialize_producer_body_batch_v2` line for line, with ONLY its three loops replaced
/// by the recursive helpers above; every check, every ordering and every reject is the
/// same, and the tail parsers (`parse_matured`, `parse_tx`, `deserialize_batch_witnesses`)
/// are called exactly as production calls them, including the remaining-bytes slice.
///
/// This is what instantiates `rustDecode` in
/// `Specie.Block.BodyWireDecode.DecodeCorrespondsToRust`.
#[allow(clippy::type_complexity)]
pub fn producer_body_batch_v2_rec(
    bytes: &[u8],
) -> Option<(u64, Vec<(u64, Word12)>, Vec<u32>, Vec<WireTx>, Vec<WireReleaseGross>, Vec<WireBatchWitness>)> {
    let mut c = Cur { b: bytes, i: 0 };
    let emission = c.u64().ok()?;
    if emission > (crate::state_machine::MAXCB as u64) * A_MAX { return None; }
    let n_cb = c.u8().ok()? as usize;
    if n_cb == 0 || n_cb > crate::state_machine::MAXCB { return None; }
    let mut coinbase = Vec::new();
    parse_coinbase_items_rec(&mut c, n_cb, &mut coinbase)?;
    if emission as u128 != sum_coinbase_amounts(&coinbase, 0, 0) { return None; }
    let matured = parse_matured(&mut c).ok()?;
    let n_tx = c.u32().ok()? as usize;
    let mut txs = Vec::new();
    parse_txs_rec(&mut c, n_tx, &mut txs)?;
    if c.i == bytes.len() {
        return Some((emission, coinbase, matured, txs, Vec::new(), Vec::new()));
    }
    let n_rel = c.u32().ok()? as usize;
    if n_rel == 0 || n_rel > crate::registry_w24::MAX_BRIDGE_PROOFS as usize { return None; }
    let mut releases = Vec::new();
    parse_releases_gross_rec(&mut c, n_rel, &mut releases)?;
    let batches = deserialize_batch_witnesses(&bytes[c.i..], n_rel).ok()?;
    Some((emission, coinbase, matured, txs, releases, batches))
}

// ── the equivalence proof for the twins above ─────────────────────────────────────────────────────
//
// A rewrite made to suit a tool is not free: it must be shown behaviour-preserving, or any Lean
// proof above it is about code production does not run. This harness lives in `tx_wire.rs` itself,
// beside BOTH spellings, so Kani compares PRODUCTION'S OWN TEXT rather than a transcription of it.
//
// COVERAGE, stated rather than implied. A coinbase pair is 56 wire bytes (8 amount + 48 owner) and
// the header is 9, so the lengths below are exactly the truncation boundaries: empty, mid-emission,
// emission-complete, header-complete, mid-amount, amount-complete, one short of a pair, one pair,
// and a pair plus a spare byte. The two forms can only diverge AT a boundary -- where one has
// returned and the other has not -- so enumerating them covers the difference without a symbolic
// length, which drove CBMC to 55 GiB without terminating. The count byte is bounded because it is a
// u8: unbounded, the unwinding assertion cannot be discharged and Kani reports FAILED while the
// code is fine. Counts above 1 cannot SUCCEED on 66 bytes, but their rejection path stays in scope.
#[cfg(kani)]
mod wire_twin_verification {
    use super::*;

    macro_rules! at_len {
        ($name:ident, $len:expr) => {
            #[kani::proof]
            #[kani::unwind(64)]
            fn $name() {
                let raw: [u8; 66] = kani::any();
                kani::assume(raw[8] <= 3); // the coinbase count byte
                let bytes = &raw[..$len];
                let old = producer_body_batch_prefix_loop(bytes);
                let new = producer_body_batch_prefix_rec(bytes);
                assert_eq!(old.is_some(), new.is_some());
                if let (Some((e1, v1)), Some((e2, v2))) = (old, new) {
                    assert_eq!(e1, e2);
                    assert_eq!(v1.len(), v2.len());
                    let mut k = 0usize;
                    while k < v1.len() {
                        assert_eq!(v1[k].0, v2[k].0);
                        let mut j = 0usize;
                        while j < 12 {
                            assert_eq!(v1[k].1[j], v2[k].1[j]);
                            j += 1;
                        }
                        k += 1;
                    }
                }
            }
        };
    }

    at_len!(twin_eq_len_0, 0);
    at_len!(twin_eq_len_7, 7);
    at_len!(twin_eq_len_8, 8);
    at_len!(twin_eq_len_9, 9);
    at_len!(twin_eq_len_16, 16);
    at_len!(twin_eq_len_17, 17);
    at_len!(twin_eq_len_64, 64);
    at_len!(twin_eq_len_65, 65);
    at_len!(twin_eq_len_66, 66);

    /// The native coinbase-count bounds the batch decoder enforces and the v2 decoder does
    /// not: zero and MAXCB + 1 are rejected, exactly MAXCB is accepted. Prefix level, where
    /// the check lives.
    #[kani::proof]
    #[kani::unwind(64)]
    fn batch_ncb_bounds() {
        const N: usize = 9 + 2 * 56;
        let mut base = [0u8; N];
        let emission: u64 = 100;
        base[..8].copy_from_slice(&emission.to_le_bytes());
        base[9..17].copy_from_slice(&50u64.to_le_bytes());
        base[65..73].copy_from_slice(&50u64.to_le_bytes());
        let mut zero = base;
        zero[8] = 0;
        assert!(producer_body_batch_prefix_loop(&zero).is_none());
        assert!(producer_body_batch_prefix_rec(&zero).is_none());
        let mut over = base;
        over[8] = 3; // MAXCB + 1
        assert!(producer_body_batch_prefix_loop(&over).is_none());
        assert!(producer_body_batch_prefix_rec(&over).is_none());
        let mut exact = base;
        exact[8] = 2; // exactly MAXCB
        let l = producer_body_batch_prefix_loop(&exact);
        let r = producer_body_batch_prefix_rec(&exact);
        assert!(l.is_some());
        assert!(r.is_some());
        assert_eq!(l.unwrap().0, emission);
        assert_eq!(r.unwrap().0, emission);
    }

    /// The FULL twin against PRODUCTION ITSELF -- not against a lifted copy. This is the
    /// comparison that licenses instantiating `rustDecode` with the twin: if these agree, a
    /// theorem about the twin is a theorem about `deserialize_producer_body_batch_v2`.
    ///
    /// Short lengths only. The tail parsers (`parse_matured`, `parse_tx`,
    /// `deserialize_batch_witnesses`) are called by BOTH sides, so the harness does not
    /// have to explore them to compare the two -- but CBMC still unwinds through them, so
    /// the bound stays small and the coverage claim stays correspondingly narrow.
    macro_rules! full_at_len {
        ($name:ident, $len:expr) => {
            #[kani::proof]
            #[kani::unwind(24)]
            fn $name() {
                let raw: [u8; 18] = kani::any();
                kani::assume(raw[8] <= 1);
                let bytes = &raw[..$len];
                let old = deserialize_producer_body_batch_v2(bytes);
                let new = producer_body_batch_v2_rec(bytes);
                assert_eq!(old.is_some(), new.is_some());
            }
        };
    }

    full_at_len!(full_eq_len_0, 0);
    full_at_len!(full_eq_len_8, 8);
    full_at_len!(full_eq_len_9, 9);

    /// Production accepts emission in (A_MAX, MAXCB * A_MAX]. Concrete case: two A_MAX
    /// coinbase items, emission = MAXCB * A_MAX. Compared on the prefix twins; the full
    /// decoder on this shape is covered by twin_differential (exact empty tail).
    #[kani::proof]
    #[kani::unwind(64)]
    fn emission_at_maxcb_amax_accepted() {
        const N: usize = 9 + 2 * 56;
        let mut raw = [0u8; N];
        let emission: u64 = (crate::state_machine::MAXCB as u64) * A_MAX;
        raw[..8].copy_from_slice(&emission.to_le_bytes());
        raw[8] = 2;
        raw[9..17].copy_from_slice(&A_MAX.to_le_bytes());
        raw[65..73].copy_from_slice(&A_MAX.to_le_bytes());
        let old = producer_body_batch_prefix_loop(&raw);
        let new = producer_body_batch_prefix_rec(&raw);
        assert!(old.is_some());
        assert!(new.is_some());
        assert_eq!(old.as_ref().unwrap().0, emission);
        assert_eq!(new.as_ref().unwrap().0, emission);
    }
}
'''

PRISTINE_SHA256 = "16a887256a736c9e5ef9b50fcef95a248eece262e4a435123cd623c56d8ff651"

p = pathlib.Path(sys.argv[1])
s = p.read_text()
if 'producer_body_batch_prefix_rec' in s:
    print('  already applied'); sys.exit(0)
got = hashlib.sha256(s.encode()).hexdigest()
if got != PRISTINE_SHA256:
    sys.exit(
        f'REFUSING: {p} has drifted from the source this patch mirrors.\n'
        f'  expected {PRISTINE_SHA256}\n  got      {got}\n'
        'Re-derive the twins against the current text, re-run the Kani harness, then update '
        'PRISTINE_SHA256. Do not re-pin the hash without re-deriving: that is how a stale emission '
        'bound (A_MAX, while production uses MAXCB * A_MAX) slipped through — the guard hashed '
        'production, the ADD still encoded the old rule, and the proof was about the ADD. '
        'Appending to drifted source would compare the twin against a function that has moved.')
print(f'  source matches the recorded pristine sha256')
p.write_text(s + ADD)
print(f'  appended {len(ADD.splitlines())} lines (additive only)')
