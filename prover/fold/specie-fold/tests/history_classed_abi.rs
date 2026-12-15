//! Production-path check of the history accumulator on a classed, bridge-active chain.
//!
//! Folds a chain with the production fold layout and checks:
//!   1. at every step the aggregate's history frontier equals the native frontier slot by slot, with
//!      count == height + 1, read through the C ABI's authenticated public-input path;
//!   2. receipts through `specie_verify_history_receipt` verify for every height a fixture can claim;
//!      height 0 is refused (rc 9): leaf 0 is the pinned genesis id, which no mined header hashes to;
//!   3. negatives return the documented codes: 7 (height out of range), 8 (bad path shape or limb),
//!      9 (wrong header or sibling), 1 (malformed input), and 4/5 from aggregate verification.
//! Runner only (full classed bake takes minutes); requires the `history` feature.
#![cfg(feature = "history")]
use p3_koala_bear::KoalaBear;
use specie_fold::abi::{specie_verify_history_receipt, verify_aggregate_authenticated_pis};
use specie_fold::canonicity::HIST_OFF_CLASSED;
use specie_fold::pipeline::{word_bytes12_kb, HP_NBITS};
use specie_fold::testkit::build_aggregate_kat_fixture_classed_depth;
use specie_prover::header::{target_from_nbits, Header, HEADER_LEN};
use specie_prover::history_w24::{leaf, prove, Frontier, MemStore, HIST_PEAKS};
use specie_prover::mmr::{add_work, work_from_target};
use specie_prover::poseidon2_w24::Consts24;

const REGTEST_RING_DEPTH: usize = 3;

#[test]
fn classed_bridge_active_chain_frontier_and_c_export_receipts() {
    let c24 = Consts24::frozen();
    let f = build_aggregate_kat_fixture_classed_depth(REGTEST_RING_DEPTH);
    let nblocks = f.height as usize;
    assert_eq!(f.headers.len(), nblocks + 1, "genesis + every block");
    assert_eq!(f.step_aggs.len(), nblocks);
    let ids: Vec<[u8; 32]> = f.headers.iter().map(|h| Header::deserialize(h).id()).collect();
    assert_ne!(
        ids[0], f.genesis_id,
        "a fixture cannot mine a header that hashes to the pinned genesis id; if this now holds, the \
         fixture gained a real genesis header and both this assertion and history_fold's height-0 \
         receipt should go back to being positives"
    );
    assert_eq!(f.genesis_id, specie_fold::network_pins::fixture_genesis_id());

    let per_block_work = work_from_target(&target_from_nbits(HP_NBITS).unwrap());
    let mut native = Frontier::genesis(&c24, &f.genesis_id);
    let anchor = native.root(&c24);
    let mut cum = [0u8; 32];
    for k in 0..nblocks {
        cum = add_work(&cum, &per_block_work);
        let height = k as u64 + 1;
        let pis = verify_aggregate_authenticated_pis(&f.vk_bytes, &f.headers[k + 1], height, &cum, &f.genesis_root, &f.genesis_id, &f.step_aggs[k])
            .unwrap_or_else(|rc| panic!("step {height} aggregate must verify through the ABI (rc {rc})"));
        native.append(&c24, &leaf(&c24, &ids[k + 1])).unwrap();
        let pi_anchor: [KoalaBear; 12] = core::array::from_fn(|i| pis[HIST_OFF_CLASSED + i]);
        assert_eq!(pi_anchor, anchor, "hist_anchor PI ≠ native root(F_1) at height {height}");
        let peaks: [[KoalaBear; 12]; HIST_PEAKS] = core::array::from_fn(|s| core::array::from_fn(|i| pis[HIST_OFF_CLASSED + 12 + s * 12 + i]));
        let got = Frontier::from_authenticated(peaks, height + 1).unwrap();
        assert_eq!(got.count, native.count, "count = height + 1 at height {height}");
        assert_eq!(got.peaks, native.peaks, "classed aggregate frontier ≠ native at height {height} (slot-by-slot)");
        assert_eq!(got.root(&c24), native.root(&c24));
        eprintln!("height {height}: classed frontier == native (count {})", got.count);
    }
    assert_eq!(cum, f.cum_work_be);
    assert!(native.occupied(0) && native.occupied(1) && !native.occupied(2));

    let mut store = MemStore::new();
    // Leaf 0 is the pinned genesis id, not the mined stand-in header's id; seeding otherwise
    // builds a different tree and every receipt would mismatch.
    store.push(&c24, leaf(&c24, &f.genesis_id));
    for id in &ids[1..] { store.push(&c24, leaf(&c24, id)); }
    let path_bytes = |p: &[[KoalaBear; 12]]| -> Vec<u8> { p.iter().flat_map(|w| word_bytes12_kb(w)).collect() };
    let call = |tip: &[u8; HEADER_LEN], height: u64, agg: &[u8], claim_h: u64, claim: *const u8, path: *const u8, path_len: usize, out: *mut u8| unsafe {
        specie_verify_history_receipt(
            f.vk_bytes.as_ptr(), f.vk_bytes.len(), tip.as_ptr(), height, f.cum_work_be.as_ptr(), f.genesis_root.as_ptr(), f.genesis_id.as_ptr(),
            agg.as_ptr(), agg.len(), claim_h, claim, path, path_len, out,
        )
    };
    let tip = &f.tip_header;
    let mut out = [0u8; 32];
    let mut paths = Vec::new();
    for h in 0..=nblocks as u64 {
        let p = prove(&store, h).unwrap();
        let pb = path_bytes(&p.path);
        let (pp, pl) = if pb.is_empty() { (core::ptr::null(), 0) } else { (pb.as_ptr(), p.path.len()) };
        out = [0u8; 32];
        let rc = call(tip, f.height, &f.agg, h, f.headers[h as usize].as_ptr(), pp, pl, out.as_mut_ptr());
        if h == 0 {
            assert_eq!(rc, 9, "the stand-in header's id is not leaf 0, so its receipt must be REFUSED (rc 9)");
        } else {
            assert_eq!(rc, 0, "receipt for height {h} (path len {pl}) must verify through the C export");
            assert_eq!(out, ids[h as usize], "out_id32 must be the claimed header's identifier (height {h})");
        }
        paths.push((p.path, pb));
    }
    assert_eq!(paths[nblocks].0.len(), 0, "the tip's receipt is the empty path");
    assert_eq!(paths[1].0.len(), 1);
    let (p1, pb1) = (&paths[1].0, &paths[1].1);
    let hdr = |h: usize| f.headers[h].as_ptr();

    assert_eq!(call(tip, f.height, &f.agg, nblocks as u64 + 1, hdr(nblocks), pb1.as_ptr(), 1, out.as_mut_ptr()), 7);
    assert_eq!(call(tip, f.height, &f.agg, 1 << 24, hdr(1), pb1.as_ptr(), 1, out.as_mut_ptr()), 7);
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(1), core::ptr::null(), 0, out.as_mut_ptr()), 8);
    let two = [pb1.as_slice(), pb1.as_slice()].concat();
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(1), two.as_ptr(), 2, out.as_mut_ptr()), 8);
    let mut nc = pb1.clone();
    nc[0..4].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(1), nc.as_ptr(), 1, out.as_mut_ptr()), 8, "non-canonical limb");
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(nblocks), pb1.as_ptr(), 1, out.as_mut_ptr()), 9, "recent header at an older claimed height");
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(0), pb1.as_ptr(), 1, out.as_mut_ptr()), 9);
    let mut flipped = pb1.clone();
    flipped[5] ^= 1;
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(1), flipped.as_ptr(), 1, out.as_mut_ptr()), 9, "wrong sibling");
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(1), pb1.as_ptr(), HIST_PEAKS + 1, out.as_mut_ptr()), 1);
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(1), pb1.as_ptr(), usize::MAX / 8, out.as_mut_ptr()), 1, "oversized path_len must not multiply");
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(1), core::ptr::null(), 1, out.as_mut_ptr()), 1);
    assert_eq!(call(tip, f.height, &f.agg, 1, hdr(1), pb1.as_ptr(), 1, core::ptr::null_mut()), 1);
    assert_eq!(call(tip, f.height, &f.agg, 1, core::ptr::null(), pb1.as_ptr(), 1, out.as_mut_ptr()), 1);
    let mut bad = f.agg.clone();
    bad[f.agg.len() / 2] ^= 1;
    assert_eq!(call(tip, f.height, &bad, 1, hdr(1), pb1.as_ptr(), 1, out.as_mut_ptr()), 4, "flipped aggregate byte");
    assert_eq!(call(tip, f.height + 1, &f.agg, 1, hdr(1), pb1.as_ptr(), 1, out.as_mut_ptr()), 5, "wrong tip height");
    let _ = p1;
    eprintln!("classed chain: {nblocks} steps frontier == native; {} receipts verified; 15 negatives rejected", nblocks + 1);
}
