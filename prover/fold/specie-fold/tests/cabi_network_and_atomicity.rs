//! Test: the C boundary's contracts for the fold prover handle.
//!
//! 1. Network selection: the caller names the network (first constructor argument, decoded fail-
//!    closed), and every designated network must reach the prover.
//! 2. Failure atomicity: a refused prove (e.g. malformed previous aggregate) leaves the handle usable
//!    and the tip unchanged.
//! 3. Buffer sizing: a too-small output buffer (rc 6) keeps the aggregate, retrievable with
//!    specie_fold_take_last_aggregate, and the next block folds onto it.
//! 4. Shape before index: a previous aggregate with too few public inputs is rejected as input.
//!
//! A non-null handle only means the circuit baked; the suite also checks that a produced aggregate
//! verifies. Mutation rows for the ordering defects are in ci/mutants_fold_release.py. Dev FRI. Run
//! with --release.

use specie_fold::abi::{
    specie_fold_prove, specie_fold_prover_free, specie_fold_prover_new,
    specie_fold_prover_new_with_ring_depth, specie_fold_take_last_aggregate, specie_verify_aggregate,
};
use specie_fold::prove::FoldProver;
use specie_fold::*;
use specie_prover::header::HEADER_LEN;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Word12;
use specie_prover::signing_domain::Network;
use specie_prover::tx_wire;

const RING_DEPTH: usize = 3;
const CLASS: u64 = 128;

fn regtest_fixture() -> std::sync::MutexGuard<'static, FoldProver> {
    static PROVER: std::sync::OnceLock<std::sync::Mutex<FoldProver>> = std::sync::OnceLock::new();
    let mut prover = PROVER.get_or_init(|| {
        let started = std::time::Instant::now();
        let p = specie_fold_prover_new_with_ring_depth(
            Network::Regtest.network_id(), 1, RING_DEPTH as u32,
        );
        assert!(!p.is_null(), "the regtest handle must build");
        // SAFETY: transfer the newly allocated handle's sole ownership to the fixture.
        let prover = unsafe { *Box::from_raw(p) };
        eprintln!("cabi fixture: constructed Regtest prover in {:.2}s", started.elapsed().as_secs_f64());
        std::sync::Mutex::new(prover)
    }).lock().expect("a previous contract test failed while holding the fixture");
    assert_handle_network(&prover, Network::Regtest);
    assert_eq!(prover.ring_depth(), RING_DEPTH as u32);
    prover.reset_to_empty_genesis();
    assert_eq!(prover.height(), 0);
    assert!(!prover.is_poisoned());
    let mut byte = 0u8;
    let mut len = 1usize;
    // SAFETY: the lock is held and both output arguments point to valid local storage.
    assert_eq!(unsafe { specie_fold_take_last_aggregate(&mut *prover, &mut byte, &mut len) }, 1);
    assert_eq!(len, 0);
    prover
}

#[test]
fn an_undesignated_network_id_is_refused_by_both_constructors() {
    for bad in [0u32, 4, 5, 99, u32::MAX] {
        let h = specie_fold_prover_new(bad, 1);
        if !h.is_null() {
            eprintln!(
                "MUTATION-KILL-EVIDENCE: specie_fold_prover_new(network_id = {bad}) was ACCEPTED — an \
                 undesignated id must not resolve to a chain, and a silent default makes every handle \
                 attest under the default network's signing domain"
            );
        }
        assert!(h.is_null(), "specie_fold_prover_new: network_id {bad} must be REFUSED, never defaulted");

        let h = specie_fold_prover_new_with_ring_depth(bad, 1, RING_DEPTH as u32);
        if !h.is_null() {
            eprintln!(
                "MUTATION-KILL-EVIDENCE: specie_fold_prover_new_with_ring_depth(network_id = {bad}) was \
                 ACCEPTED — the ring-depth constructor defaults the network instead of refusing it"
            );
        }
        assert!(h.is_null(), "with_ring_depth: network_id {bad} must be REFUSED, never defaulted");
    }
    for n in Network::ALL {
        assert!(
            Network::from_id(n.network_id()).is_some(),
            "{n:?} must decode — the constructors' gate is exactly this decoder"
        );
    }
}

#[test]
fn every_designated_network_reaches_the_prover_through_the_abi() {
    for n in Network::ALL {
        if n == Network::Regtest {
            let prover = regtest_fixture();
            assert_handle_network(&prover, n);
        } else {
            let p = specie_fold_prover_new_with_ring_depth(n.network_id(), 1, RING_DEPTH as u32);
            assert!(!p.is_null(), "{n:?} is designated and must build");
            // SAFETY: exclusive owner of the just-created handle.
            assert_handle_network(unsafe { &*p }, n);
            unsafe { specie_fold_prover_free(p) };
        }
    }
    eprintln!("every designated network round-trips through the C constructor ✓");
}

fn assert_handle_network(prover: &FoldProver, expected: Network) {
    let got = prover.network();
    if got != expected {
        eprintln!(
            "MUTATION-KILL-EVIDENCE: a handle built with network_id {} reports {got:?} — the argument \
             was parsed and DROPPED, so every handle attests under one network's signing domain \
             regardless of what the caller asked for",
            expected.network_id()
        );
    }
    assert_eq!(got, expected, "the constructor's network_id must reach the prover");
    assert_eq!(prover.ring_depth(), RING_DEPTH as u32);
}

fn base_step_inputs(prover: &mut FoldProver) -> ([u8; HEADER_LEN], Vec<u8>, [u8; 48], [u8; 32]) {
    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let cb_owner: Word12 = { let mut w = [F::new(0); 12]; w[0] = F::new(1); w };
    let body = tx_wire::serialize_producer_body(&[(50_000_000u64, cb_owner)], &[]);

    let mut dummy = [0u8; HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8]
        .copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());
    let (dry_wrap, _) =
        specie_fold::testkit::build_block_or_explain(prover, &dummy, &body, CLASS as usize, "dry-run block");
    let execroot = word_bytes12_kb(&dry_wrap.public_inputs[42..54]);
    let (r_new, q_new) = (prover.tree_root(), prover.ring_root());
    prover.reset_to_empty_genesis();
    let hdr = mine_canonicity_header_ring(
        genesis_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new), execroot, 0,
    )
    .serialize();
    (hdr, body, word_bytes12_kb(&genesis_root), genesis_id)
}

#[test]
fn a_malformed_prev_aggregate_leaves_a_usable_handle_on_an_unchanged_tip() {
    let mut fixture = regtest_fixture();
    let p: *mut FoldProver = &mut *fixture;
    // SAFETY: the fixture lock gives this test exclusive access to the handle.
    let prover: &mut FoldProver = unsafe { &mut *p };
    let (hdr, body, groot, gid) = base_step_inputs(prover);

    let (h0, r0, q0) = (prover.height(), prover.tree_root(), prover.ring_root());
    assert_eq!(h0, 0, "the reset handle sits at genesis");

    let mut out = vec![0u8; 512 * 1024];
    let call = |prev: &[u8], out: &mut [u8], outlen: &mut usize| -> i32 {
        unsafe {
            specie_fold_prove(
                p,
                if prev.is_empty() { std::ptr::null() } else { prev.as_ptr() },
                prev.len(),
                hdr.as_ptr(),
                body.as_ptr(),
                body.len(),
                CLASS,
                groot.as_ptr(),
                gid.as_ptr(),
                out.as_mut_ptr(),
                outlen,
            )
        }
    };

    for (what, prev) in [
        ("64 bytes of 0xA5", vec![0xA5u8; 64]),
        ("an empty SAGG body", vec![0u8; 8]),
        ("one byte", vec![0x01u8]),
    ] {
        let mut outlen = out.len();
        let rc = call(&prev, &mut out, &mut outlen);
        assert_eq!(rc, 2, "a malformed prev aggregate ({what}) is malformed INPUT ⇒ rc 2 (got {rc})");
        assert_ne!(rc, 4, "{what}: rc 4 is the halt class — a caller blob must never reach it");
        assert_ne!(rc, 7, "{what}: a malformed input must not poison the handle");

        let (h1, r1, q1) = (prover.height(), prover.tree_root(), prover.ring_root());
        if (h1, r1, q1) != (h0, r0, q0) {
            eprintln!(
                "MUTATION-KILL-EVIDENCE: rc 2 was returned on an ADVANCED tip — height {h0} -> {h1}, \
                 root/ring moved: {} / {} — the node is told its input was rejected while the prover sits \
                 a block ahead of it, which is the desync this ordering exists to prevent",
                r1 != r0, q1 != q0
            );
        }
        assert_eq!((h1, r1, q1), (h0, r0, q0), "{what}: rc 2 must leave the held state IDENTICAL");
        assert!(!prover.is_poisoned(), "{what}: a refusal that changed nothing must NOT poison");
    }

    let mut outlen = out.len();
    let rc = call(&[], &mut out, &mut outlen);
    assert_eq!(
        rc, 0,
        "the honest base step must prove on the handle the refusals left behind (got {rc}: rc 5 = the \
         entry weld now disagrees with genesis ⇒ the tip DID move; rc 7 = a refusal poisoned it)"
    );
    assert_eq!(prover.height(), h0 + 1, "the successful step is the one that advances the tip");
    let honest_agg = out[..outlen].to_vec();

    // A decoded envelope whose public-input vector is shorter than AGG_MIN_PIS. The three
    // garbage blobs above fail in decode_aggregate; this one must pass decode and then hit
    // the count check, or that check is unreachable through the C ABI.
    // Uses the stateful FoldProver handle; port this fixture when that path is retired.
    prover.reset_to_empty_genesis();
    assert_eq!(prover.height(), 0, "the handle is back at genesis for the short-PI fixture");
    let short = decoded_short_prev(prover, &honest_agg);
    match short {
        Some((prev, n)) => {
            eprintln!(
                "short-PI fixture: decoded envelope with {n} public inputs (below {})",
                specie_fold::fold_core::AGG_MIN_PIS
            );
            let mut outlen = out.len();
            let rc = call(&prev, &mut out, &mut outlen);
            if rc != 2 {
                eprintln!(
                    "MUTATION-KILL-EVIDENCE: a decoded prev with {n} public inputs (below {}) returned \
                     rc {rc} — the count check must refuse it as malformed INPUT before any indexed read",
                    specie_fold::fold_core::AGG_MIN_PIS
                );
            }
            if prover.is_poisoned() {
                eprintln!(
                    "MUTATION-KILL-EVIDENCE: a decoded short public-input vector poisoned the handle \
                     (rc {rc}) — without the count check an indexed read panics into rc 4"
                );
            }
            let (h1, r1, q1) = (prover.height(), prover.tree_root(), prover.ring_root());
            if (h1, r1, q1) != (h0, r0, q0) {
                eprintln!(
                    "MUTATION-KILL-EVIDENCE: a decoded short public-input vector advanced the tip \
                     (height {h0} -> {h1})"
                );
            }
            assert_eq!(rc, 2, "decoded but short public inputs are malformed INPUT ⇒ rc 2 (got {rc})");
            assert_eq!((h1, r1, q1), (h0, r0, q0), "short-PI prev must leave the held state IDENTICAL");
            assert!(!prover.is_poisoned(), "short-PI prev must NOT poison");
        }
        None => panic!(
            "no SAGG envelope decoded against this handle with public_inputs.len() < AGG_MIN_PIS — \
             the count check is unreachable through the C ABI on this circuit"
        ),
    }

    let mut outlen = out.len();
    let rc = call(&[], &mut out, &mut outlen);
    assert_eq!(
        rc, 0,
        "the honest base step must prove on the handle the short-PI refusal left behind (got {rc})"
    );
    assert_eq!(prover.height(), h0 + 1, "the successful step is the one that advances the tip");
}

/// Rewrites a valid aggregate so it still decodes but carries fewer than AGG_MIN_PIS public inputs.
fn decoded_short_prev(prover: &FoldProver, honest: &[u8]) -> Option<(Vec<u8>, usize)> {
    let full = prover.decode_aggregate(honest).ok()?;
    for keep in 0..specie_fold::fold_core::AGG_MIN_PIS {
        let mut p = full.clone();
        p.public_inputs.truncate(keep);
        let bytes = specie_fold::encode_aggregate(&p);
        if let Ok(d) = prover.decode_aggregate(&bytes) {
            if d.public_inputs.len() < specie_fold::fold_core::AGG_MIN_PIS {
                return Some((bytes, d.public_inputs.len()));
            }
        }
    }
    None
}

#[test]
fn a_too_small_output_buffer_holds_the_aggregate_instead_of_losing_it() {
    let mut fixture = regtest_fixture();
    let p: *mut FoldProver = &mut *fixture;
    // SAFETY: the fixture lock gives this test exclusive access to the handle.
    let prover: &mut FoldProver = unsafe { &mut *p };
    let (hdr, body, groot, gid) = base_step_inputs(prover);
    let h0 = prover.height();

    let mut tiny = [0u8; 1];
    let mut need = tiny.len();
    let rc = unsafe {
        specie_fold_prove(
            p, std::ptr::null(), 0, hdr.as_ptr(), body.as_ptr(), body.len(), CLASS,
            groot.as_ptr(), gid.as_ptr(), tiny.as_mut_ptr(), &mut need,
        )
    };
    assert_eq!(rc, 6, "a 1-byte output buffer must report rc 6, not fail the prove (got {rc})");
    assert!(need > 1, "rc 6 must report the REQUIRED length, got {need}");
    assert_eq!(
        prover.height(), h0 + 1,
        "rc 6 lands AFTER the block proved — if the tip did not advance this test is exercising an early \
         refusal and says nothing about holding a completed aggregate"
    );
    assert!(
        !prover.is_poisoned(),
        "rc 6 is the caller's own buffer sizing, not a fault: the handle must stay usable"
    );

    let mut small = vec![0u8; need - 1];
    let mut n = small.len();
    let rc = unsafe { specie_fold_take_last_aggregate(p, small.as_mut_ptr(), &mut n) };
    if rc == 1 {
        eprintln!("MUTATION-KILL-EVIDENCE: the tip advanced but the completed aggregate was lost");
    }
    assert_eq!(rc, 6, "a short take must report rc 6, not lose the bytes (got {rc})");
    assert_eq!(n, need, "the short take must report the same required length");

    let mut agg = vec![0u8; need];
    let mut n = agg.len();
    let rc = unsafe { specie_fold_take_last_aggregate(p, agg.as_mut_ptr(), &mut n) };
    assert_eq!(rc, 0, "the right-sized take must deliver the held aggregate (got {rc})");
    assert_eq!(n, need, "the delivered length must be the one rc 6 reported");
    agg.truncate(n);
    assert!(agg.iter().any(|&b| b != 0), "the delivered bytes must not be the zero-filled buffer");

    let mut n2 = agg.len();
    let rc = unsafe { specie_fold_take_last_aggregate(p, vec![0u8; n2].as_mut_ptr(), &mut n2) };
    assert_eq!(rc, 1, "a second take must report nothing held — the bytes are delivered once (got {rc})");

    let vk = prover.vk_bytes();
    let cum_work_be = {
        use specie_prover::header::target_from_nbits;
        use specie_prover::mmr::{add_work, work_from_target};
        let n_bits = specie_prover::header::Header::deserialize(&hdr).n_bits;
        add_work(&[0u8; 32], &work_from_target(&target_from_nbits(n_bits).expect("canonical nBits")))
    };
    let rc = unsafe {
        specie_verify_aggregate(
            vk.as_ptr(), vk.len(), hdr.as_ptr(), 1, cum_work_be.as_ptr(),
            groot.as_ptr(), gid.as_ptr(), agg.as_ptr(), agg.len(),
        )
    };
    assert_eq!(
        rc, 0,
        "the recovered aggregate must VERIFY against this handle's own VK (got {rc}) — a non-null handle \
         means the circuit BAKED, and this is what makes it a prover"
    );

    eprintln!("rc 6 held the aggregate, one take delivered it, and it verifies against the handle's VK ✓");
}

#[test]
fn the_stateless_fold_builds_under_its_own_network_domain() {
    use specie_prover::header::{off, HEADER_LEN as HL};
    use specie_prover::state_machine::BASE_FEE_GENESIS;

    let net = Network::Regtest;
    let hostile = Network::ALL.into_iter().find(|n| *n != net).expect("a second designated network");
    assert_ne!(hostile, net, "the ambient domain must name a DIFFERENT network to be hostile at all");
    // Build the reference block and fold it in the handle's domain at its first height.
    // The second call overrides this domain while reusing the same block and bundle.
    let _reference_domain = TraceDomainGuard::set(net, 1);

    let mut fixture = regtest_fixture();
    let p: *mut FoldProver = &mut *fixture;
    // SAFETY: the fixture lock gives this test exclusive access to the handle.
    let prover: &mut FoldProver = unsafe { &mut *p };

    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let cb_owner: Word12 = { let mut w = [F::new(0); 12]; w[0] = F::new(1); w };
    let body = tx_wire::serialize_producer_body(&[(50_000_000u64, cb_owner)], &[]);
    let body = prover.place_body(&body, CLASS as usize).expect("reference placement");
    let bundle = prover.derive_bundle_from_body(&body, 1, CLASS as usize).expect("derive the bundle");

    let mut dummy = [0u8; HL];
    dummy[off::BASE_FEE..off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    let (wrap, _ring) =
        specie_fold::testkit::build_block_or_explain(prover, &dummy, &body, CLASS as usize, "dry-run block");
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let hdr = mine_canonicity_header_ring(
        genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1),
        word_bytes12_kb(&wrap.public_inputs[42..54]), 0,
    )
    .serialize();
    prover.reset_to_genesis_with(&[]);
    let _ = genesis_root;

    let clean = prover
        .fold_stateless(None, &hdr, &body, &bundle, CLASS as usize)
        .expect("the stateless base step must fold");
    prover.reset_to_genesis_with(&[]);

    let under_hostile = {
        let _hostile = specie_fold::TraceDomainGuard::set(hostile, 999_999);
        prover.fold_stateless(None, &hdr, &body, &bundle, CLASS as usize)
    };
    let under_hostile = match under_hostile {
        Ok(v) => v,
        Err(e) => {
            eprintln!(
                "MUTATION-KILL-EVIDENCE: with a {hostile:?} ambient domain set around the call, the \
                 stateless fold REFUSED ({e:?}) — it inherited the caller's domain instead of taking the \
                 handle's {net:?}, so the trace it builds depends on whatever the thread-local held"
            );
            panic!("the stateless fold must not inherit an ambient signing domain");
        }
    };

    if under_hostile.public_inputs != clean.public_inputs {
        eprintln!(
            "MUTATION-KILL-EVIDENCE: the aggregate's public inputs DIFFER between the clean and the \
             {hostile:?}-ambient fold of the same block — the entry built its trace under the caller's \
             domain, so its attested digests are for a network this chain never authorized"
        );
    }
    assert_eq!(
        under_hostile.public_inputs, clean.public_inputs,
        "the stateless fold must establish its own signing context from the handle's network, so a hostile \
         ambient domain changes NOTHING about the aggregate it produces"
    );

    eprintln!("the stateless fold is immune to a {hostile:?} ambient domain ✓");
}
