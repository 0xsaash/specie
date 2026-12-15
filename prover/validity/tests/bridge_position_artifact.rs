//! Checks with real proofs that the baked key rejects a bridge transaction followed by an
//! ordinary one.
//!
//! rule:bridgeposition (position half): version-2 locks and version-3 registrations occupy a
//! trailing suffix of the transaction list; an ordinary transaction after a bridge tx is rejected.
//! A producer refusing to build such a block proves nothing about the verifier, so the test hands
//! build_trace_* a segment list it constructs directly and never consults a builder.
//! Outcomes are kept apart: WitnessGenAbort, ProverAbort, ProofRejected (the only one that shows
//! the key enforces the rule) and Verified. Matched pairs use identical preprocessed tables, so
//! both members are offered to one key. Requires --release: debug prove panics hide ProofRejected.

use std::sync::{Arc, Mutex};

use p3_air::BaseAir;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;
use p3_uni_stark::{check_constraints, prove, verify};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::bridge_register::REGISTRATION_FEE;
use specie_prover::config::{make_config_production, PROD_LOG_BLOWUP, PROD_NUM_QUERIES, PROD_POW_BITS};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS};

const DEPTH: usize = 30;
const EMISSION: u64 = 50;

fn w(seed: u32) -> Word12 {
    core::array::from_fn(|i| F::new(seed.wrapping_mul(2_654_435_761).wrapping_add(i as u32)))
}

fn op_tag(o: &Op) -> String {
    match o {
        Op::CoinbaseInsert => "cb".to_string(),
        Op::InputDelete => "del".to_string(),
        Op::InputDeleteLock => "del_lock".to_string(),
        Op::OutputInsert => "out".to_string(),
        Op::BridgeLock => "bridge_lock".to_string(),
        Op::BridgeRegister => "bridge_register".to_string(),
        Op::BridgeRelease(nf, gross) => format!("bridge_release{nf:?}:{gross}"),
        Op::MaturedCoinbaseInsert => "matured_cb".to_string(),
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Outcome {
    WitnessGenAbort,
    ProverAbort,
    ProofRejected,
    Verified,
}

fn preprocessed_of(air: &BlockAir) -> Vec<F> {
    let t = BaseAir::<F>::preprocessed_trace(air).expect("block AIR has a preprocessed trace");
    assert!(t.width() > 0 && t.height() > 0, "preprocessed table must be non-degenerate");
    t.values
}

struct Assembled {
    air: BlockAir,
    pis: Vec<F>,
    pre: Vec<F>,
    trace: Option<RowMajorMatrix<F>>,
}

fn assemble(segs: &[Seg], txfe: &[(u64, u64)]) -> Assembled {
    let c = Consts24::frozen();
    let seeds = block::block_tx_dig_seeds(&c, segs, txfe);
    let msgs: Vec<Word12> = seeds.iter().map(|s| tx_message(&c, s)).collect();
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockAir {
        c: c.clone(),
        depth: DEPTH,
        segs: segs.len(),
        ops,
        economics: true,
        derive_emission: false,
        height: 0,
    };
    let pre = preprocessed_of(&air);
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        block::build_trace_expiry(&c, DEPTH, EMISSION, segs, &msgs, 0, &[], txfe, 0)
    }));
    match built {
        Err(_) => Assembled { air, pis: Vec::new(), pre, trace: None },
        Ok((trace, r_old, r_new)) => {
            let pis = block::public_inputs_msgs(&c, &r_old, &r_new, EMISSION, segs, &msgs);
            Assembled { air, pis, pre, trace: Some(trace) }
        }
    }
}

fn native_verdict(a: &Assembled) -> (Option<bool>, Option<usize>) {
    let Some(trace) = a.trace.as_ref() else { return (None, None) };
    let captured: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let sink = Arc::clone(&captured);
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let msg = info
            .payload()
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| info.payload().downcast_ref::<&str>().map(|s| s.to_string()));
        if let Some(m) = msg {
            *sink.lock().unwrap() = Some(m);
        }
    }));
    let ok = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        check_constraints(&a.air, trace, &a.pis)
    }))
    .is_ok();
    std::panic::set_hook(prev);
    let row = captured.lock().unwrap().as_ref().and_then(|m| {
        m.rsplit("row ").next().and_then(|t| {
            t.split(|ch: char| !ch.is_ascii_digit()).find(|t| !t.is_empty()).and_then(|d| d.parse().ok())
        })
    });
    (Some(ok), row)
}

fn artifact_outcome(a: &Assembled, verifier: &BlockAir) -> Outcome {
    let Some(trace) = a.trace.as_ref() else { return Outcome::WitnessGenAbort };
    let cfg = make_config_production();
    let proved = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        prove(&cfg, &a.air, trace.clone(), &a.pis)
    }));
    let Ok(proof) = proved else { return Outcome::ProverAbort };
    if verify(&cfg, verifier, &proof, &a.pis).is_ok() {
        Outcome::Verified
    } else {
        Outcome::ProofRejected
    }
}


fn lock_pair() -> (Vec<Seg>, Vec<(u64, u64)>, Vec<Seg>, Vec<(u64, u64)>) {
    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let rfee2 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let a_in1 = 5_000_000u64;
    let a_in2 = 7_000_000u64;
    let a_lock = 100_000u64;

    let spend = vec![
        Seg { op: Op::InputDelete, amount: a_in1, owner: w(2), salt: w(3) },
        Seg { op: Op::OutputInsert, amount: a_in1 - rfee1, owner: w(4), salt: w(5) },
    ];
    let lock = vec![
        Seg { op: Op::InputDeleteLock, amount: a_in2, owner: w(6), salt: w(7) },
        Seg { op: Op::OutputInsert, amount: a_in2 - rfee2 - a_lock, owner: w(8), salt: w(9) },
        Seg { op: Op::BridgeLock, amount: a_lock, owner: w(0xB1), salt: ZERO12 },
    ];
    let cb = Seg { op: Op::CoinbaseInsert, amount: EMISSION, owner: w(1), salt: block::standalone_cb_salt(&Consts24::frozen(), 0) };
    let fe1 = (rfee1 + sec_fee(0, a_in1) + 1_000, 1_000_000u64);
    let fe2 = (rfee2 + sec_fee(0, a_in2) + 1_000, 1_000_000u64);

    let mut honest = vec![cb];
    honest.extend(spend.iter().cloned());
    honest.extend(lock.iter().cloned());
    let mut nonlast = vec![cb];
    nonlast.extend(lock.iter().cloned());
    nonlast.extend(spend.iter().cloned());
    block::balance_sec_fees_for_test(&mut honest, 0);
    block::balance_sec_fees_for_test(&mut nonlast, 0);

    (honest, vec![fe1, fe2], nonlast, vec![fe2, fe1])
}

fn register_pair() -> (Vec<Seg>, Vec<(u64, u64)>, Vec<Seg>, Vec<(u64, u64)>) {
    let rfee1 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let rfee3 = realized_fee(BASE_FEE_GENESIS, vsize(3, 1, 1));
    let a_in1 = 5_000_000u64;
    let out3 = 500_000u64;
    let a_in3 = REGISTRATION_FEE + rfee3 + out3;

    let spend = vec![
        Seg { op: Op::InputDelete, amount: a_in1, owner: w(2), salt: w(3) },
        Seg { op: Op::OutputInsert, amount: a_in1 - rfee1, owner: w(4), salt: w(5) },
    ];
    let reg = vec![
        Seg { op: Op::InputDelete, amount: a_in3, owner: w(12), salt: w(13) },
        Seg { op: Op::OutputInsert, amount: out3, owner: w(14), salt: w(15) },
        Seg { op: Op::BridgeRegister, amount: 0, owner: w(0xC1), salt: ZERO12 },
    ];
    let cb = Seg { op: Op::CoinbaseInsert, amount: EMISSION, owner: w(1), salt: block::standalone_cb_salt(&Consts24::frozen(), 0) };
    let fe1 = (rfee1 + sec_fee(0, a_in1) + 1_000, 1_000_000u64);
    let fe3 = (rfee3 + sec_fee(0, a_in3) + 1_000, 1_000_000u64);

    let mut honest = vec![cb];
    honest.extend(spend.iter().cloned());
    honest.extend(reg.iter().cloned());
    let mut nonlast = vec![cb];
    nonlast.extend(reg.iter().cloned());
    nonlast.extend(spend.iter().cloned());
    block::balance_sec_fees_for_test(&mut honest, 0);
    block::balance_sec_fees_for_test(&mut nonlast, 0);

    (honest, vec![fe1, fe3], nonlast, vec![fe3, fe1])
}

fn report(kind: &str, honest: Outcome, nonlast: Outcome, same_key: bool) {
    println!("  {kind:<9} honest(last-position) = {honest:?}");
    println!("  {kind:<9} non-last             = {nonlast:?}");
    println!("  {kind:<9} same preprocessed table (one key for both) = {same_key}");
}

fn check_pair(
    kind: &str,
    honest: &[Seg],
    hfe: &[(u64, u64)],
    nonlast: &[Seg],
    nfe: &[(u64, u64)],
) -> Outcome {
    assert_eq!(honest.len(), nonlast.len(), "{kind}: the pair must have equal segment counts");
    assert!(
        matches!(honest[0].op, Op::CoinbaseInsert) && matches!(nonlast[0].op, Op::CoinbaseInsert),
        "{kind}: both must put the coinbase at index 0, or the keys differ"
    );

    let key = |s: &Seg| (op_tag(&s.op), s.amount, format!("{:?}", s.owner), format!("{:?}", s.salt));
    let mut hk: Vec<_> = honest.iter().map(key).collect();
    let mut nk: Vec<_> = nonlast.iter().map(key).collect();
    hk.sort();
    nk.sort();
    assert_eq!(
        hk, nk,
        "{kind}: the two layouts are not a permutation of the same segments, so a rejection could be \
         unrelated invalidity rather than the position rule"
    );
    let mut hf: Vec<_> = hfe.to_vec();
    let mut nf: Vec<_> = nfe.to_vec();
    hf.sort();
    nf.sort();
    assert_eq!(hf, nf, "{kind}: the per-tx (fee_max, expiry) multisets must match too");

    let h = assemble(honest, hfe);
    let n = assemble(nonlast, nfe);
    let same_key = h.pre == n.pre;

    assert!(
        same_key,
        "{kind}: the two layouts have DIFFERENT preprocessed tables, so they are different keys and this \
         pair cannot speak to what one baked key enforces"
    );
    assert!(
        h.air.segs == n.air.segs
            && h.air.depth == n.air.depth
            && h.air.height == n.air.height
            && h.air.economics == n.air.economics
            && h.air.derive_emission == n.air.derive_emission,
        "{kind}: the two AIRs differ in a field `eval` reads, so they are not one verifier"
    );

    let h_out = artifact_outcome(&h, &h.air);
    let n_out = artifact_outcome(&n, &n.air);
    let n_vs_honest = artifact_outcome(&n, &h.air);
    let h_vs_nonlast = artifact_outcome(&h, &n.air);

    let (h_native, _) = native_verdict(&h);
    let (n_native, n_row) = native_verdict(&n);
    let hh = DEPTH + 2;
    println!("  {kind:<9} honest(last-position), own verifier   = {h_out:?}  (native={h_native:?})");
    println!(
        "  {kind:<9} non-last, own verifier               = {n_out:?}  (native={n_native:?}, first bad row={n_row:?} => segment {:?})",
        n_row.map(|r| r / hh)
    );
    println!("  {kind:<9} non-last proof -> HONEST verifier    = {n_vs_honest:?}");
    println!("  {kind:<9} honest proof  -> non-last verifier   = {h_vs_nonlast:?}");
    println!("  {kind:<9} identical preprocessed table (one key for both) = {same_key}");

    assert_eq!(
        h_out,
        Outcome::Verified,
        "{kind}: the honest LAST-POSITION block must produce a real proof that VERIFIES; without that \
         control the non-last result is meaningless"
    );
    assert_eq!(
        h_vs_nonlast,
        Outcome::Verified,
        "{kind}: the honest proof must also verify under the other AIR instance — otherwise the two are \
         not one verifier and the matched-pair claim collapses"
    );
    assert_ne!(
        n_out,
        Outcome::Verified,
        "{kind}: a NON-LAST bridge transaction VERIFIED against its own key — the position rule is NOT \
         enforced by the proof system"
    );
    assert_ne!(
        n_vs_honest,
        Outcome::Verified,
        "{kind}: a NON-LAST proof VERIFIED against the HONEST block's verifier — the position rule is NOT \
         enforced by the baked key"
    );

    let bridge_at = nonlast
        .iter()
        .position(|s| matches!(s.op, Op::BridgeLock | Op::BridgeRegister))
        .expect("the non-last layout must contain a bridge op");
    if let Some(row) = n_row {
        let seg = row / (DEPTH + 2);
        assert_eq!(
            seg,
            bridge_at + 1,
            "{kind}: the first violated row is in segment {seg}, not in segment {} — the segment right \
             after the bridge op. The layout is being rejected somewhere other than the position seam",
            bridge_at + 1
        );
    }
    n_out
}

#[test]
fn bridge_tx_non_last_is_rejected_by_the_real_artifact() {
    println!("matched real-artifact test");
    println!(
        "  build config: make_config_production() — log_blowup={PROD_LOG_BLOWUP}, \
         num_queries={PROD_NUM_QUERIES}, pow_bits={PROD_POW_BITS}, depth={DEPTH}, Consts24::frozen()"
    );
    println!("  key identity: the canonical preprocessed table the verifier re-derives from the AIR");
    println!("  no builder is consulted — segment lists are constructed directly");

    let (lh, lhfe, ln, lnfe) = lock_pair();
    let lock_verdict = check_pair("v2 lock", &lh, &lhfe, &ln, &lnfe);

    let (rh, rhfe, rn, rnfe) = register_pair();
    let reg_verdict = check_pair("v3 reg", &rh, &rhfe, &rn, &rnfe);

    for (kind, v) in [("v2 lock", lock_verdict), ("v3 reg", reg_verdict)] {
        match v {
            Outcome::ProofRejected => println!(
                "  {kind}: ARTIFACT-LEVEL — a real proof WAS produced under the production config and the \
                 verifier REJECTED it, including against the honest block's own verifier object"
            ),
            Outcome::ProverAbort => println!(
                "  {kind}: PROVER-ABORT — proving panicked, so no artifact was produced. WEAKER than a \
                 verifier rejection: nothing was offered to a verifier"
            ),
            Outcome::WitnessGenAbort => println!(
                "  {kind}: WITNESS-GEN ONLY — the trace could not be assigned, so neither the AIR nor the \
                 key has spoken. This is the weakest tier and is NOT evidence about the baked key"
            ),
            Outcome::Verified => unreachable!("asserted against above"),
        }
    }
}
