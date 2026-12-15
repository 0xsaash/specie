//! Checks that the fold path refuses a block whose coinbase is funded wrongly.
//!
//! Producers compute the coinbase as emission + sum of security fees + release fee * release count.
//! The negatives pay one unit under, one over, omit the security fee, or claim a release fee with no
//! release. Each must fail the coinbase balance gate itself, not some other constraint: the residual
//! and the failing AIR source line are derived from the equation. Controls with an unrelated
//! failure and with a parse failure must report different outcomes.
//! Rejections happen before proving, so only the honest case costs a block proof. Run with `--release`.

use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::*;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL, F_FEE};
use specie_prover::tx_wire::{self, WireTx};

// Must be a supported capacity class, or the class guard would reject every case before the
// accounting under test is reached.
const CLASS: usize = 128;
const _: () = assert!(CLASS == 128, "keep CLASS in SIG_CLASSES");

fn header_at_genesis_fee() -> [u8; specie_prover::header::HEADER_LEN] {
    let mut h = [0u8; specie_prover::header::HEADER_LEN];
    h[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8]
        .copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    h
}

/// Builds a body with one 1-in/1-out spend and a coinbase of `cb`; returns it and the spent coin.
fn body_with_coinbase(c: &Consts24, r: &mut Sm, cb: u64, a_in: u64, a_out: u64) -> (Vec<u8>, Word12) {
    let cb_owner = r.word();
    let (coin, tx) = signed_spend(c, r, a_in, a_out, |_o, inp, out| {
        WireTx::v1(10_000, 1_000_000, vec![inp], vec![out])
    });
    (tx_wire::serialize_producer_body(&[(cb, cb_owner)], &[tx]), coin)
}

#[test]
fn fold_path_refuses_a_misfunded_coinbase_dev_fri() {
    use specie_fold::BuildRefusal;
    // Sign under the network the builder validates; otherwise the signature gate would refuse
    // the block and the test would pass for the wrong reason.
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let a_in = 10_000_001u64;
    let sec = sec_fee(0, a_in);
    assert_eq!(sec, 4_000, "4 bps of 10_000_001, stated before the run");
    assert_eq!(a_in * 4 % 10_000, 4, "and the floor division has a remainder");
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_out = a_in - rfee - sec;
    let owed = EMISSION_INITIAL + sec;

    let mut prover = FoldProver::new(1);
    let run = |prover: &mut FoldProver, body: Vec<u8>, coin: Word12| -> (bool, Option<BuildRefusal>) {
        let _root: Word12 = prover.reset_to_genesis_with(&[coin]);
        let placed = prover.place_body(&body, CLASS).expect("the body places (its input is a genesis coin)");
        let _ = specie_fold::take_last_refusal();
        let got = prover.build_block_from_body(&header_at_genesis_fee(), &placed, CLASS);
        let why = specie_fold::take_last_refusal();
        if got.is_none() { assert_eq!(prover.height(), 0, "a rejected block must not advance the tip"); }
        (got.is_some(), why)
    };
    let mk = |cb: u64| { let mut r = Sm(0xC0_1B_A5E5); body_with_coinbase(&c, &mut r, cb, a_in, a_out) };

    let (coin, b) = { let (b, coin) = mk(owed); (coin, b) };
    let (ok, _) = run(&mut prover, b, coin);
    assert!(ok, "the honestly funded coinbase (emission + Σsec = {owed}) must BUILD");

    const AIR_SRC: &str = include_str!("../../../validity/src/air/block_tx24.rs");
    let p16 = 1u64 << 16;
    let mut ident: Option<(usize, usize)> = None;
    for (label, cb) in [
        ("one unit UNDER", owed - 1),
        ("one unit OVER", owed + 1),
        ("the security fee OMITTED entirely", EMISSION_INITIAL),
        ("a release fee claimed with NO release present", owed + F_FEE),
    ] {
        let want = (cb as i128 - owed as i128).rem_euclid(p16 as i128) as u32;
        assert_ne!(want, 0, "coinbase {label} must move the lo limb, or the case is vacuous");
        let (b, coin) = mk(cb);
        let (accepted, why) = run(&mut prover, b, coin);
        assert!(!accepted, "coinbase {label} (= {cb}, owed {owed}) must be REFUSED");
        match why {
            Some(BuildRefusal::TraceUnsatisfied { row, constraint, residual, site_file, site_line }) => {
                assert_eq!(residual, want,
                    "coinbase {label} (= {cb}, owed {owed}) was refused by a constraint whose residual is \
                     {residual}, but the coinbase balance equation's residual for this misfunding is \
                     {want} = {} mod 2^16 — so the gate that refused it is NOT reading the coinbase total \
                     with coefficient 1, and this negative is attributed to the wrong constraint",
                    cb as i128 - owed as i128);
                assert!(site_file.ends_with("block_tx24.rs"),
                    "coinbase {label} was refused from {site_file}:{site_line}, outside the block AIR");
                let stmt: String = AIR_SRC.lines().skip(site_line as usize - 1).take(3).collect::<Vec<_>>().join(" ");
                assert!(stmt.contains("l(ACB) - em_lo"),
                    "coinbase {label} was refused by the statement at block_tx24.rs:{site_line}, which reads \
                     `{stmt}` — that is not the coinbase balance `ACB_lo − em_lo − Σsec_lo − F_FEE·rel`");
                if let Some(first) = ident {
                    assert_eq!((row, constraint), first,
                        "coinbase {label} was refused by a DIFFERENT violation {:?} than the other \
                         misfundings {first:?} — they break ONE identity on ONE row", (row, constraint));
                } else { ident = Some((row, constraint)); }
            }
            other => panic!("coinbase {label}: expected an unsatisfied-trace reject carrying the \
                             violation identity, got {other:?}"),
        }
    }
    let coinbase_ident = ident.expect("four misfundings recorded an identity");
    eprintln!("coinbase identity violates row {} constraint #{}", coinbase_ident.0, coinbase_ident.1);

    {
        let mut r = Sm(0xF1_00_12);
        let (b, coin) = body_with_coinbase(&c, &mut r, owed, a_in, a_out + 1);
        let (accepted, why) = run(&mut prover, b, coin);
        assert!(!accepted, "an over-paid transaction output must be refused");
        match why {
            Some(BuildRefusal::TraceUnsatisfied { row, constraint, .. }) => assert_ne!(
                (row, constraint), coinbase_ident,
                "the per-transaction surplus violation reports the SAME identity as the coinbase \
                 misfundings — the attribution cannot tell two accounting failures apart"),
            other => panic!("the over-paid-output control did not reach the trace check: {other:?}"),
        }
    }

    {
        let mut r = Sm(0xC0_1B_A5E5);
        let (body, coin) = body_with_coinbase(&c, &mut r, owed, a_in, a_out);
        let _root: Word12 = prover.reset_to_genesis_with(&[coin]);
        let placed = prover.place_body(&body, CLASS).expect("places");
        let truncated = &placed[..placed.len() / 2];
        let _ = specie_fold::take_last_refusal();
        assert!(prover.build_block_from_body(&header_at_genesis_fee(), truncated, CLASS).is_none(),
                "a truncated body must be refused");
        match specie_fold::take_last_refusal() {
            Some(BuildRefusal::Reject { .. }) => {}
            other => panic!("a truncated body should be a parse-level Reject, got {other:?}"),
        }
    }
}
