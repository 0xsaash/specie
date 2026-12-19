//! Exports the production release-accept decision as vectors for the Lean comparison.
//! Writes `formal/kat/accept_vectors.json` (or `SPECIE_ACCEPT_EXPORT_OUT`, for a gate that compares
//! into a temporary file). Each case records the decoded release fields, the registration
//! root-of-trust the caller passes, and the production verdict code. The Lean side checks that the
//! accepted case satisfies every conjunct of `Specie.Machines.BridgeModel.ReleaseAcceptedM` except
//! `BurnVerified`, and that each rejected case fails the conjunct it was built to break.
//! `BurnVerified` stays explicit: it is the check that the VK hash equals the registered VK commit
//! plus a STARK verification. The export records the witnessed VK commit and the proof's public
//! inputs so the model's proof argument can be identified with what production verified.
//! Cheap: one burn-attestation wrap build and prove, not a fold bake.

use p3_field::{AbstractField, PrimeField32};
use specie_fold::pipeline::{make_burn_bundle, wrap_real_burn};
use specie_fold::screen::{accept_release_stateless, ReleaseScreenVerdict};
use specie_fold::vk::wrap_vk_commit_field;
use specie_prover::bridge_verify::{expected_nf, BurnPIs, NUM_PIS};
use specie_prover::dummy_bridge_chain::DummyBridgeChain;
use specie_prover::poseidon2_w24::{hexw, Consts24, Word12, ZERO12};
use specie_prover::state_machine::{FLOOR, F_FEE};
use specie_prover::tx_wire::{WireRelease, WireReleaseWitness};

type F = specie_prover::poseidon2::F;

fn wq(w: &Word12) -> String {
    format!("\"{}\"", hexw(w))
}

#[test]
fn export_release_accept_vectors_for_the_lean_comparison() {
    let c = Consts24::frozen();

    let probe_cid: Word12 = core::array::from_fn(|i| F::new(0x100 + i as u32));
    let probe_bid: Word12 = core::array::from_fn(|i| F::new(0x200 + i as u32));
    let vk_commit = wrap_vk_commit_field(
        &wrap_real_burn(&make_burn_bundle(&BurnPIs {
            remote_chain_id: probe_cid,
            anchored_head: ZERO12,
            burn_contract: ZERO12,
            amount: 1,
            dest_owner: ZERO12,
            nf: expected_nf(&c, &probe_cid, &probe_bid),
            burn_id: probe_bid,
        }))
        .0,
    );

    let mut chain = DummyBridgeChain::new(&c, 0xB40D).with_release_vk_commit(vk_commit);
    let params = chain.reg_params();
    let pw = params.param_words();
    let chain_id = chain.chain_id();

    let reg_vk_commit = pw[specie_prover::tx_wire::pw::RELEASE_VK_COMMIT];
    let reg_burn_contract = pw[specie_prover::tx_wire::pw::BURN_CONTRACT];
    let reg_anchor = pw[specie_prover::tx_wire::pw::ANCHOR_GENESIS];
    assert_eq!(reg_anchor, chain.anchor_genesis, "param1 IS the registered anchor_genesis");
    assert_eq!(reg_burn_contract, chain.burn_contract, "param0 IS the registered burn contract");

    let net = 40_000u64;
    let gross = net + F_FEE;
    let dest: Word12 = core::array::from_fn(|i| F::new(0x700 + i as u32));
    let burn = chain.burn(gross, dest);
    let pis = chain.burn_pis(&burn);
    let (burn_data, burn_proof) = wrap_real_burn(&make_burn_bundle(&pis));
    assert_eq!(
        wrap_vk_commit_field(&burn_data),
        reg_vk_commit,
        "the real burn wrap's VK commit must equal the registered one — otherwise the accepted case would \
         be passing for the wrong reason"
    );

    let witness = specie_fold::ReleaseWitness {
        burn_vo: burn_data.verifier_only.clone(),
        burn_proof: burn_proof.clone(),
        param_words: core::array::from_fn(|i| pw[i]),
    };
    let wire: WireReleaseWitness = witness.to_wire().expect("the release witness serializes to wire");
    let release = WireRelease { chain_id, net, dest, nf: burn.nf, idx: 0 };
    let common = specie_fold::testkit::canonical_burn_common();

    let run = |rel: &WireRelease, w: &WireReleaseWitness, vk: &Word12, bc: &Word12, an: &Word12| {
        accept_release_stateless(&c, &common, rel, w, vk, bc, an)
    };

    let mut cases: Vec<String> = Vec::new();
    let mut push = |name: &str, rel: &WireRelease, v: ReleaseScreenVerdict, extra: String| {
        cases.push(format!(
            "{{\"case\":\"{name}\",\"verdict\":\"{v:?}\",\"code\":{},\"chain_id\":{},\"net\":{},\"gross\":{},\
              \"dest\":{},\"nf\":{}{}}}",
            v.code(),
            wq(&rel.chain_id),
            rel.net,
            rel.net + F_FEE,
            wq(&rel.dest),
            wq(&rel.nf),
            extra
        ));
    };

    let v = run(&release, &wire, &reg_vk_commit, &reg_burn_contract, &reg_anchor);
    assert_eq!(v, ReleaseScreenVerdict::Foldable, "the honest release must be accepted");
    let p = &burn_proof.public_inputs;
    assert!(p.len() >= NUM_PIS, "the burn wrap exposes the burn PI schema");
    let pi_word = |off: usize| -> String {
        let w: Word12 = core::array::from_fn(|i| F::new(p[off + i].as_canonical_u32()));
        wq(&w)
    };
    use specie_prover::bridge_verify::{PI_AMOUNT, PI_ANCHOR, PI_BURN, PI_CHAIN, PI_DEST, PI_NF};
    push(
        "accepted",
        &release,
        v,
        format!(
            ",\"pi\":{{\"amount\":{},\"dest\":{},\"nf\":{},\"chain\":{},\"anchor\":{},\"contract\":{}}}",
            pi_word(PI_AMOUNT),
            pi_word(PI_DEST),
            pi_word(PI_NF),
            pi_word(PI_CHAIN),
            pi_word(PI_ANCHOR),
            pi_word(PI_BURN)
        ),
    );

    let mut redirect = release.clone();
    redirect.dest = core::array::from_fn(|i| F::new(0x800 + i as u32));
    let v = run(&redirect, &wire, &reg_vk_commit, &reg_burn_contract, &reg_anchor);
    assert_eq!(v, ReleaseScreenVerdict::PiUnbound, "a redirected destination must not bind");
    push("altered destination", &redirect, v, String::new());

    // The proof bytes differ between runs (proof-of-work grinding is parallel), so a fixed offset can
    // land on encoding structure (Malformed) or on proof data (ProofOrVkRejected). Every flip must be
    // refused; the recorded case is the first flip from 3/4 of the proof that still parses, so the
    // vector is the same on every run.
    let pl = wire.proof_bytes.len();
    let v = (pl * 3 / 4..pl)
        .map(|at| {
            let mut tampered = wire.clone();
            tampered.proof_bytes[at] ^= 0x01;
            let v = run(&release, &tampered, &reg_vk_commit, &reg_burn_contract, &reg_anchor);
            assert!(
                matches!(v, ReleaseScreenVerdict::ProofOrVkRejected | ReleaseScreenVerdict::Malformed),
                "a tampered proof (byte {at}) must be refused at the verification or the parse, got {v:?}"
            );
            v
        })
        .find(|v| *v == ReleaseScreenVerdict::ProofOrVkRejected)
        .expect("some single-byte flip in the last quarter of the proof must parse and fail verification");
    push("altered witness (one proof byte flipped)", &release, v, String::new());

    let mut wrong_params = wire.clone();
    wrong_params.param_words[specie_prover::tx_wire::pw::RECOVERY_RULE] = core::array::from_fn(|i| F::new(0x900 + i as u32));
    let v = run(&release, &wrong_params, &reg_vk_commit, &reg_burn_contract, &reg_anchor);
    assert_eq!(v, ReleaseScreenVerdict::ParamMismatch, "params that do not fold to chain_id must be refused");
    push("param word altered (does not fold to chain_id)", &release, v, String::new());

    let other_commit: Word12 = core::array::from_fn(|i| F::new(0xA00 + i as u32));
    let v = run(&release, &wire, &other_commit, &reg_burn_contract, &reg_anchor);
    assert_eq!(v, ReleaseScreenVerdict::ParamMismatch, "param3 must equal the registered vk_commit");
    push("registered vk_commit differs from param3", &release, v, String::new());

    {
        let small_net = FLOOR - 1;
        let b2 = chain.burn(small_net + F_FEE, dest);
        let (d2, p2) = wrap_real_burn(&make_burn_bundle(&chain.burn_pis(&b2)));
        let w2: WireReleaseWitness = specie_fold::ReleaseWitness {
            burn_vo: d2.verifier_only.clone(),
            burn_proof: p2,
            param_words: core::array::from_fn(|i| pw[i]),
        }
        .to_wire()
        .expect("serializes");
        let r2 = WireRelease { chain_id, net: small_net, dest, nf: b2.nf, idx: 0 };
        let v = run(&r2, &w2, &reg_vk_commit, &reg_burn_contract, &reg_anchor);
        assert_eq!(v, ReleaseScreenVerdict::BelowFloor, "net < FLOOR must be refused at the floor, not earlier");
        push("below the dust floor (net = FLOOR - 1)", &r2, v, String::new());

        let b3 = chain.burn(FLOOR + F_FEE, dest);
        let (d3, p3) = wrap_real_burn(&make_burn_bundle(&chain.burn_pis(&b3)));
        let w3: WireReleaseWitness = specie_fold::ReleaseWitness {
            burn_vo: d3.verifier_only.clone(),
            burn_proof: p3,
            param_words: core::array::from_fn(|i| pw[i]),
        }
        .to_wire()
        .expect("serializes");
        let r3 = WireRelease { chain_id, net: FLOOR, dest, nf: b3.nf, idx: 0 };
        let v = run(&r3, &w3, &reg_vk_commit, &reg_burn_contract, &reg_anchor);
        assert_eq!(v, ReleaseScreenVerdict::Foldable, "net == FLOOR is the accepted boundary");
        push("the floor boundary (net = FLOOR) accepts", &r3, v, String::new());
    }

    {
        let r4 = WireRelease { chain_id, net: u64::MAX - 1, dest, nf: burn.nf, idx: 0 };
        let v = run(&r4, &wire, &reg_vk_commit, &reg_burn_contract, &reg_anchor);
        assert_eq!(v, ReleaseScreenVerdict::AmountRange, "an amount above u32::MAX must be refused");
        cases.push(format!(
            "{{\"case\":\"amount out of range\",\"verdict\":\"{v:?}\",\"code\":{},\"net\":\"u64::MAX-1\"}}",
            v.code()
        ));
    }

    let out = format!(
        "{{\n\"consts\": {{\"F_FEE\":{},\"FLOOR\":{}}},\n\
         \"registration\": {{\"chain_id\":{},\"param_words\":[{}],\"reg_vk_commit\":{},\
         \"reg_burn_contract\":{},\"reg_anchor\":{}}},\n\"cases\": [{}]\n}}\n",
        F_FEE,
        FLOOR,
        wq(&chain_id),
        pw.iter().map(wq).collect::<Vec<_>>().join(","),
        wq(&reg_vk_commit),
        wq(&reg_burn_contract),
        wq(&reg_anchor),
        cases.join(",")
    );
    let path = std::env::var_os("SPECIE_ACCEPT_EXPORT_OUT").map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::path::PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../formal/kat/accept_vectors.json")));
    std::fs::write(&path, &out).expect("write accept_vectors.json");
    eprintln!("wrote {} ({} bytes, {} cases)", path.display(), out.len(), cases.len());
}
