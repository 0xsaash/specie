//! Tests that the release wrapper's preprocessed-table commitment is designated and pinned.
//! The wrap exposes its inner proof's 8-limb preprocessed commitment as public inputs [84, 92).
//! Without a pin, a release statement would have many authenticated public-input vectors.
//! Checks that the designated commitment is derived from the dummy table and equals the value a real
//! burn proof carries, and that a release whose burn proof uses a different valid preprocessed table
//! is refused by native acceptance as PiUnbound. Removing the pin itself is covered by mutation
//! testing. Run with `--release`.

use specie_fold::pipeline::{burn_proof_preproc_commitment, make_burn_bundle, release_preproc_commitment, BURN_ROWS};
use specie_prover::bridge_verify::{BurnPIs, NUM_PIS};

use specie_prover::poseidon2_w24::Word12;

fn w(x: u32) -> Word12 {
    core::array::from_fn(|i| specie_prover::poseidon2::F::new(if i == 0 { x } else { 0 }))
}

fn honest_burn_pis() -> BurnPIs {
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let burn_id = w(0xC0);
    let remote_chain_id = w(0x2718);
    BurnPIs {
        amount: 21_002,
        dest_owner: w(0x70),
        nf: specie_prover::bridge_verify::expected_nf(&c, &remote_chain_id, &burn_id),
        remote_chain_id,
        anchored_head: w(0xA0),
        burn_contract: w(0xB0),
        burn_id,
    }
}

#[test]
fn release_preproc_commitment_matches_a_real_proof() {
    use p3_field::PrimeField32;
    let pis = honest_burn_pis();
    let bundle = make_burn_bundle(&pis);
    let from_proof = burn_proof_preproc_commitment(&bundle);
    let derived = release_preproc_commitment();
    assert_eq!(
        derived.map(|l| l.as_canonical_u32()),
        from_proof.map(|l| l.as_canonical_u32()),
        "the DERIVED dummy-table commitment must equal what a real burn proof carries — if these diverge \
         the pin makes every honest release unprovable, and the designated value is not this table's"
    );
    assert_eq!(NUM_PIS, 84, "the burn statement is 7 Words; the preprocessed suffix starts at 84");
    assert_eq!(derived.len(), 8, "the preprocessed commitment is 8 limbs ⇒ the suffix is [84, 92)");
    assert_eq!(BURN_ROWS, 2, "the dummy table's HEIGHT feeds the commitment; a different degree is a different pin");
    eprintln!(
        "D_release = {:?} (derived, and carried by a real burn proof)",
        derived.map(|l| l.as_canonical_u32())
    );
}

#[test]
fn a_forged_preprocessed_table_is_refused_by_native_acceptance() {
    use specie_fold::pipeline::{make_burn_bundle, make_burn_bundle_with_forged_table, wrap_real_burn};
    use specie_fold::screen::{accept_release_stateless, ReleaseScreenVerdict};
    use specie_fold::{wrap_vk_commit_field, ReleaseWitness};
    use specie_prover::bridge_register::chain_id_12;
    use specie_prover::bridge_verify::expected_nf;
    use specie_prover::state_machine::F_FEE;
    use specie_prover::tx_wire::WireRelease;

    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let common = specie_fold::testkit::canonical_burn_common();
    let (burn_contract, anchor) = (w(0x09), w(0x11));

    let vk_commit = wrap_vk_commit_field(
        &wrap_real_burn(&make_burn_bundle(&BurnPIs {
            remote_chain_id: w(0x01),
            anchored_head: w(0x02),
            burn_contract: w(0x03),
            amount: 1,
            dest_owner: w(0x04),
            nf: expected_nf(&c, &w(0x01), &w(0x06)),
            burn_id: w(0x06),
        }))
        .0,
    );
    let param_words: [Word12; 5] =
        [burn_contract, anchor, w(0xA4), vk_commit, specie_prover::bridge_verify::conformant_cfg_word(100)];
    let chain_id = chain_id_12(&c, &param_words);
    let (net, dest, burn_id) = (40_000u64, w(0x2000), w(0x7004));
    let nf = expected_nf(&c, &chain_id, &burn_id);
    let burn_pis = BurnPIs {
        remote_chain_id: chain_id,
        anchored_head: anchor,
        burn_contract,
        amount: net + F_FEE,
        dest_owner: dest,
        nf,
        burn_id,
    };
    let rel = WireRelease { chain_id, net, dest, nf, idx: 0 };

    let (hd, hp) = wrap_real_burn(&make_burn_bundle(&burn_pis));
    let honest_w = ReleaseWitness { burn_vo: hd.verifier_only.clone(), burn_proof: hp, param_words }
        .to_wire()
        .expect("the honest release witness serializes");
    assert_eq!(
        accept_release_stateless(&c, &common, &rel, &honest_w, &vk_commit, &burn_contract, &anchor),
        ReleaseScreenVerdict::Foldable,
        "the honest release must be Foldable — the designated suffix must not reject the launch table"
    );

    let (bd, bp) = wrap_real_burn(&make_burn_bundle_with_forged_table(&burn_pis));
    assert_eq!(
        wrap_vk_commit_field(&bd), vk_commit,
        "the forged table must NOT change the wrap VK — if it does, the registered-VK gate catches the \
         forgery first and this test says nothing about the suffix pin"
    );
    let forged_w = ReleaseWitness { burn_vo: bd.verifier_only.clone(), burn_proof: bp, param_words }
        .to_wire()
        .expect("the forged release witness serializes");

    let v = accept_release_stateless(&c, &common, &rel, &forged_w, &vk_commit, &burn_contract, &anchor);
    if v == ReleaseScreenVerdict::Foldable {
        eprintln!("MUTATION-KILL-EVIDENCE: native acceptance admitted the alternate preprocessed table");
    }
    assert_eq!(
        v, ReleaseScreenVerdict::PiUnbound,
        "a VERIFIED release proof carrying a preprocessed table other than the designated one must be \
         refused as PiUnbound — it is an authenticated PI vector for a statement the chain never admitted"
    );
    eprintln!("NEG (native acceptance): a forged preprocessed table is refused as PiUnbound ✓");
}
