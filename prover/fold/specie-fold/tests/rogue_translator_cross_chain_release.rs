//! Executable kill test for the burn-chain weld (`burn.remote_chain_id == debit.chain_id`).
//! Attack: a permissionless rogue burn translator, with the `nf == perm(chain||burn_id)` binding
//! dropped, lets a burn attesting chain X drain a different funded chain Z.
//! The rogue translator keeps the frozen `BurnAttestAir` shape, so its wrap `common` matches the
//! canonical burn common and the fold accepts it. Every other release weld holds;
//! only the burn-chain weld is violated, so it is the sole block on the cross-chain reserve drain.
//! The honest circuit rejects the attack; neutralizing that weld makes it prove, which is the kill.
//! Heavy (a full release recursion, minutes); run with `--release`.

mod common;
use specie_fold::*;

use p3_air::{Air, AirBuilderWithPublicValues, BaseAir};
use p3_field::{AbstractField, Field};
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::RowMajorMatrixView;
use p3_matrix::Matrix;
use p3_matrix::stack::VerticalPair;
use p3_uni_stark::{get_log_quotient_degree, get_symbolic_constraints, prove_with_challenger as prove, verify_for_fold as verify, VerifierConstraintFolder};
use plonky2::iop::witness::PartialWitness;
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_verify::{build_trace, expected_nf, BurnPIs, PI_BURNID, PI_CHAIN, WIDTH};
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{emit_perm, Consts24, Word12, N2, W2, ZERO12};
use specie_prover::registry_w24::Registry;
use specie_prover::state_machine::F_FEE;

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_mul(0x9E37).wrapping_add(i as u32).wrapping_add(1)))
}
fn reg_param_words(vk_commit: &Word12, tag: u32) -> [Word12; 5] {
    [w(tag + 2), w(tag + 3), w(tag + 4), *vk_commit, specie_prover::bridge_verify::conformant_cfg_word(100)]
}

struct RogueBurnNoNfAir {
    c: Consts24,
}
impl<F2: Field> BaseAir<F2> for RogueBurnNoNfAir {
    fn width(&self) -> usize {
        WIDTH
    }
}
impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for RogueBurnNoNfAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let input: [AB::Expr; W2] = {
            let pis = builder.public_values();
            core::array::from_fn(|i| if i < N2 { pis[PI_CHAIN + i].into() } else { pis[PI_BURNID + (i - N2)].into() })
        };
        let _out = emit_perm(builder, &self.c, input, 0, &l);
    }
}

fn native_folded_rogue(bundle: &MembershipBundle, alpha: Challenge2, sels: &Selectors2) -> Challenge2 {
    let ov = &bundle.proof.opened_values;
    let main = VerticalPair::new(RowMajorMatrixView::new_row(&ov.trace_local), RowMajorMatrixView::new_row(&ov.trace_next));
    let preprocessed = VerticalPair::new(
        RowMajorMatrixView::new_row(&ov.preprocessed_local),
        RowMajorMatrixView::new_row(&ov.preprocessed_next),
    );
    let mut folder = VerifierConstraintFolder::<MyConfig2> {
        main,
        preprocessed,
        public_values: &bundle.pis,
        is_first_row: sels.is_first_row,
        is_last_row: sels.is_last_row,
        is_transition: sels.is_transition,
        alpha,
        accumulator: Challenge2::zero(),
    };
    RogueBurnNoNfAir { c: Consts24::frozen() }.eval(&mut folder);
    folder.accumulator
}

type Wrap = (
    plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>,
    plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>,
);
fn wrap_rogue_burn(pis: &BurnPIs) -> Wrap {
    let c = Consts24::frozen();
    let air = RogueBurnNoNfAir { c: c.clone() };
    let pi_vec = pis.to_pis();
    let trace = build_trace(&c, pis, BURN_ROWS);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pi_vec);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pi_vec).expect("rogue nf-free burn STARK verifies (nf unconstrained)");
    let bundle = MembershipBundle { proof, pis: pi_vec, depth: BURN_ROWS };
    let lqd = get_log_quotient_degree::<KoalaBear, RogueBurnNoNfAir>(&air, 0, bundle.pis.len());
    let cs = get_symbolic_constraints::<KoalaBear, RogueBurnNoNfAir>(&air, 0, bundle.pis.len());
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_rogue, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, &bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let data = bb.build::<C>();
    let proof = data.prove(bpw).expect("rogue burn wrap must prove");
    data.verify(proof.clone()).expect("rogue burn wrap must verify");
    (data, proof)
}

#[test]
fn rogue_translator_cross_chain_release_is_unprovable() {
    let c = Consts24::frozen();

    let seed_pis = BurnPIs {
        remote_chain_id: w(1),
        anchored_head: w(2),
        burn_contract: w(3),
        amount: 1,
        dest_owner: w(4),
        nf: expected_nf(&c, &w(1), &w(6)),
        burn_id: w(6),
    };
    let (rogue_seed_d, _) = wrap_rogue_burn(&seed_pis);
    let rogue_vk_commit = wrap_vk_commit_field(&rogue_seed_d);

    let x_params = reg_param_words(&rogue_vk_commit, 0x1000);
    let x_chain = chain_id_12(&c, &x_params);
    let z_chain = chain_id_12(&c, &reg_param_words(&rogue_vk_commit, 0x9000));
    assert_ne!(x_chain, z_chain, "attack chain X must differ from victim chain Z");

    let (net, dest, burn_id) = (25_000u64, w(0x2000), w(0x7001));
    let gross = net + F_FEE;
    let nf_z = expected_nf(&c, &z_chain, &burn_id);

    let proves = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut reg = Registry::seeded();
        reg.register(&z_chain, &x_params[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
        reg.credit(&z_chain, 500_000).unwrap();
        let mut q = Nullifier::seeded();
        q.insert(&c, &z_chain, &w(0x11)).unwrap();
        q.insert(&c, &z_chain, &w(0x5_000_000)).unwrap();
        let (null_wrap, _o, _n) = specie_fold::testkit::build_release_nullifier_side_on(&mut q, &z_chain, &nf_z);
        let (debit_wrap, _ro, _rn) = specie_fold::testkit::build_release_debit_side_on(&mut reg, &z_chain, gross);
        let coin = specie_fold::testkit::make_real_bridge_release_coin_proof24(net, &dest, &nf_z);
        let rc: Word12 = core::array::from_fn(|i| coin.pis[36 + i]);
        let pair = specie_fold::testkit::make_real_bridge_pair_proof24(&rc, &nf_z);
        let pair_v: Word12 = core::array::from_fn(|i| pair.pis[24 + i]);
        let opfold = specie_fold::testkit::make_real_bridge_op_fold_proof24(&ZERO12, 4, 1, &pair_v, 0);
        let rogue_burn_pis = BurnPIs {
            remote_chain_id: x_chain,
            anchored_head: x_params[specie_prover::tx_wire::pw::ANCHOR_GENESIS],
            burn_contract: x_params[specie_prover::tx_wire::pw::BURN_CONTRACT],
            amount: gross,
            dest_owner: dest,
            nf: nf_z,
            burn_id,
        };
        let (burn_d, burn_p) = wrap_rogue_burn(&rogue_burn_pis);
        let cfold = specie_fold::testkit::wrap_real_cidfold24(&specie_fold::testkit::make_real_chain_id_fold_proof24(&x_params));
        specie_fold::testkit::wrap_composed_release_bridged(
            &c, &null_wrap, &debit_wrap, &coin, &pair, &opfold, &burn_d.common, &burn_d.verifier_only, &burn_p, &cfold,
        )
    }))
    .map(|o| o.is_some())
    .unwrap_or(false);

    common::assert_unprovable!(proves,
        "a rogue nf-free translator burn attesting chain X while the debit debits a DIFFERENT funded chain Z MUST NOT prove (cross-chain reserve drain) — only B3 blocks it"
    );
}
