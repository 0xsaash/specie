//! Experiment deciding whether the fold's burn-chain weld is load-bearing.
//! The weld requires burn.remote_chain_id == debit.chain_id. The honest BurnAttestAir already binds
//! nf == perm(remote_chain_id || burn_id), which masks the weld for honest burns. It matters only if a
//! permissionless chain could register a translator with the same frozen shape but no nf binding
//! and a wrap `common` equal to the frozen envelope.
//! The test builds that rogue nf-free translator, wraps it, and compares its wrap common to
//! canonical_burn_common(). Equal means the fold accepts it and the weld is load-bearing; different means
//! the frozen-common verify_proof rejects it and the weld is backstopped. Run with --release.

use specie_fold::*;

use p3_air::{Air, AirBuilderWithPublicValues, BaseAir};
use p3_field::Field;
use p3_koala_bear::KoalaBear;
use p3_matrix::Matrix;
use p3_uni_stark::{get_log_quotient_degree, get_symbolic_constraints, prove_with_challenger as prove, verify_for_fold as verify};
use plonky2::iop::witness::PartialWitness;
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use specie_prover::bridge_verify::{build_trace, expected_nf, BurnPIs, PI_BURNID, PI_CHAIN, WIDTH};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{emit_perm, Consts24, Word12, N2, W2};

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s + i as u32))
}

/// Burn AIR with the frozen shape and permutation but with nf left as a free public input.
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
            core::array::from_fn(|i| {
                if i < N2 {
                    pis[PI_CHAIN + i].into()
                } else {
                    pis[PI_BURNID + (i - N2)].into()
                }
            })
        };
        let _out = emit_perm(builder, &self.c, input, 0, &l);
    }
}

/// Compares the rogue nf-free wrap common with the frozen burn common and records the verdict.
#[test]
fn rogue_nf_free_translator_common_vs_frozen() {
    let c = Consts24::frozen();
    let burn_id = w(0x7001);
    let pis = BurnPIs {
        remote_chain_id: w(0x1000),
        anchored_head: w(0x11),
        burn_contract: w(0x9),
        amount: 25_000,
        dest_owner: w(0x2000),
        nf: expected_nf(&c, &w(0x1000), &burn_id),
        burn_id,
    };

    let air = RogueBurnNoNfAir { c: c.clone() };
    let pi_vec = pis.to_pis();
    let trace = build_trace(&c, &pis, BURN_ROWS);
    let config = make_config2();
    let mut ch = Challenger2::new(SpeciePerm16);
    let proof = prove(&config, &air, &mut ch, trace, &pi_vec);
    let mut ch = Challenger2::new(SpeciePerm16);
    verify(&config, &air, &mut ch, &proof, &pi_vec).expect("rogue nf-free burn STARK must verify (nf unconstrained)");
    let bundle = MembershipBundle { proof, pis: pi_vec.clone(), depth: BURN_ROWS };

    let lqd = get_log_quotient_degree::<KoalaBear, RogueBurnNoNfAir>(&air, 0, bundle.pis.len());
    let cs = get_symbolic_constraints::<KoalaBear, RogueBurnNoNfAir>(&air, 0, bundle.pis.len());
    let ai = AirInputs { log_quotient_degree: lqd, folded_fn: native_folded_burn, constraints: &cs };
    let mut bb = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let mut bpw = PartialWitness::<KoalaBear>::new();
    let _ = verify_membership_block_proof_with_pi(&mut bb, &mut bpw, &bundle, &bundle.pis, false, false, false, false, false, false, &ai);
    let data = bb.build::<C>();

    let frozen = canonical_burn_common();
    let same = data.common == frozen;
    eprintln!("rogue nf-free wrap common == canonical_burn_common() ? {same}");
    eprintln!(
        "verdict: the burn-chain weld is {}",
        if same {
            "LOAD-BEARING — the frozen envelope ACCEPTS a rogue nf-free translator (its wrap has the frozen common), so a permissionless attacker can register X with an nf-free verifier and only B3 catches the cross-chain drain"
        } else {
            "BACKSTOPPED — the rogue nf-free translator's wrap has a DIFFERENT common, so the fold's frozen-common verify_proof rejects it; every accepted burn enforces nf=h2(chain) and B3 is redundant via the nf-path"
        }
    );
    assert!(data.common.num_public_inputs > 0, "the rogue wrap must build a real circuit");
}
