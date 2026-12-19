//! Regression test for GHSA-f69f-5fx9-w9r9: FRI verify must reject mixed-height reduced openings
//! so lower-degree polynomials can never be rolled into `folded_eval` without fresh randomness.

use p3_challenger::{CanObserve, CanSample, CanSampleBits, FieldChallenger, GrindingChallenger};
use p3_commit::Mmcs;
use p3_field::AbstractField;
use p3_fri::{verifier::{self, FriError}, CommitPhaseProofStep, FriConfig, FriGenericConfig, FriProof, QueryProof};
use p3_koala_bear::KoalaBear;
use p3_matrix::Dimensions;

#[derive(Clone)]
struct DummyMmcs;

impl Mmcs<KoalaBear> for DummyMmcs {
    type ProverData<M> = ();
    type Commitment = ();
    type Proof = ();
    type Error = ();

    fn commit<M: p3_matrix::Matrix<KoalaBear>>(&self, _: Vec<M>) -> (Self::Commitment, Self::ProverData<M>) {
        ((), ())
    }
    fn open_batch<M: p3_matrix::Matrix<KoalaBear>>(&self, _: usize, _: &Self::ProverData<M>) -> (Vec<Vec<KoalaBear>>, Self::Proof) {
        (vec![], ())
    }
    fn get_matrices<'a, M: p3_matrix::Matrix<KoalaBear>>(&self, _: &'a Self::ProverData<M>) -> Vec<&'a M> {
        vec![]
    }
    fn verify_batch(&self, _: &Self::Commitment, _: &[Dimensions], _: usize, _: &[Vec<KoalaBear>], _: &Self::Proof) -> Result<(), Self::Error> {
        Ok(())
    }
}

struct DummyFriConfig;

impl FriGenericConfig<KoalaBear> for DummyFriConfig {
    type InputProof = ();
    type InputError = ();
    fn extra_query_index_bits(&self) -> usize { 0 }
    fn fold_row(&self, _: usize, _: usize, _: KoalaBear, _: impl Iterator<Item = KoalaBear>) -> KoalaBear {
        KoalaBear::zero()
    }
    fn fold_matrix<M: p3_matrix::Matrix<KoalaBear>>(&self, _: KoalaBear, _: M) -> Vec<KoalaBear> {
        vec![]
    }
}

#[derive(Clone, Default)]
struct DummyChallenger;

impl CanObserve<()> for DummyChallenger {
    fn observe(&mut self, _: ()) {}
}
impl CanObserve<KoalaBear> for DummyChallenger {
    fn observe(&mut self, _: KoalaBear) {}
}
impl CanSample<KoalaBear> for DummyChallenger {
    fn sample(&mut self) -> KoalaBear { KoalaBear::one() }
}
impl CanSampleBits<usize> for DummyChallenger {
    fn sample_bits(&mut self, _: usize) -> usize { 0 }
}
impl GrindingChallenger for DummyChallenger {
    type Witness = KoalaBear;
    fn grind(&mut self, _: usize) -> Self::Witness { KoalaBear::zero() }
    fn check_witness(&mut self, _: usize, _: Self::Witness) -> bool { true }
}
impl FieldChallenger<KoalaBear> for DummyChallenger {}

fn dummy_proof(n_phases: usize) -> FriProof<KoalaBear, DummyMmcs, KoalaBear, ()> {
    FriProof {
        commit_phase_commits: vec![(); n_phases],
        query_proofs: vec![QueryProof {
            input_proof: (),
            commit_phase_openings: (0..n_phases)
                .map(|_| CommitPhaseProofStep { sibling_value: KoalaBear::zero(), opening_proof: () })
                .collect(),
        }],
        final_poly: KoalaBear::zero(),
        pow_witness: KoalaBear::zero(),
    }
}

#[test]
fn fri_verify_rejects_mixed_height_and_non_top_reduced_openings() {
    let cfg = FriConfig { log_blowup: 2, num_queries: 1, proof_of_work_bits: 0, mmcs: DummyMmcs };
    let g = DummyFriConfig;
    let proof = dummy_proof(4); // log_max_height = 4 + 2 = 6

    // Single opening at top height (6) passes.
    let mut ch_ok = DummyChallenger;
    let ok = verifier::verify(&g, &cfg, &proof, &mut ch_ok, |_, _| Ok(vec![(6, KoalaBear::one())]));
    assert!(ok.is_ok(), "single top-height reduced opening must verify: {ok:?}");

    // Mixed heights (6 and 5) must be rejected (GHSA-f69f-5fx9-w9r9).
    let mut ch_mix = DummyChallenger;
    let mix = verifier::verify(&g, &cfg, &proof, &mut ch_mix, |_, _| {
        Ok(vec![(6, KoalaBear::one()), (5, KoalaBear::one())])
    });
    assert!(
        matches!(mix, Err(FriError::InvalidProofShape)),
        "mixed-height reduced openings must fail closed with InvalidProofShape, got {mix:?}",
    );

    // Lower-only height (5 != log_max_height 6) must also be rejected.
    let mut ch_low = DummyChallenger;
    let low = verifier::verify(&g, &cfg, &proof, &mut ch_low, |_, _| Ok(vec![(5, KoalaBear::one())]));
    assert!(
        matches!(low, Err(FriError::InvalidProofShape)),
        "non-top-height reduced opening must fail closed with InvalidProofShape, got {low:?}",
    );
}
