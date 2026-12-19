use core::cmp::Reverse;
use std::marker::PhantomData;

use p3_baby_bear::{BabyBear, DiffusionMatrixBabyBear};
use p3_challenger::{CanSampleBits, DuplexChallenger, FieldChallenger};
use p3_commit::ExtensionMmcs;
use p3_dft::{Radix2Dit, TwoAdicSubgroupDft};
use p3_field::extension::BinomialExtensionField;
use p3_field::{AbstractField, Field};
use p3_fri::{prover, verifier, FriConfig, TwoAdicFriGenericConfig};
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::util::reverse_matrix_index_bits;
use p3_matrix::Matrix;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_poseidon2::{Poseidon2, Poseidon2ExternalMatrixGeneral};
use p3_symmetric::{PaddingFreeSponge, TruncatedPermutation};
use p3_util::log2_strict_usize;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

type Val = BabyBear;
type Challenge = BinomialExtensionField<Val, 4>;

type Perm = Poseidon2<Val, Poseidon2ExternalMatrixGeneral, DiffusionMatrixBabyBear, 16, 7>;
type MyHash = PaddingFreeSponge<Perm, 16, 8, 8>;
type MyCompress = TruncatedPermutation<Perm, 2, 8, 16>;
type ValMmcs =
    MerkleTreeMmcs<<Val as Field>::Packing, <Val as Field>::Packing, MyHash, MyCompress, 8>;
type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
type Challenger = DuplexChallenger<Val, Perm, 16, 8>;
type MyFriConfig = FriConfig<ChallengeMmcs>;

fn get_ldt_for_testing<R: Rng>(rng: &mut R) -> (Perm, MyFriConfig) {
    let perm = Perm::new_from_rng_128(
        Poseidon2ExternalMatrixGeneral,
        DiffusionMatrixBabyBear::default(),
        rng,
    );
    let hash = MyHash::new(perm.clone());
    let compress = MyCompress::new(perm.clone());
    let mmcs = ChallengeMmcs::new(ValMmcs::new(hash, compress));
    let fri_config = FriConfig {
        log_blowup: 1,
        num_queries: 10,
        proof_of_work_bits: 8,
        mmcs,
    };
    (perm, fri_config)
}

fn run_fri_ldt<R: Rng>(rng: &mut R, deg_bits_list: &[usize]) -> Result<(), verifier::FriError<<ChallengeMmcs as p3_commit::Mmcs<Challenge>>::Error, ()>> {
    let (perm, fc) = get_ldt_for_testing(rng);
    let dft = Radix2Dit::default();

    let shift = Val::generator();

    let ldes: Vec<RowMajorMatrix<Val>> = deg_bits_list
        .iter()
        .map(|&deg_bits| {
            let evals = RowMajorMatrix::<Val>::rand_nonzero(rng, 1 << deg_bits, 16);
            let mut lde = dft.coset_lde_batch(evals, 1, shift);
            reverse_matrix_index_bits(&mut lde);
            lde
        })
        .collect();

    let (proof, p_sample) = {
        // Prover world
        let mut chal = Challenger::new(perm.clone());
        let alpha: Challenge = chal.sample_ext_element();

        let input: [_; 32] = core::array::from_fn(|log_height| {
            let matrices_with_log_height: Vec<&RowMajorMatrix<Val>> = ldes
                .iter()
                .filter(|m| log2_strict_usize(m.height()) == log_height)
                .collect();
            if matrices_with_log_height.is_empty() {
                None
            } else {
                let reduced: Vec<Challenge> = (0..(1 << log_height))
                    .map(|r| {
                        alpha
                            .powers()
                            .zip(matrices_with_log_height.iter().flat_map(|m| m.row(r)))
                            .map(|(alpha_pow, v)| alpha_pow * v)
                            .sum()
                    })
                    .collect();
                Some(reduced)
            }
        });

        let input: Vec<Vec<Challenge>> = input.into_iter().rev().flatten().collect();

        let log_max_height = log2_strict_usize(input[0].len());

        let proof = prover::prove(
            &TwoAdicFriGenericConfig::<Vec<(usize, Challenge)>, ()>(PhantomData),
            &fc,
            input.clone(),
            &mut chal,
            |idx| {
                // As our "input opening proof", just pass through the literal reduced openings.
                let mut ro = vec![];
                for v in &input {
                    let log_height = log2_strict_usize(v.len());
                    ro.push((log_height, v[idx >> (log_max_height - log_height)]));
                }
                ro.sort_by_key(|(lh, _)| Reverse(*lh));
                ro
            },
        );

        (proof, chal.sample_bits(8))
    };

    let mut v_challenger = Challenger::new(perm);
    let _alpha: Challenge = v_challenger.sample_ext_element();
    verifier::verify(
        &TwoAdicFriGenericConfig::<Vec<(usize, Challenge)>, ()>(PhantomData),
        &fc,
        &proof,
        &mut v_challenger,
        |_index, proof| Ok(proof.clone()),
    )?;

    assert_eq!(
        p_sample,
        v_challenger.sample_bits(8),
        "prover and verifier transcript have same state after FRI"
    );
    Ok(())
}

#[test]
fn test_fri_ldt() {
    // Single-height LDT verifies cleanly; multi-height LDT is rejected below (GHSA-f69f-5fx9-w9r9).
    for i in 0..4 {
        let mut rng = ChaCha20Rng::seed_from_u64(i);
        run_fri_ldt(&mut rng, &[8, 8, 8]).unwrap();
    }
}

#[test]
fn test_fri_ldt_rejects_multi_height() {
    let degrees: Vec<usize> = (3..10).collect();
    for i in 0..4 {
        let mut rng = ChaCha20Rng::seed_from_u64(i);
        let res = run_fri_ldt(&mut rng, &degrees);
        assert!(
            matches!(res, Err(verifier::FriError::InvalidProofShape)),
            "multi-height FRI reduced openings must be rejected with InvalidProofShape, got {res:?}",
        );
    }
}

#[test]
fn rejects_empty_commit_phase_openings_with_zero_final_poly() {
    let (perm, config) = get_ldt_for_testing(&mut ChaCha20Rng::seed_from_u64(0));
    // One declared round, the configured query count, and no authenticated input.
    // The verifier must reject the shape before it attempts to open any input.
    let proof = p3_fri::FriProof {
        commit_phase_commits: vec![[Val::zero(); 8].into()],
        query_proofs: (0..config.num_queries)
            .map(|_| p3_fri::QueryProof {
                input_proof: (),
                commit_phase_openings: vec![],
            })
            .collect(),
        final_poly: Challenge::zero(),
        pow_witness: Val::zero(),
    };
    let result = verifier::verify(
        &TwoAdicFriGenericConfig::<(), ()>(PhantomData),
        &config,
        &proof,
        &mut Challenger::new(perm),
        |_, _| panic!("malformed query reached input verification"),
    );
    assert!(matches!(result, Err(verifier::FriError::InvalidProofShape)));
}
