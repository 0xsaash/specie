//! FRI/STARK configuration for the fold: type aliases, dev and production FRI parameters,
//! and the p3 config builder used by the in-circuit membership verifier.
//! The production FRI triple is the PROD_* constants here; the native block STARK in
//! validity/src/config.rs uses a separate configuration, so the two must not be conflated.
//! The FRI mode is chosen by `set_fri_mode` (a thread-safe atomic) or, failing that, by the
//! SPECIE_FOLD_PROD environment variable; `fri_params()` returns the active triple.

use std::collections::BTreeMap;
use std::time::Instant;

use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_challenger::{
    CanObserve, CanSample, CanSampleBits, DuplexChallenger, FieldChallenger, GrindingChallenger,
};
use p3_commit::{ExtensionMmcs, PolynomialSpace, TwoAdicMultiplicativeCoset};
use p3_dft::Radix2DitParallel;
use p3_field::extension::BinomialExtensionField;
use p3_field::{AbstractExtensionField, AbstractField, Field, TwoAdicField};
use p3_fri::{FriConfig, TwoAdicFriPcs};
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixView};
use p3_matrix::stack::VerticalPair;
use p3_matrix::Matrix;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{CryptographicPermutation, PaddingFreeSponge, Permutation, TruncatedPermutation};
use p3_uni_stark::{
    get_log_quotient_degree, get_symbolic_constraints, prove, verify, Entry, StarkConfig,
    SymbolicExpression, VerifierConstraintFolder,
};

use plonky2::hash::hash_types::RichField;
use plonky2::hash::hashing::PlonkyPermutation;
use plonky2::hash::poseidon2_koalabear::{permute16, Poseidon2KoalaBearHash, Poseidon31Permutation};
use plonky2::iop::ext_target::ExtensionTarget;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::plonk::config::{AlgebraicHasher, Poseidon2KoalaBearConfig};


use crate::*;


/// The width-16 Poseidon2 permutation over KoalaBear used for all inner hashing.
#[derive(Clone, Copy, Debug)]
pub struct SpeciePerm16;
impl Permutation<[KoalaBear; 16]> for SpeciePerm16 {
    fn permute_mut(&self, input: &mut [KoalaBear; 16]) { permute16(input); }
}
impl CryptographicPermutation<[KoalaBear; 16]> for SpeciePerm16 {}

pub type Val = KoalaBear;
pub type Perm = SpeciePerm16;
pub type MyHash = PaddingFreeSponge<Perm, 16, 8, 8>;
pub type MyCompress = TruncatedPermutation<Perm, 2, 8, 16>;
pub type ValMmcs = MerkleTreeMmcs<Val, Val, MyHash, MyCompress, 8>;
pub type Challenge = BinomialExtensionField<Val, 4>;
pub type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
pub type Challenger = DuplexChallenger<Val, Perm, 16, 8>;
pub type Dft = Radix2DitParallel;
pub type Pcs = TwoAdicFriPcs<Val, Dft, ValMmcs, ChallengeMmcs>;
pub type MyConfig = StarkConfig<Pcs, Challenge, Challenger>;


// Outer recursion degree only: Challenge, Challenge2 and the native block STARK are
// separate fields and must be changed deliberately, not together.
/// Extension degree of the outer plonky2 recursion; sets its challenge field p^D.
pub const D: usize = 8;
pub const NHO: usize = 8;
pub type EF = BinomialExtensionField<KoalaBear, D>;
pub type C = Poseidon2KoalaBearConfig;
pub type Hgb = Poseidon2KoalaBearHash;

pub type Val2 = KoalaBear;
pub type Perm2 = SpeciePerm16;
pub type MyHash2 = PaddingFreeSponge<Perm2, 16, 8, 8>;
pub type MyCompress2 = TruncatedPermutation<Perm2, 2, 8, 16>;
#[cfg(not(feature = "gpu"))]
pub type ValMmcs2 = MerkleTreeMmcs<Val2, Val2, MyHash2, MyCompress2, 8>;

#[cfg(feature = "gpu")]
use p3_commit::Mmcs as _CudaMmcs2Trait;
#[cfg(feature = "gpu")]
type InnerMmcs2 = MerkleTreeMmcs<Val2, Val2, MyHash2, MyCompress2, 8>;
#[cfg(feature = "gpu")]
#[derive(Clone)]
pub struct CudaMmcs2 {
    inner: InnerMmcs2,
}
#[cfg(feature = "gpu")]
impl CudaMmcs2 {
    pub fn new(hash: MyHash2, compress: MyCompress2) -> Self {
        Self { inner: InnerMmcs2::new(hash, compress) }
    }
}
#[cfg(feature = "gpu")]
impl p3_commit::Mmcs<Val2> for CudaMmcs2 {
    type ProverData<M> = p3_merkle_tree::MerkleTree<Val2, Val2, M, 8>;
    type Commitment = p3_symmetric::Hash<Val2, Val2, 8>;
    type Proof = Vec<[Val2; 8]>;
    type Error = <InnerMmcs2 as p3_commit::Mmcs<Val2>>::Error;
    fn commit<M: p3_matrix::Matrix<Val2>>(
        &self,
        inputs: Vec<M>,
    ) -> (Self::Commitment, Self::ProverData<M>) {
        let gpu_on = std::env::var("SPECIE_GPU_MERKLE").map(|v| v != "0").unwrap_or(true);
        if gpu_on && inputs.len() == 1 && inputs[0].height() >= 2 && inputs[0].height().is_power_of_two() {
            let h = inputs[0].height();
            let w = inputs[0].width();
            let mut buf = vec![0u32; h * w];
            {
                use rayon::prelude::*;
                buf.par_chunks_mut(w).enumerate().for_each(|(r, chunk)| {
                    for (c, x) in inputs[0].row(r).enumerate() {
                        chunk[c] = p3_field::PrimeField32::as_canonical_u32(&x);
                    }
                });
            }
            if let Some(layers) = cuda_dft::merkle_layers_raw(&buf, h, w) {
                let root: [Val2; 8] = layers[layers.len() - 1][0];
                let tree = p3_merkle_tree::MerkleTree::from_digest_layers(inputs, layers);
                return (root.into(), tree);
            }
        }
        self.inner.commit(inputs)
    }
    fn open_batch<M: p3_matrix::Matrix<Val2>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<M>,
    ) -> (Vec<Vec<Val2>>, Self::Proof) {
        self.inner.open_batch(index, prover_data)
    }
    fn get_matrices<'a, M: p3_matrix::Matrix<Val2>>(
        &self,
        prover_data: &'a Self::ProverData<M>,
    ) -> Vec<&'a M> {
        self.inner.get_matrices(prover_data)
    }
    fn verify_batch(
        &self,
        commit: &Self::Commitment,
        dimensions: &[p3_matrix::Dimensions],
        index: usize,
        opened_values: &[Vec<Val2>],
        proof: &Self::Proof,
    ) -> Result<(), Self::Error> {
        self.inner
            .verify_batch(commit, dimensions, index, opened_values, proof)
    }
}
#[cfg(feature = "gpu")]
pub type ValMmcs2 = CudaMmcs2;
/// Extension degree of the in-circuit p3 membership verifier's challenge field.
pub const D_INNER: usize = 8;
pub type Challenge2 = BinomialExtensionField<Val2, D_INNER>;
pub type ChallengeMmcs2 = ExtensionMmcs<Val2, Challenge2, ValMmcs2>;
pub type Challenger2 = DuplexChallenger<Val2, Perm2, 16, 8>;
pub type Dft2 = Radix2DitParallel;
pub type Pcs2 = TwoAdicFriPcs<Val2, Dft2, ValMmcs2, ChallengeMmcs2>;
pub type MyConfig2 = StarkConfig<Pcs2, Challenge2, Challenger2>;

// Dev FRI triple (this and the next two constants); production uses the PROD_* values.
pub const LOG_BLOWUP: usize = 2;
pub const NUM_QUERIES: usize = 28;
pub const POW_BITS: usize = 8;
/// Production FRI log2 blowup (blowup 16); PROD_* form the production triple.
pub const PROD_LOG_BLOWUP: usize = 4;
pub const PROD_NUM_QUERIES: usize = 57;
pub const PROD_POW_BITS: usize = 16;

static FOLD_FRI_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// Selects the FRI mode once per process (0 = production, 1 = dev), overriding the environment.
/// Returns `Ok(())` on first selection or an idempotent repeat, and `Err(existing_mode)` if a
/// conflicting mode was already frozen so callers cannot silently diverge from cached common data.
#[must_use = "handle a conflicting FRI mode error instead of ignoring it"]
pub fn set_fri_mode(fri_mode: u32) -> Result<(), u32> {
    let want: u8 = if fri_mode == 0 { 2 } else { 1 };
    match FOLD_FRI_OVERRIDE.compare_exchange(
        0,
        want,
        std::sync::atomic::Ordering::SeqCst,
        std::sync::atomic::Ordering::SeqCst,
    ) {
        Ok(_) => Ok(()),
        Err(cur) if cur == want => Ok(()),
        Err(cur) => Err(if cur == 2 { 0 } else { 1 }),
    }
}

/// Returns the FRI mode in effect now: 0 = production, 1 = dev.
pub fn active_fri_mode() -> u32 {
    match FOLD_FRI_OVERRIDE.load(std::sync::atomic::Ordering::SeqCst) {
        2 => 0,
        1 => 1,
        _ => {
            if std::env::var("SPECIE_FOLD_PROD").as_deref() == Ok("1") {
                0
            } else {
                1
            }
        }
    }
}

// Consumers must read the blowup from here, not LOG_BLOWUP, or a production proof
// gets a dev-shaped in-circuit verifier.
/// Returns (log_blowup, num_queries, pow_bits) for the active FRI mode, freezing the mode on
/// first use so later `set_fri_mode` calls cannot diverge from cached OnceLock derivations.
pub fn fri_params() -> (usize, usize, usize) {
    let cur = FOLD_FRI_OVERRIDE.load(std::sync::atomic::Ordering::SeqCst);
    let mode = if cur == 2 {
        0
    } else if cur == 1 {
        1
    } else {
        let env_mode = if std::env::var("SPECIE_FOLD_PROD").as_deref() == Ok("1") { 0 } else { 1 };
        let _ = set_fri_mode(env_mode);
        active_fri_mode()
    };
    if mode == 0 {
        (PROD_LOG_BLOWUP, PROD_NUM_QUERIES, PROD_POW_BITS)
    } else {
        (LOG_BLOWUP, NUM_QUERIES, POW_BITS)
    }
}

/// GPU Merkle callback handed to plonky2; returns None on GPU error so it uses the CPU tree.
#[cfg(feature = "gpu")]
pub fn gpu_merkle_cb(flat: &[u32], n: usize, w: usize) -> Option<Vec<Vec<[u32; 8]>>> {
    let layers = cuda_dft::merkle_layers_raw(flat, n, w)?;
    Some(
        layers
            .iter()
            .map(|layer| {
                layer
                    .iter()
                    .map(|d| core::array::from_fn(|i| p3_field::PrimeField32::as_canonical_u32(&d[i])))
                    .collect()
            })
            .collect(),
    )
}

/// Builds the membership-verifier p3 config with the active FRI parameters.
pub fn make_config2() -> MyConfig2 {
    make_config2_with_pow_bits(fri_params().2)
}

/// Like make_config2 but with the grinding bits overridden.
pub fn make_config2_with_pow_bits(proof_of_work_bits: usize) -> MyConfig2 {
    #[cfg(feature = "gpu")]
    let _ = plonky2::hash::merkle_tree::GPU_MERKLE_CB.set(gpu_merkle_cb);
    let perm = SpeciePerm16;
    let hash = MyHash2::new(perm);
    let compress = MyCompress2::new(perm);
    let val_mmcs = ValMmcs2::new(hash, compress);
    let challenge_mmcs = ChallengeMmcs2::new(val_mmcs.clone());
    let dft = Dft2 {};
    let (log_blowup, num_queries, _) = fri_params();
    let fri_config = FriConfig {
        log_blowup,
        num_queries,
        proof_of_work_bits,
        mmcs: challenge_mmcs,
    };
    let pcs = Pcs2::new(dft, val_mmcs, fri_config);
    MyConfig2::new(pcs, Challenger2::new(perm))
}

#[cfg(test)]
mod fri_mode_abi_tests {
    use super::*;
    #[test]
    fn active_fri_mode_agrees_with_fri_params() {
        let prod_triple = (PROD_LOG_BLOWUP, PROD_NUM_QUERIES, PROD_POW_BITS);
        assert_eq!(
            active_fri_mode() == 0,
            fri_params() == prod_triple,
            "active_fri_mode()==0 (prod) must iff fri_params() is the prod triple"
        );
    }
}
