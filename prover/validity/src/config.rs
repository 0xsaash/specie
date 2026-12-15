//! STARK configuration for the native block proof: FRI polynomial commitment over KoalaBear,
//! Poseidon2 Merkle commitments, and a duplex-sponge Fiat-Shamir challenger.
//!
//! The Merkle/transcript permutation is Specie's frozen width-16 Poseidon2 wrapped as a Plonky3
//! `Permutation` (`SpeciePerm16`), with scalar, NEON, AVX2 and AVX-512 packed variants that give
//! identical outputs. This hash is non-consensus: it only has to agree between prover and verifier.
//! The consensus state-tree hash is the width-24 `poseidon2_w24::hash_two_n12`.
//! FRI folds with arity 2, which affects proof size and format but not consensus.
//! With the `gpu` feature the trace-commit Merkle tree is built on the GPU, byte-identical to the CPU.

use p3_challenger::DuplexChallenger;
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::extension::BinomialExtensionField;
use p3_fri::{FriConfig, TwoAdicFriPcs};
use p3_koala_bear::KoalaBear;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{CryptographicPermutation, PaddingFreeSponge, Permutation, TruncatedPermutation};
use p3_uni_stark::StarkConfig;

pub type Val = KoalaBear;
type Challenge = BinomialExtensionField<Val, 4>;

/// Specie's frozen width-16 Poseidon2 as a Plonky3 permutation; non-consensus.
#[derive(Clone, Copy, Debug)]
pub struct SpeciePerm16;
impl Permutation<[KoalaBear; 16]> for SpeciePerm16 {
    fn permute_mut(&self, input: &mut [KoalaBear; 16]) {
        crate::poseidon2::permute16(input);
    }
}
impl CryptographicPermutation<[KoalaBear; 16]> for SpeciePerm16 {}

#[cfg(target_arch = "aarch64")]
impl Permutation<[p3_koala_bear::PackedKoalaBearNeon; 16]> for SpeciePerm16 {
    fn permute_mut(&self, input: &mut [p3_koala_bear::PackedKoalaBearNeon; 16]) {
        crate::poseidon2::permute16_packed(input);
    }
}
#[cfg(target_arch = "aarch64")]
impl CryptographicPermutation<[p3_koala_bear::PackedKoalaBearNeon; 16]> for SpeciePerm16 {}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(all(feature = "simd-avx512", target_feature = "avx512f"))))]
impl Permutation<[p3_koala_bear::PackedKoalaBearAVX2; 16]> for SpeciePerm16 {
    fn permute_mut(&self, input: &mut [p3_koala_bear::PackedKoalaBearAVX2; 16]) {
        crate::poseidon2::permute16_packed(input);
    }
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(all(feature = "simd-avx512", target_feature = "avx512f"))))]
impl CryptographicPermutation<[p3_koala_bear::PackedKoalaBearAVX2; 16]> for SpeciePerm16 {}

#[cfg(all(target_arch = "x86_64", feature = "simd-avx512", target_feature = "avx512f"))]
impl Permutation<[p3_koala_bear::PackedKoalaBearAVX512; 16]> for SpeciePerm16 {
    fn permute_mut(&self, input: &mut [p3_koala_bear::PackedKoalaBearAVX512; 16]) {
        crate::poseidon2::permute16_packed(input);
    }
}
#[cfg(all(target_arch = "x86_64", feature = "simd-avx512", target_feature = "avx512f"))]
impl CryptographicPermutation<[p3_koala_bear::PackedKoalaBearAVX512; 16]> for SpeciePerm16 {}

pub type Perm = SpeciePerm16;
type MyHash = PaddingFreeSponge<Perm, 16, 8, 8>;
type MyCompress = TruncatedPermutation<Perm, 2, 8, 16>;
#[cfg(not(feature = "gpu"))]
type ValMmcs = MerkleTreeMmcs<Val, Val, MyHash, MyCompress, 8>;

#[cfg(feature = "gpu")]
use p3_commit::Mmcs as _BlockMmcsTrait;
#[cfg(feature = "gpu")]
type InnerBlockMmcs = MerkleTreeMmcs<Val, Val, MyHash, MyCompress, 8>;
#[cfg(feature = "gpu")]
#[derive(Clone)]
pub struct CudaMmcs {
    inner: InnerBlockMmcs,
}
#[cfg(feature = "gpu")]
impl CudaMmcs {
    pub fn new(hash: MyHash, compress: MyCompress) -> Self {
        Self { inner: InnerBlockMmcs::new(hash, compress) }
    }
}
#[cfg(feature = "gpu")]
impl p3_commit::Mmcs<Val> for CudaMmcs {
    type ProverData<M> = p3_merkle_tree::MerkleTree<Val, Val, M, 8>;
    type Commitment = p3_symmetric::Hash<Val, Val, 8>;
    type Proof = Vec<[Val; 8]>;
    type Error = <InnerBlockMmcs as p3_commit::Mmcs<Val>>::Error;
    fn commit<M: p3_matrix::Matrix<Val>>(
        &self,
        inputs: Vec<M>,
    ) -> (Self::Commitment, Self::ProverData<M>) {
        let gpu_on = std::env::var("SPECIE_GPU_MERKLE").map(|v| v != "0").unwrap_or(true);
        if gpu_on
            && inputs.len() == 1
            && inputs[0].height() >= 2
            && inputs[0].height().is_power_of_two()
        {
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
                let root: [Val; 8] = layers[layers.len() - 1][0];
                let tree = p3_merkle_tree::MerkleTree::from_digest_layers(inputs, layers);
                return (root.into(), tree);
            }
        }
        self.inner.commit(inputs)
    }
    fn open_batch<M: p3_matrix::Matrix<Val>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<M>,
    ) -> (Vec<Vec<Val>>, Self::Proof) {
        self.inner.open_batch(index, prover_data)
    }
    fn get_matrices<'a, M: p3_matrix::Matrix<Val>>(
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
        opened_values: &[Vec<Val>],
        proof: &Self::Proof,
    ) -> Result<(), Self::Error> {
        self.inner.verify_batch(commit, dimensions, index, opened_values, proof)
    }
}
#[cfg(feature = "gpu")]
type ValMmcs = CudaMmcs;

type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
type Dft = Radix2DitParallel;
pub type Challenger = DuplexChallenger<Val, Perm, 16, 8>;
type Pcs = TwoAdicFriPcs<Val, Dft, ValMmcs, ChallengeMmcs>;
pub type V3Config = StarkConfig<Pcs, Challenge, Challenger>;

/// A fresh Fiat-Shamir challenger with an empty transcript.
pub fn make_challenger() -> Challenger {
    Challenger::new(SpeciePerm16)
}

pub fn make_config() -> V3Config {
    make_config_blowup(1)
}

pub const PROD_LOG_BLOWUP: usize = 1;
// Blowup 2 with 216 queries keeps the proven soundness of blowup 4 with 108 queries,
// at about half the prover cost; extra queries cost proof size, not prove time.
pub const PROD_NUM_QUERIES: usize = 216;
pub const PROD_POW_BITS: usize = 16;

/// The production block-proof FRI config; mainnet proving must use it.
pub fn make_config_production() -> V3Config {
    make_fri_config(PROD_LOG_BLOWUP, PROD_NUM_QUERIES, PROD_POW_BITS)
}

/// FRI config with an explicit blowup; a dev/benchmark helper, not the production config.
pub fn make_config_blowup(log_blowup: usize) -> V3Config {
    make_fri_config(log_blowup, 100, 16)
}

fn make_fri_config(log_blowup: usize, num_queries: usize, proof_of_work_bits: usize) -> V3Config {
    let perm = SpeciePerm16;
    let hash = MyHash::new(perm);
    let compress = MyCompress::new(perm);
    let val_mmcs = ValMmcs::new(hash, compress);
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());
    let dft = Dft::default();
    let fri_config = FriConfig { log_blowup, num_queries, proof_of_work_bits, mmcs: challenge_mmcs };
    let pcs = Pcs::new(dft, val_mmcs, fri_config);
    V3Config::new(pcs, make_challenger())
}

#[cfg(all(test, feature = "gpu"))]
mod cuda_mmcs_tests {
    use super::*;
    use p3_commit::Mmcs;
    use p3_field::AbstractField;
    use p3_matrix::dense::RowMajorMatrix;

    #[test]
    fn cuda_mmcs_commit_matches_cpu() {
        let gpu = CudaMmcs::new(MyHash::new(SpeciePerm16), MyCompress::new(SpeciePerm16));
        let cpu = InnerBlockMmcs::new(MyHash::new(SpeciePerm16), MyCompress::new(SpeciePerm16));
        for &(h, w) in &[(1024usize, 60usize), (4096, 100), (8192, 135)] {
            let vals: Vec<Val> = (0..h * w)
                .map(|i| Val::from_canonical_u32(((i as u64 * 2654435761 + 1) % 2130706433) as u32))
                .collect();
            let m = RowMajorMatrix::new(vals, w);
            unsafe { std::env::set_var("SPECIE_GPU_MERKLE", "1") };
            let (g_root, g_data) = gpu.commit(vec![m.clone()]);
            let (c_root, c_data) = cpu.commit(vec![m]);
            assert_eq!(g_root, c_root, "CudaMmcs root != CPU root at h={h} w={w}");

            let idx = h / 3;
            let dims = [p3_matrix::Dimensions { width: w, height: h }];
            let (g_opened, g_proof) = gpu.open_batch(idx, &g_data);
            let (c_opened, c_proof) = cpu.open_batch(idx, &c_data);
            gpu.verify_batch(&g_root, &dims, idx, &g_opened, &g_proof)
                .expect("GPU-built tree opening verifies");
            assert_eq!(g_opened, c_opened, "opened values differ at h={h} w={w}");
            assert_eq!(g_proof, c_proof, "merkle proof differs (from_digest_layers layers wrong)");
        }
        println!("CudaMmcs::commit == CPU tree (root + an opened proof, byte-identical)");
    }
}
