//! Checks that the GPU Merkle tree build is byte-identical to the CPU build.
//!
//! Compares the cap and the full digest buffer. FRI openings read the digests, so equal digests give
//! correct openings and verifying proofs without running a prove.
//! Requires the `gpu` feature (CUDA) and a GPU host: `cargo test --features gpu --test gpu_p2_tree`.
#![cfg(feature = "gpu")]
use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use plonky2::hash::merkle_tree::{MerkleTree, GPU_MERKLE_CB};
use plonky2::hash::poseidon2_koalabear::Poseidon2KoalaBearHash;

#[test]
fn gpu_tree_matches_cpu_full() {
    let _ = GPU_MERKLE_CB.set(specie_fold::config::gpu_merkle_cb);
    for &(log_n, width, cap_height) in &[(12usize, 100usize, 4usize), (14usize, 180usize, 3usize)] {
        let n = 1usize << log_n;
        let leaves: Vec<Vec<KoalaBear>> = (0..n)
            .map(|r| {
                (0..width)
                    .map(|c| {
                        KoalaBear::from_canonical_u32(
                            (((r * width + c) as u64 * 2654435761 + 7) % 2130706433) as u32,
                        )
                    })
                    .collect()
            })
            .collect();
        std::env::set_var("SPECIE_GPU_MERKLE", "0");
        let cpu = MerkleTree::<KoalaBear, Poseidon2KoalaBearHash>::new(leaves.clone(), cap_height);
        std::env::set_var("SPECIE_GPU_MERKLE", "1");
        let gpu = MerkleTree::<KoalaBear, Poseidon2KoalaBearHash>::new(leaves.clone(), cap_height);
        assert_eq!(cpu.cap.0, gpu.cap.0, "cap mismatch log_n={log_n}");
        assert_eq!(cpu.digests.len(), gpu.digests.len(), "digests len mismatch");
        assert_eq!(
            cpu.digests, gpu.digests,
            "DIGESTS mismatch log_n={log_n} (openings would break)"
        );
    }
    println!("GPU MerkleTree == CPU MerkleTree (full digests_buf + cap, byte-identical)");
}
