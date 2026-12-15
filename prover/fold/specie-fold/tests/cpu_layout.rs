//! Checks the plonky2 GPU-Merkle code paths on the CPU, with no GPU and no `gpu` feature.
//! A callback builds the Merkle layers with plonky2's own leaf hash and two-to-one compression, so the
//! tree built through the GPU path (`gpu_fill`, `new_gpu`, the digests/cap reinterpret) must equal the
//! ordinary CPU tree. When FORCE_NONE is set the callback reports failure, which exercises the
//! `Err(leaves)` return and the CPU rebuild from the handed-back leaves. Call counters prove the gate
//! fired, so the equality checks cannot pass vacuously through the CPU path. Runs in ordinary CI.
//!
//! The test sets environment variables with `std::env::set_var`, which is safe in edition 2021 and
//! needs `unsafe` in edition 2024.
use p3_field::{AbstractField, PrimeField32};
use p3_koala_bear::KoalaBear;
use plonky2::hash::hash_types::HashOut;
use plonky2::hash::merkle_tree::{MerkleTree, GPU_MERKLE_CB};
use plonky2::hash::poseidon2_koalabear::Poseidon2KoalaBearHash;
use plonky2::plonk::config::Hasher;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

type H = Poseidon2KoalaBearHash;

static FORCE_NONE: AtomicBool = AtomicBool::new(false);
static CB_CALLS: AtomicUsize = AtomicUsize::new(0);

fn cb(flat: &[u32], n: usize, w: usize) -> Option<Vec<Vec<[u32; 8]>>> {
    CB_CALLS.fetch_add(1, Ordering::Relaxed);
    if FORCE_NONE.load(Ordering::Relaxed) {
        return None;
    }
    let to_u32 =
        |h: &HashOut<KoalaBear, 8>| -> [u32; 8] { core::array::from_fn(|i| h.elements[i].as_canonical_u32()) };
    let mut cur: Vec<HashOut<KoalaBear, 8>> = (0..n)
        .map(|r| {
            let row: Vec<KoalaBear> =
                (0..w).map(|c| KoalaBear::from_canonical_u32(flat[r * w + c])).collect();
            <H as Hasher<KoalaBear>>::hash_or_noop(&row)
        })
        .collect();
    let mut layers = vec![cur.iter().map(to_u32).collect::<Vec<_>>()];
    while cur.len() > 1 {
        cur = cur
            .chunks(2)
            .map(|p| <H as Hasher<KoalaBear>>::two_to_one(p[0], p[1]))
            .collect();
        layers.push(cur.iter().map(to_u32).collect());
    }
    Some(layers)
}

#[test]
fn gpu_path_and_fallback_match_cpu_without_gpu() {
    let _ = GPU_MERKLE_CB.set(cb);
    for &(log_n, w, cap_h) in &[(10usize, 20usize, 3usize), (12, 63, 4), (14, 100, 3)] {
        let n = 1usize << log_n;
        let leaves: Vec<Vec<KoalaBear>> = (0..n)
            .map(|r| {
                (0..w)
                    .map(|c| {
                        KoalaBear::from_canonical_u32(
                            (((r * w + c) as u64 * 2654435761 + 11) % 2130706433) as u32,
                        )
                    })
                    .collect()
            })
            .collect();

        std::env::set_var("SPECIE_GPU_MERKLE", "0");
        let n0 = CB_CALLS.load(Ordering::Relaxed);
        let cpu = MerkleTree::<KoalaBear, H>::new(leaves.clone(), cap_h);
        assert_eq!(CB_CALLS.load(Ordering::Relaxed), n0, "callback fired on the env=0 run — gate leaked");

        std::env::set_var("SPECIE_GPU_MERKLE", "1");
        FORCE_NONE.store(false, Ordering::Relaxed);
        let n1 = CB_CALLS.load(Ordering::Relaxed);
        let gpu_path = MerkleTree::<KoalaBear, H>::new(leaves.clone(), cap_h);
        assert_eq!(CB_CALLS.load(Ordering::Relaxed), n1 + 1,
            "GPU success path did not call the callback — gate not firing, assertion is vacuous");

        FORCE_NONE.store(true, Ordering::Relaxed);
        let n2 = CB_CALLS.load(Ordering::Relaxed);
        let fallback = MerkleTree::<KoalaBear, H>::new(leaves.clone(), cap_h);
        assert_eq!(CB_CALLS.load(Ordering::Relaxed), n2 + 1,
            "fallback path did not call the callback — gate not firing");

        assert_eq!(gpu_path.digests, cpu.digests, "GPU-path digests_buf mismatch log_n={log_n}");
        assert_eq!(gpu_path.cap.0, cpu.cap.0, "GPU-path cap mismatch log_n={log_n}");
        assert_eq!(
            fallback.digests, cpu.digests,
            "fallback digests mismatch log_n={log_n} (leaves not returned intact?)"
        );
        assert_eq!(fallback.cap.0, cpu.cap.0, "fallback cap mismatch log_n={log_n}");
    }
    println!("gpu_fill layout AND Err(leaves) CPU-fallback both == CPU tree (no GPU)");
}
