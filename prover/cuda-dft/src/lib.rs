//! GPU-backed Poseidon2 Merkle layers for KoalaBear, the FRI/MMCS commitment hash used by both
//! provers: the Plonky3 PaddingFreeSponge<16,8,8> leaf hash plus TruncatedPermutation<2,8,16>
//! compression, width 16, with Specie's fixed constants.
//!
//! The single GPU entry point reports a CUDA status. The Rust wrappers return `None` on any GPU
//! failure (insufficient VRAM, allocation or copy error, kernel launch or execution error) so the
//! caller falls back to the CPU tree instead of committing an all-zero, unverifiable tree.
use core::ffi::c_int;
use p3_field::{AbstractField, PrimeField32};
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

extern "C" {
    fn gpu_merkle_layers(mat: *const u32, n: u32, width: u32, layers_out: *mut u32) -> c_int;
}

/// Builds all Merkle digest layers on the GPU (leaves first, root last); `None` on any GPU failure.
pub fn merkle_layers_raw(buf: &[u32], n: usize, w: usize) -> Option<Vec<Vec<[KoalaBear; 8]>>> {
    assert!(n >= 2 && n.is_power_of_two());
    let total = 8 * (2 * n - 1);
    let mut flat = vec![0u32; total];
    let rc = unsafe { gpu_merkle_layers(buf.as_ptr(), n as u32, w as u32, flat.as_mut_ptr()) };
    if rc != 0 {
        return None;
    }
    let mut layers = Vec::new();
    let mut off = 0usize;
    let mut cnt = n;
    loop {
        let layer: Vec<[KoalaBear; 8]> = (0..cnt)
            .map(|i| core::array::from_fn(|k| KoalaBear::from_canonical_u32(flat[off + i * 8 + k])))
            .collect();
        layers.push(layer);
        off += cnt * 8;
        if cnt == 1 {
            break;
        }
        cnt /= 2;
    }
    Some(layers)
}

/// Matrix convenience wrapper over `merkle_layers_raw`; `None` on GPU failure.
pub fn merkle_layers(mat: &RowMajorMatrix<KoalaBear>) -> Option<Vec<Vec<[KoalaBear; 8]>>> {
    let n = mat.height();
    let w = mat.width();
    assert!(n >= 2 && n.is_power_of_two(), "gpu merkle needs power-of-two height >= 2");
    let buf: Vec<u32> = mat.values.iter().map(|x| x.as_canonical_u32()).collect();
    merkle_layers_raw(&buf, n, w)
}
