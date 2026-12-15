//! Checks that the inline XMSS auth-path region of the block trace folds to the native root.
//! The coin owner is the XMSS root, so the region's fold must equal what `xmss_w24` computes.
//! A mismatch would commit blocks to owners that no wallet or C++ validator can reproduce.
//! Covers the fold at several leaf positions, binding of the leaf index, the region's row layout
//! inside a block trace, and the stored permutation blocks against a direct recomputation.

#![recursion_limit = "256"]
use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_wots24::{fill_xmss_region, XMSS_BASE, XMSS_REGION};
use specie_prover::poseidon2_w24::{Consts24, Word12, F};
use specie_prover::wots_w24::CHAINS;
use specie_prover::xmss_w24::{keygen_parallel, KpSeed as XKp, H};

fn fold_via_region(c: &Consts24, leaf_pk: &Word12, leaf_index: u32, kpx: &XKp, auth: &[Word12]) -> Word12 {
    let stride = XMSS_BASE + XMSS_REGION;
    let mut v = vec![F::zero(); (CHAINS + H) * stride];
    fill_xmss_region(&mut v, stride, 0, c, leaf_pk, leaf_index, kpx, auth)
}

#[test]
fn inline_region_folds_to_the_native_root() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x5eed);
    let sk_seed: Word12 = core::array::from_fn(|i| F::new(i as u32 + 1));
    let kpx: XKp = core::array::from_fn(|_| F::new(r.random::<u32>() | 1));

    let x = keygen_parallel(&c, H, sk_seed, kpx);

    for &leaf in &[0u32, 1, (1u32 << H) / 3, (1u32 << H) - 1] {
        let auth = x.auth_path(&c, leaf as usize);
        let leaf_pk = x.leaves[leaf as usize];
        let got = fold_via_region(&c, &leaf_pk, leaf, &kpx, &auth);
        assert_eq!(got, x.root, "inline region must fold leaf {leaf} to the native XMSS root");
    }
}

#[test]
fn inline_region_binds_the_leaf_index() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xb1d);
    let sk_seed: Word12 = core::array::from_fn(|i| F::new(i as u32 + 7));
    let kpx: XKp = core::array::from_fn(|_| F::new(r.random::<u32>() | 1));
    let x = keygen_parallel(&c, H, sk_seed, kpx);

    let leaf = 12345u32;
    let auth = x.auth_path(&c, leaf as usize);
    let leaf_pk = x.leaves[leaf as usize];
    assert_eq!(fold_via_region(&c, &leaf_pk, leaf, &kpx, &auth), x.root);

    assert_ne!(
        fold_via_region(&c, &leaf_pk, leaf ^ 1, &kpx, &auth),
        x.root,
        "a wrong leaf_index must NOT reproduce the root"
    );
}

/// Region filled in a block-trace layout reaches the native root and touches only its own rows.
#[test]
fn inline_region_lands_at_the_right_rows_in_a_block_trace() {
    use specie_prover::air::block_wots24::{XMSS_BASE, XMSS_REGION};
    use specie_prover::air::multi_wots_batch24 as mb;

    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xb10c);
    let sk_seed: Word12 = core::array::from_fn(|i| F::new(i as u32 + 3));
    let kpx: XKp = core::array::from_fn(|_| F::new(r.random::<u32>() | 1));
    let x = keygen_parallel(&c, H, sk_seed, kpx);

    let leaf = 777u32;
    let auth = x.auth_path(&c, leaf as usize);
    let leaf_pk = x.leaves[leaf as usize];

    let stride = XMSS_BASE + XMSS_REGION;
    let mut v = vec![F::zero(); (mb::GROUP) * stride];
    let root = specie_prover::air::block_wots24::fill_xmss_region(
        &mut v, stride, 0, &c, &leaf_pk, leaf, &kpx, &auth,
    );
    assert_eq!(root, x.root, "in-trace fold must reach the native root");

    for row in 0..mb::GROUP {
        let touched = (XMSS_BASE..stride).any(|cc| v[row * stride + cc] != F::zero());
        let expected = (CHAINS..CHAINS + H).contains(&row);
        assert_eq!(touched, expected, "row {row}: region written = {touched}, expected {expected}");
    }
}

/// Stored permutation blocks equal perm_block of their committed inputs, read column by column.
#[test]
fn region_perm_block_equals_perm_block_of_its_committed_input() {
    use specie_prover::air::block_wots24::XMSS_BASE;
    use specie_prover::poseidon2_w24::{perm_block, pend_out, PB2, W2, N2 as NN};

    const A_NODE: usize = 0;
    const A_SIB: usize = A_NODE + NN;
    const A_BIT: usize = A_SIB + NN;
    const A_GIDX: usize = A_BIT + 1;
    const A_PIDX: usize = A_GIDX + 1;
    const A_KPX: usize = A_PIDX + 1;
    const A_IN: usize = A_KPX + 4;
    const A_IPERM: usize = A_IN + W2;
    const A_OPERM: usize = A_IPERM + PB2;

    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xda7a);
    let sk_seed: Word12 = core::array::from_fn(|i| F::new(i as u32 + 5));
    let kpx: XKp = core::array::from_fn(|_| F::new(r.random::<u32>() | 1));
    let x = keygen_parallel(&c, H, sk_seed, kpx);
    let leaf = 4242u32;
    let auth = x.auth_path(&c, leaf as usize);
    let leaf_pk = x.leaves[leaf as usize];

    let stride = XMSS_BASE + XMSS_REGION;
    let mut v = vec![F::zero(); (CHAINS + H) * stride];
    let root = specie_prover::air::block_wots24::fill_xmss_region(
        &mut v, stride, 0, &c, &leaf_pk, leaf, &kpx, &auth,
    );
    assert_eq!(root, x.root);

    let b = CHAINS * stride + XMSS_BASE;
    let a_in: [F; W2] = core::array::from_fn(|i| v[b + A_IN + i]);
    let (want_blk, want_out) = perm_block(&c, &a_in);

    let got_blk: Vec<F> = (0..PB2).map(|i| v[b + A_IPERM + i]).collect();
    assert_eq!(got_blk.as_slice(), &want_blk[..], "A_IPERM must equal perm_block(A_IN)");

    let got_out: [F; NN] = core::array::from_fn(|i| v[b + A_IPERM + pend_out(i)]);
    assert_eq!(got_out, want_out, "embedded perm output must match perm_block's returned output");

    let mut oin = [F::zero(); W2];
    oin[..NN].copy_from_slice(&want_out);
    oin[NN] = F::new(specie_prover::xmss_w24::DOM_TREE);
    oin[NN + 1] = v[b + 0 * 0];
    oin[NN + 1] = F::zero();
    oin[NN + 2] = v[b + A_PIDX];
    for k in 0..4 { oin[NN + 3 + k] = v[b + A_KPX + k]; }
    let (want_o, _) = perm_block(&c, &oin);
    let got_o: Vec<F> = (0..PB2).map(|i| v[b + A_OPERM + i]).collect();
    assert_eq!(got_o.as_slice(), &want_o[..], "A_OPERM must equal perm_block(inner_out ‖ tweak)");
}
