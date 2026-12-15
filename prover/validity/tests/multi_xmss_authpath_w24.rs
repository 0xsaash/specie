//! Test for the batched XMSS auth-path AIR. `multi_xmss_authpath` folds N2 WOTS public-key
//! leaves up `h` tree levels to N2 XMSS roots in one proof. It exposes a leaf-set digest (which
//! matches the owner-set digest of the batched WOTS public-key AIR) and a root-set digest (which
//! matches the block owner digest). The public inputs have constant size in N2.
//! The test checks trace digests against the native ones, proves and verifies, and checks that a
//! tampered root-set digest is rejected. Run with --release.

use p3_field::AbstractField;
use p3_uni_stark::{check_constraints, prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::multi_xmss_authpath24::{self as ma, MultiXmssAuthPathAir};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2_w24::{Consts24, Word12, F};
use specie_prover::xmss_w24::KpSeed;
mod common;

fn nd(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

#[test]
fn v3_multi_xmss_authpath_set_digests() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x_A11C);
    let h = 4usize;
    let n = 3usize;
    let leaves: Vec<Word12> = (0..n).map(|_| nd(&mut r)).collect();
    let leaf_indices: Vec<u32> = (0..n).map(|_| r.random::<u32>() % (1 << h)).collect();
    let kps: Vec<KpSeed> = (0..n).map(|_| core::array::from_fn(|_| F::new(r.random::<u32>()))).collect();
    let auths: Vec<Vec<Word12>> = (0..n).map(|_| (0..h).map(|_| nd(&mut r)).collect()).collect();

    let (lsd, rsd, roots) = ma::set_digests(&c, h, &leaves, &leaf_indices, &kps, &auths);
    let (trace, lsd2, rsd2, roots2) = ma::build_trace(&c, h, &leaves, &leaf_indices, &kps, &auths);
    assert_eq!((lsd, rsd, &roots), (lsd2, rsd2, &roots2), "build_trace digests/roots == native");

    let group = h.next_power_of_two();
    let air = MultiXmssAuthPathAir { c: c.clone(), h, n };
    let db = (n * group).next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = ma::public_inputs(&lsd, &rsd);
    let trace_c = trace.clone();
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
            "multi_xmss_authpath proof (N2={n}, h={h}) must verify");

    let mut bad = pis.clone();
    bad[specie_prover::poseidon2_w24::N2] += F::one();
    let rejected = common::constraint_rejects(&air, &trace_c, &bad);
    assert!(rejected, "tampered root-set digest must be rejected");
}
