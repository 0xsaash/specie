//! Test for the merged batched spend-owner AIR. It covers the full per-spend derivation, from
//! chain ends to the owner (public key) to the XMSS root, for N2 spends in one proof, and
//! exposes an owner-set digest, a root-set digest and an ends-set digest.
//! The test checks that these digests equal the ones the separate WOTS and XMSS auth-path
//! derivations produce on identical data, then proves and verifies. A tampered root-set
//! digest public input must be rejected. Run with --release.

use p3_field::AbstractField;
use p3_uni_stark::{check_constraints, prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::multi_spend_owner24::{self as ms, MultiSpendOwnerAir};
use specie_prover::air::multi_xmss_authpath24 as ma;
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2_w24::{Consts24, Word12, F};
use specie_prover::wots_w24::{self as wots, KpSeed as WKp, CHAINS};
use specie_prover::xmss_w24::KpSeed as XKp;
mod common;

fn nd(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

#[test]
fn v3_multi_spend_owner() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x_5DE0);
    let h = 4usize;
    let n = 3usize;
    let ends_per_sig: Vec<[Word12; CHAINS]> = (0..n).map(|_| core::array::from_fn(|_| nd(&mut r))).collect();
    let kw: Vec<WKp> = (0..n).map(|_| core::array::from_fn(|_| F::new(r.random::<u32>()))).collect();
    let kx: Vec<XKp> = (0..n).map(|_| core::array::from_fn(|_| F::new(r.random::<u32>()))).collect();
    let leaf_indices: Vec<u32> = (0..n).map(|_| r.random::<u32>() % (1 << h)).collect();
    let auths: Vec<Vec<Word12>> = (0..n).map(|_| (0..h).map(|_| nd(&mut r)).collect()).collect();

    let (osd, rsd, esd, roots) = ms::set_digests(&c, h, &ends_per_sig, &kw, &leaf_indices, &kx, &auths);
    let (trace, osd2, rsd2, esd2, roots2) = ms::build_trace(&c, h, &ends_per_sig, &kw, &leaf_indices, &kx, &auths);
    assert_eq!((osd, rsd, esd, &roots), (osd2, rsd2, esd2, &roots2), "build_trace digests/roots == native");

    let owners: Vec<Word12> = ends_per_sig.iter().zip(kw.iter()).map(|(e, k)| wots::compress_pk(&c, e, k)).collect();
    let mp_osd = {
        let mut d = specie_prover::poseidon2_w24::ZERO12;
        for o in &owners { d = specie_prover::poseidon2_w24::hash_two_n12(&c, &d, o); }
        d
    };
    let (ma_lsd, ma_rsd, ma_roots) = ma::set_digests(&c, h, &owners, &leaf_indices, &kx, &auths);
    assert_eq!(osd, mp_osd, "owner-set digest == native h2-fold over owners");
    assert_eq!(osd, ma_lsd, "owner-set == multi_xmss_authpath leaf-set (same owners)");
    assert_eq!((rsd, &roots), (ma_rsd, &ma_roots), "root-set/roots == multi_xmss_authpath");
    let mut esd_ref = specie_prover::poseidon2_w24::ZERO12;
    for e in &ends_per_sig { esd_ref = specie_prover::poseidon2_w24::hash_two_n12(&c, &esd_ref, &specie_prover::air::wots_pk24::ends_digest(&c, e)); }
    assert_eq!(esd, esd_ref, "ends-set digest == fold over wots_pk ends-digests");

    let air = MultiSpendOwnerAir { c: c.clone(), h, n };
    let db = (n * ms::GROUP).next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = ms::public_inputs(&osd, &rsd, &esd);
    let trace_c = trace.clone();
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
            "multi_spend_owner proof (N2={n}, h={h}) must verify");

    let mut bad = pis.clone();
    bad[specie_prover::poseidon2_w24::N2] += F::one();
    let rejected = common::constraint_rejects(&air, &trace_c, &bad);
    assert!(rejected, "tampered root-set digest must be rejected");
}
