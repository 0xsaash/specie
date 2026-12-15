//! Tests for XMSS over WOTS+ (RFC 8391 structure) with the Poseidon2-KoalaBear tweakable hash.
//! Covers native keygen, sign and verify with negatives, fixed-seed known-answer tests (root and
//! leaves 0, 1 and 2^h-1), BDS traversal against a full-tree oracle, and the wallet state layer
//! (monotonic index, multi-device reservation, exhaustion, restore guard).
//! Also proves the in-circuit auth-path AIR with real proofs: negatives must be unprovable and the
//! circuit root must equal the native root byte for byte.

mod common;
use p3_field::{AbstractField, PrimeField32};
use p3_uni_stark::{
    prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2_w24::{Consts24, Word12, F, N2};
use specie_prover::wots_w24::{compress_pk, chain, CHAINS, L};
use specie_prover::xmss_w24::{
    self, keygen, keygen_parallel, sign, verify, wots_kp_for_leaf, wots_sk, Bds, KpSeed, Wallet,
    WalletError,
};

fn nd(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }
fn hex(w: &Word12) -> String { w.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect() }
fn fixed_kp(seed: u32) -> KpSeed { core::array::from_fn(|i| F::new(seed.wrapping_add(i as u32) | 1)) }

fn digits_for(tag: u32) -> [u32; CHAINS] {
    core::array::from_fn(|i| (tag.wrapping_mul(2654435761).wrapping_add(i as u32)) % (L as u32 + 1))
}

/// Native sign/verify round trip; every tampered input must fail verification.
#[test]
fn v3_xmss_native_roundtrip() {
    let c = Consts24::frozen();
    let h = 4usize;
    let mut r = SmallRng::seed_from_u64(2026);
    let sk_seed = nd(&mut r);
    let kp = fixed_kp(7);
    let x = keygen(&c, h, sk_seed, kp);

    let leaf = 5u32;
    let digits = digits_for(11);
    let sig = sign(&c, &x, leaf, &digits);
    assert!(verify(&c, &x.root, &sig, &digits), "honest signature must verify");

    let mut wd = digits; wd[0] = (wd[0] + 1) % (L as u32 + 1);
    assert!(!verify(&c, &x.root, &sig, &wd), "wrong digits must fail");

    let mut fk = sig.kp; fk[0] += F::one();
    let sig_fk = xmss_w24::Signature { kp: fk, ..clone_sig(&sig) };
    assert!(!verify(&c, &x.root, &sig_fk, &digits), "foreign kp_seed must fail");

    let sig_li = xmss_w24::Signature { leaf_index: leaf ^ 1, ..clone_sig(&sig) };
    assert!(!verify(&c, &x.root, &sig_li, &digits), "wrong leaf_index must fail");

    let mut bad_auth = sig.auth.clone(); bad_auth[0][0] += F::one();
    let sig_ap = xmss_w24::Signature { auth: bad_auth, ..clone_sig(&sig) };
    assert!(!verify(&c, &x.root, &sig_ap, &digits), "tampered auth path must fail");

    let mut bad_sigma = sig.sigma; bad_sigma[0][0] += F::one();
    let sig_sg = xmss_w24::Signature { sigma: bad_sigma, ..clone_sig(&sig) };
    assert!(!verify(&c, &x.root, &sig_sg, &digits), "forged sigma must fail");

    let mut bad_root = x.root; bad_root[0] += F::one();
    assert!(!verify(&c, &bad_root, &sig, &digits), "wrong root must fail");

    for leaf in [0u32, 1, 7, (1u32 << h) - 1] {
        let s = sign(&c, &x, leaf, &digits);
        assert!(verify(&c, &x.root, &s, &digits), "leaf {leaf} must verify under the shared root");
    }
}

fn clone_sig(s: &xmss_w24::Signature) -> xmss_w24::Signature {
    xmss_w24::Signature { leaf_index: s.leaf_index, sigma: s.sigma, auth: s.auth.clone(), kp: s.kp }
}

/// BDS traversal yields auth paths identical to the full-tree recompute, and signatures verify.
#[test]
fn v3_xmss_bds_matches_oracle() {
    let c = Consts24::frozen();
    let digits = digits_for(123);
    for (h, k) in [(4usize, 2usize), (6, 2), (6, 4), (8, 2)] {
        let sk_seed: Word12 = core::array::from_fn(|i| F::new((i as u32 + 1) * (h as u32 + 7)));
        let kp = fixed_kp(0x9e + h as u32);
        let oracle = keygen(&c, h, sk_seed, kp);
        let mut bds = Bds::new(&c, h, k, sk_seed, kp);
        assert_eq!(bds.root, oracle.root, "BDS root must equal the oracle root (h={h}, k={k})");
        for leaf in 0..(1u64 << h) {
            assert_eq!(bds.leaf_idx, leaf, "BDS cursor is monotonic");
            let want = oracle.auth_path(&c, leaf as usize);
            assert_eq!(bds.current_auth(), &want[..], "BDS auth path must match oracle at leaf {leaf} (h={h},k={k})");
            let sig = bds.sign(&digits);
            assert_eq!(sig.leaf_index as u64, leaf);
            assert!(verify(&c, &oracle.root, &sig, &digits), "BDS signature at leaf {leaf} must verify (h={h},k={k})");
        }
    }
}

/// Parallel keygen produces the same root and leaves as serial keygen.
#[test]
fn v3_xmss_keygen_parallel_identical() {
    let c = Consts24::frozen();
    let h = 10usize;
    let sk_seed: Word12 = core::array::from_fn(|i| F::new(i as u32 + 3));
    let kp = fixed_kp(77);
    let a = keygen(&c, h, sk_seed, kp);
    let b = keygen_parallel(&c, h, sk_seed, kp);
    assert_eq!(a.root, b.root, "parallel keygen root must equal serial");
    assert_eq!(a.leaves, b.leaves, "parallel keygen leaves must equal serial");
}

/// Pins the root and boundary leaf public keys for a fixed seed.
#[test]
fn v3_xmss_kat() {
    let c = Consts24::frozen();
    let h = 4usize;
    let sk_seed: Word12 = core::array::from_fn(|i| F::new(i as u32 + 1));
    let kp = fixed_kp(0x1234);
    let x = keygen(&c, h, sk_seed, kp);

    let lp0 = xmss_w24::wots_leaf_pk(&c, &x.sk_seed, &x.kp, 0);
    let lp1 = xmss_w24::wots_leaf_pk(&c, &x.sk_seed, &x.kp, 1);
    let lpz = xmss_w24::wots_leaf_pk(&c, &x.sk_seed, &x.kp, (1u32 << h) - 1);
    assert_eq!(hex(&lp0), hex(&x.leaves[0]), "leaf-pk(0) must equal stored leaf 0");
    assert_eq!(hex(&lp1), hex(&x.leaves[1]));
    assert_eq!(hex(&lpz), hex(&x.leaves[(1usize << h) - 1]));
    let root_hex = hex(&x.root);
    println!("XMSS h={h} root = {root_hex}");
    println!("leaf0={} leafZ={}", hex(&lp0), hex(&lpz));

    assert_eq!(root_hex, KAT_ROOT_H4, "XMSS root KAT must be stable");
    assert_eq!(hex(&lp0), KAT_LEAF0_H4);
    assert_eq!(hex(&lpz), KAT_LEAFZ_H4);

    let digits = digits_for(42);
    for leaf in [0u32, 1, (1u32 << h) - 1] {
        let s = sign(&c, &x, leaf, &digits);
        assert!(verify(&c, &x.root, &s, &digits), "KAT leaf {leaf} sign/verify");
    }
}

const KAT_ROOT_H4: &str = "356fe7b212412ec93a0133c67a1f8152732ebe6d37a1274e288dc6e15d520b5268376bfa00b942d10f4a56aa4ac754c0";
const KAT_LEAF0_H4: &str = "7a23c1064d9f6cc019abdfd728b8573506b8b4451406652c7123370d5239e5115ffac5997b864d420b5d1a67473d05e1";
const KAT_LEAFZ_H4: &str = "6a0351fb155a9b52707555f20ca750176741fb732cd5f69f652489c164af457c2ce2927601a532f57555bd8d2af93528";

/// Leaf public key and leaf compression agree.
#[test]
fn v3_xmss_leaf_pk_consistent() {
    let c = Consts24::frozen();
    let sk_seed: Word12 = core::array::from_fn(|i| F::new(100 + i as u32));
    let kp = fixed_kp(9);
    let leaf = 3u32;
    let sk = wots_sk(&c, &sk_seed, leaf);
    let ends: [Word12; CHAINS] = { let wkp = wots_kp_for_leaf(&c, &kp, leaf); core::array::from_fn(|i| chain(&c, &sk[i], &wkp, i as u32, 0, L as u32)) };
    let lp = { let wkp = wots_kp_for_leaf(&c, &kp, leaf); compress_pk(&c, &ends, &wkp) };
    assert_eq!(lp, xmss_w24::wots_leaf_pk(&c, &sk_seed, &kp, leaf));
}

/// Wallet state: monotonic index, exhaustion, range reservation, restore regression guard.
#[test]
fn v3_xmss_wallet() {
    let h = 4usize;

    let mut w = Wallet::reserve(h, 0, 3).unwrap();
    assert_eq!(w.next_index(), Ok(0));
    assert_eq!(w.next_index(), Ok(1));
    assert!(w.is_low(1), "1 left ⇒ low");
    assert_eq!(w.next_index(), Ok(2));
    assert_eq!(w.next_index(), Err(WalletError::Exhausted), "range exhausted");

    let d0 = Wallet::reserve_device(h, 4, 0).unwrap();
    let d1 = Wallet::reserve_device(h, 4, 1).unwrap();
    let d3 = Wallet::reserve_device(h, 4, 3).unwrap();
    assert_eq!((d0.range_start, d0.range_end), (0, 4));
    assert_eq!((d1.range_start, d1.range_end), (4, 8));
    assert_eq!((d3.range_start, d3.range_end), (12, 16), "last device gets the remainder up to 2^h");
    assert!(d0.range_end <= d1.range_start, "device ranges must be disjoint");
    assert_eq!(Wallet::reserve_device(h, 4, 4), Err(WalletError::RangeInvalid), "device_id out of range");

    let ok = Wallet::restore(h, 0, 16, 9, 7).unwrap();
    assert_eq!(ok.next, 9, "backup ahead of chain resumes at backup");
    assert_eq!(
        Wallet::restore(h, 0, 16, 5, 8),
        Err(WalletError::IndexRegression { backup_next: 5, observed_next: 8 }),
        "a stale backup (behind the chain) must be flagged as index regression",
    );
    assert_eq!(Wallet::restore(h, 0, 16, 17, 0), Err(WalletError::RangeInvalid));
}

/// Real proof that a leaf folds to the root; wrong root, index, sibling or kp_seed is unprovable.
#[test]
fn v3_xmss_authpath_sound() {
    use specie_prover::air::xmss_authpath24 as ap;
    let cfg = make_config();
    let c = Consts24::frozen();
    let h = 4usize;
    let mut r = SmallRng::seed_from_u64(7777);
    let sk_seed = nd(&mut r);
    let kp = fixed_kp(31);
    let x = keygen(&c, h, sk_seed, kp);

    let leaf = 6u32;
    let leaf_pk = x.leaves[leaf as usize];
    let auth = x.auth_path(&c, leaf as usize);
    let (trace, root) = ap::build_trace(&c, h, &leaf_pk, leaf, &kp, &auth);
    assert_eq!(root, x.root, "circuit auth-path root must equal the native XMSS root");

    let pis = |lp: &Word12, li: u32, k: &KpSeed, rt: &Word12| -> Vec<F> {
        let mut v = lp.to_vec();
        v.push(F::new(li));
        v.extend_from_slice(k);
        v.extend_from_slice(rt);
        v
    };

    let air = ap::XmssAuthPathAir { c: c.clone(), h };
    let db = h.next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();

    let good = pis(&leaf_pk, leaf, &kp, &root);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &good, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &proof, &good, Some(&vk)).is_ok(), "valid auth path must verify");

    let rebuild = || ap::build_trace(&c, h, &leaf_pk, leaf, &kp, &auth).0;

    let outcome = |trace, pis: &Vec<F>| -> common::Outcome {
        common::constraint_outcome(&air, &trace, pis)
    };
    common::assert_proves("non-vacuity: the VALID auth path MUST hold every constraint", outcome(rebuild(), &good));

    let mut bad = good.clone(); *bad.last_mut().unwrap() += F::one();
    common::assert_constraint_rejected("wrong root must be unprovable", outcome(rebuild(), &bad));

    let mut bad_li = good.clone(); bad_li[N2] += F::one();
    common::assert_constraint_rejected("wrong leaf_index must be unprovable", outcome(rebuild(), &bad_li));

    let mut bad_kp = good.clone(); bad_kp[N2 + 1] += F::one();
    common::assert_constraint_rejected("foreign kp_seed must be unprovable", outcome(rebuild(), &bad_kp));

    let mut bad_auth = auth.clone(); bad_auth[1][0] += F::one();
    let (t_bad, _) = ap::build_trace(&c, h, &leaf_pk, leaf, &kp, &bad_auth);
    common::assert_constraint_rejected("tampered sibling must be unprovable", outcome(t_bad, &good));
}

/// Full-height (ignored by default) native/circuit check against a pinned root and boundary leaf.
#[test]
fn v3_xmss_real_consensus_height_kat_and_circuit() {
    use specie_prover::air::xmss_authpath24 as ap;
    use specie_prover::xmss_w24::H;
    let c = Consts24::frozen();
    assert_eq!(H, 16, "consensus tree height changed — update the KATs and the wallet spec too");
    let sk_seed: Word12 = core::array::from_fn(|i| F::new(i as u32 + 1));
    let kp = fixed_kp(0x58_4d);
    let t = std::time::Instant::now();
    let x = keygen_parallel(&c, H, sk_seed, kp);
    println!("H={H} parallel keygen: {:.1}s, root = {}", t.elapsed().as_secs_f64(), hex(&x.root));
    assert_eq!(hex(&x.root), KAT_ROOT_H_CONSENSUS, "real consensus-height root must match the pinned KAT");

    let leaf = (1u32 << H) - 1;
    let leaf_pk = x.leaves[leaf as usize];
    let auth = x.auth_path(&c, leaf as usize);
    let (trace, root) = ap::build_trace(&c, H, &leaf_pk, leaf, &kp, &auth);
    assert_eq!(root, x.root, "circuit fold of the REAL h=20 auth path must equal the real root");

    let cfg = make_config();
    let mut pis = leaf_pk.to_vec(); pis.push(F::new(leaf));
    pis.extend_from_slice(&kp); pis.extend_from_slice(&root);
    let air = ap::XmssAuthPathAir { c: c.clone(), h: H };
    let db = H.next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
            "the REAL h=20 auth path must verify in-circuit");
}

const KAT_ROOT_H_CONSENSUS: &str = "5b4fc0734c322cfd674a51d9469f3332651bc24f727878c92d44ece55889fae15d71184f6ee9ba826d14ff5e0212c82c";

/// Auth-path AIR at consensus height with padded rows; a wrong leaf_index is unprovable.
#[test]
fn v3_xmss_authpath_consensus_height() {
    use specie_prover::air::xmss_authpath24 as ap;
    use specie_prover::xmss_w24::H;
    let cfg = make_config();
    let c = Consts24::frozen();
    assert_eq!(H, 16, "consensus tree height changed — update the KATs and the wallet spec too");
    let mut r = SmallRng::seed_from_u64(2020);
    let leaf_pk = nd(&mut r);
    let leaf_index: u32 = (1u32 << H) - 1;
    let kp = fixed_kp(20);
    let auth: Vec<Word12> = (0..H).map(|_| nd(&mut r)).collect();
    let (trace, root) = ap::build_trace(&c, H, &leaf_pk, leaf_index, &kp, &auth);

    let mut pis = leaf_pk.to_vec(); pis.push(F::new(leaf_index));
    pis.extend_from_slice(&kp); pis.extend_from_slice(&root);
    let air = ap::XmssAuthPathAir { c: c.clone(), h: H };
    let db = H.next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(), "h=20 auth path must verify");

    let rebuild = || ap::build_trace(&c, H, &leaf_pk, leaf_index, &kp, &auth).0;
    let outcome = |trace, p: &Vec<F>| -> common::Outcome {
        common::constraint_outcome(&air, &trace, p)
    };
    common::assert_proves("non-vacuity: the valid h=16 auth path MUST hold every constraint", outcome(rebuild(), &pis));

    let mut bad = pis.clone(); bad[N2] -= F::one();
    common::assert_constraint_rejected("wrong leaf_index at h=20 must be unprovable", outcome(rebuild(), &bad));
}

/// Bds::load refuses a state whose stackusage sum differs from the stack length.
#[test]
fn bds_load_rejects_inflated_stackusage_v1_crash() {
    let c = Consts24::frozen();
    let sk: Word12 = core::array::from_fn(|i| F::new(i as u32 + 1));
    let kp = fixed_kp(0x77);
    let h = 6usize;
    let mut bds = Bds::new(&c, h, 2, sk, kp);
    for _ in 0..7 { bds.advance(); }
    let good = bds.save();
    assert!(Bds::load(&c, &good).is_some(), "control: the genuine state loads");

    let off = 149 + 96 * h;
    let mut bad = good.clone();
    let inflated = u32::from_le_bytes(bad[off..off + 4].try_into().unwrap()).wrapping_add(99);
    bad[off..off + 4].copy_from_slice(&inflated.to_le_bytes());
    assert_ne!(bad, good, "the mutation must actually change a byte");
    assert!(
        Bds::load(&c, &bad).is_none(),
        "a state with sum(stackusage) != stack_len MUST be rejected (crash guard)"
    );
}
