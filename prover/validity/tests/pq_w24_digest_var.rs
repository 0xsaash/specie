//! Tests variable-shape in-circuit digest reconstruction as used by the production fold.
//! DigestVar24Air folds a variable number of commitments, selected by real-flags, in one fixed-width
//! AIR, and its output equals the native digest_w24::seed at every shape up to the maximum.
//! Negative cases: a wrong digest, fee or expiry is unprovable, and the real-flag and count constraints
//! reject a forged flag layout. Run with --release: debug constraint checks panic on the negatives.

use p3_field::AbstractField;
use p3_uni_stark::{prove, verify};
use specie_prover::air::digest_var24::{build_trace, public_inputs, DigestVar24Air, M, MAX_IN, PI_LEN};
use specie_prover::config::make_config;
use specie_prover::digest_w24::seed;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_mul(2654435761).wrapping_add(i as u32) & 0x7FFF_FFFF | 1))
}

fn slots(n_in: usize, n_out: usize) -> [Word12; M] {
    let mut c = [ZERO12; M];
    for k in 0..n_in {
        c[k] = w(100 + k as u32);
    }
    for k in 0..n_out {
        c[MAX_IN + k] = w(200 + k as u32);
    }
    c
}

fn shape_verifies(c24: &Consts24, fee: u64, expiry: u64, n_in: usize, n_out: usize) -> bool {
    let cfg = make_config();
    let air = DigestVar24Air { c: c24.clone() };
    let c = slots(n_in, n_out);
    let pis = public_inputs(c24, fee, expiry, n_in, n_out, &c);
    assert_eq!(pis.len(), PI_LEN);
    let proof = prove(&cfg, &air, build_trace(c24, fee, expiry, n_in, n_out, &c, 2), &pis);
    verify(&cfg, &air, &proof, &pis).is_ok()
}

#[test]
fn digest_var_matches_native_all_shapes() {
    let c24 = Consts24::frozen();
    let (fee, expiry) = (100u64, 1_000_000u64);
    for (ni, no) in [(1, 1), (2, 2), (1, 3), (4, 3), (4, 4), (3, 1)] {
        assert!(shape_verifies(&c24, fee, expiry, ni, no), "{ni}-in/{no}-out reconstructs + verifies");
        let c = slots(ni, no);
        let cin: Vec<Word12> = (0..ni).map(|k| c[k]).collect();
        let cout: Vec<Word12> = (0..no).map(|k| c[MAX_IN + k]).collect();
        let pis = public_inputs(&c24, fee, expiry, ni, no, &c);
        let dig_base = specie_prover::air::digest_var24::PI_DIG;
        assert_eq!(&pis[dig_base..dig_base + 12], &seed(&c24, &cin, &cout, fee, expiry, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0))[..], "dig == native seed {ni}/{no}");
    }
    let c = slots(4, 4);
    let d22 = {
        let cin: Vec<Word12> = (0..2).map(|k| c[k]).collect();
        let cout: Vec<Word12> = (0..2).map(|k| c[MAX_IN + k]).collect();
        seed(&c24, &cin, &cout, 100, 1_000_000, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0))
    };
    let d44 = {
        let cin: Vec<Word12> = (0..4).map(|k| c[k]).collect();
        let cout: Vec<Word12> = (0..4).map(|k| c[MAX_IN + k]).collect();
        seed(&c24, &cin, &cout, 100, 1_000_000, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0))
    };
    assert_ne!(d22, d44, "n_in/n_out are length-prefixed into dig");
}

#[test]
fn digest_var_non_vacuous() {
    let cfg = make_config();
    let c24 = Consts24::frozen();
    let air = DigestVar24Air { c: c24.clone() };
    let (fee, expiry, ni, no) = (250_000u64, 987_654u64, 2, 3);
    let c = slots(ni, no);
    let pis = public_inputs(&c24, fee, expiry, ni, no, &c);
    let dig_base = specie_prover::air::digest_var24::PI_DIG;

    assert!(shape_verifies(&c24, fee, expiry, ni, no), "baseline verifies");

    let mut bad = pis.clone();
    bad[dig_base] += F::one();
    let p = prove(&cfg, &air, build_trace(&c24, fee, expiry, ni, no, &c, 2), &bad);
    assert!(verify(&cfg, &air, &p, &bad).is_err(), "wrong dig unprovable");

    let mut pf = public_inputs(&c24, fee + 7, expiry, ni, no, &c);
    pf[dig_base..dig_base + 12].copy_from_slice(&pis[dig_base..dig_base + 12]);
    let pp = prove(&cfg, &air, build_trace(&c24, fee + 7, expiry, ni, no, &c, 2), &pf);
    assert!(verify(&cfg, &air, &pp, &pf).is_err(), "fee change breaks the reconstructed dig");

    let mut pe = public_inputs(&c24, fee, expiry + 7, ni, no, &c);
    pe[dig_base..dig_base + 12].copy_from_slice(&pis[dig_base..dig_base + 12]);
    let pp = prove(&cfg, &air, build_trace(&c24, fee, expiry + 7, ni, no, &c, 2), &pe);
    assert!(verify(&cfg, &air, &pp, &pe).is_err(), "expiry change breaks the reconstructed dig");
}

#[test]
fn digest_var_flag_and_count_binding() {
    use specie_prover::air::digest_var24::WIDTH;
    let cfg = make_config();
    let c24 = Consts24::frozen();
    let air = DigestVar24Air { c: c24.clone() };
    let (fee, expiry, ni, no) = (100u64, 1_000_000u64, 2, 2);
    let c = slots(ni, no);
    let pis = public_inputs(&c24, fee, expiry, ni, no, &c);

    let mut t = build_trace(&c24, fee, expiry, ni, no, &c, 2);
    let real1 = specie_prover::air::digest_var24::REAL_COL + 1;
    for r in 0..2 {
        t.values[r * WIDTH + real1] = F::zero();
    }
    let p = prove(&cfg, &air, t, &pis);
    assert!(verify(&cfg, &air, &p, &pis).is_err(), "n_in != Σ real-flags must be unprovable");

    let mut t2 = build_trace(&c24, fee, expiry, ni, no, &c, 2);
    let real0 = specie_prover::air::digest_var24::REAL_COL;
    for r in 0..2 {
        t2.values[r * WIDTH + real0] = F::zero();
    }
    let p2 = prove(&cfg, &air, t2, &pis);
    assert!(verify(&cfg, &air, &p2, &pis).is_err(), "non-monotone real-flags must be unprovable");
}
