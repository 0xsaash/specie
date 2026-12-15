//! Tests the in-circuit width-24 WOTS+ endpoint AIR, the unforgeability core of the signature check.
//! The AIR proves `e = chain^{L-d}(sigma)` at N2=12 with the digit `d` committed and the hash tweaks
//! bound to the absolute chain positions. For every digit d in [0, L] the proof must verify and match
//! the native endpoint, and a proof with a wrong endpoint public input must be rejected.
//! Run with `--release`.

use p3_field::AbstractField;
use p3_uni_stark::{prove, verify};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::wots_endpoint24::{build_trace, endpoint, WotsEndpointAir};
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};
use specie_prover::wots_w24::{KpSeed, KP, L};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

#[test]
fn w24_wots_endpoint_verifies_each_digit() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = WotsEndpointAir { c: c.clone() };
    let mut r = SmallRng::seed_from_u64(0x24_E9);
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let chain_i = 7u32;

    for d in 0..=L {
        let sigma = nd12(&mut r);
        let e = endpoint(&c, &sigma, d, &kp, chain_i);

        let mut pis: Vec<F> = sigma.to_vec();
        pis.push(F::new(d as u32));
        pis.push(F::new(chain_i));
        pis.extend_from_slice(&kp);
        pis.extend_from_slice(&e);

        let proof = prove(&cfg, &air, build_trace(&c, &sigma, d, &kp, chain_i, 2), &pis);
        assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "d={d}: valid width-24 endpoint must verify");

        let mut bad = pis.clone();
        bad[N2 + 2 + KP] += F::one();
        let p2 = prove(&cfg, &air, build_trace(&c, &sigma, d, &kp, chain_i, 2), &bad);
        assert!(verify(&cfg, &air, &p2, &bad).is_err(), "d={d}: wrong endpoint must be unprovable");
    }
}
