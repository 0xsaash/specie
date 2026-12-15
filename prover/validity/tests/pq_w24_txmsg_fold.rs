//! Checks the amortized in-circuit tx_message fold (the standalone core of the tx_message weld).
//! The threaded 16-step Merkle-Damgard fold must reproduce `multi_wots_batch24::tx_message`
//! bit-for-bit, and a wrong tx_message or seed public input must be unprovable because the last-row
//! weld pins the fold result. Run with `--release`.

use p3_field::AbstractField as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::air::txmsg_fold24::{build_trace, public_inputs, TxMsgFold24Air, PI_LEN, WIDTH};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};

fn seedw(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_mul(2654435761).wrapping_add(i as u32) & 0x7FFF_FFFF | 1))
}

#[test]
fn txmsg_fold_matches_native() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let height = 32usize;
    let air = TxMsgFold24Air { c: c.clone(), height };
    let seed = seedw(42);

    let pis = public_inputs(&c, &seed);
    assert_eq!(pis.len(), PI_LEN);
    assert_eq!(&pis[N2..N2 + N2], &tx_message(&c, &seed)[..], "tx_message == native");

    let trace = build_trace(&c, &seed, height);
    assert_eq!(trace.values.len(), height * WIDTH);
    let db = height.trailing_zeros() as usize;
    let air_ref = &air;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, air_ref, db).unwrap();
    let proof = prove_with_preprocessed(&cfg, air_ref, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, air_ref, &proof, &pis, Some(&vk)).is_ok(),
        "amortized tx_message must verify"
    );

    assert_ne!(tx_message(&c, &seedw(43)), tx_message(&c, &seed), "seed binds tx_message");

    let mut bad = pis.clone();
    bad[N2] += F::one();
    let p = prove_with_preprocessed(&cfg, air_ref, build_trace(&c, &seed, height), &bad, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, air_ref, &p, &bad, Some(&vk)).is_err(), "wrong tx_message unprovable");

    let mut bad2 = pis.clone();
    bad2[0] += F::one();
    let p2 = prove_with_preprocessed(&cfg, air_ref, build_trace(&c, &seed, height), &bad2, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, air_ref, &p2, &bad2, Some(&vk)).is_err(), "wrong seed unprovable");
}
