//! Tests in-circuit digest reconstruction: Digest24Air rebuilds the transaction digest seed from the
//! raw first-word fields (fee_max, expiry_height) and the per-tx commitments, and its output equals the
//! native digest_w24::seed. This extracts fee_max and expiry from the signed digest so the fold can
//! weld realized fee <= fee_max and expiry >= height.
//!
//! A wrong fee_max or expiry must yield a different digest, so the reconstruction cannot verify against
//! the real signed seed. Run with --release: debug constraint checks panic on the negative cases.

use p3_field::AbstractField;
use p3_uni_stark::{prove, verify};
use specie_prover::air::digest24::{build_trace, public_inputs, Digest24Air, N_IN, N_OUT, PI_LEN};
use specie_prover::config::make_config;
use specie_prover::digest_w24::seed;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

fn word12(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_mul(2654435761).wrapping_add(i as u32) & 0x7FFF_FFFF | 1))
}

#[test]
fn digest_recon_native_binds_fee_and_expiry() {
    let c = Consts24::frozen();
    let c_in = [word12(10), word12(11)];
    let c_out = [word12(20), word12(21)];
    let (fee, expiry) = (100u64, 1_000_000u64);
    let base = seed(&c, &c_in, &c_out, fee, expiry, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));

    assert_ne!(seed(&c, &c_in, &c_out, fee + 1, expiry, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)), base, "fee_max binds dig");
    assert_ne!(seed(&c, &c_in, &c_out, fee, expiry + 1, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)), base, "expiry binds dig");
    assert_ne!(seed(&c, &[word12(99), c_in[1]], &c_out, fee, expiry, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)), base, "an input commitment binds dig");
    assert_ne!(seed(&c, &c_in, &[c_out[0], word12(99)], fee, expiry, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)), base, "an output commitment binds dig");
}

#[test]
fn digest_recon_air_matches_native() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let air = Digest24Air { c: c.clone() };
    let c_in = [word12(3), word12(5)];
    let c_out = [word12(7), word12(9)];
    let (fee, expiry) = (250_000u64, 987_654u64);

    let pis = public_inputs(&c, fee, expiry, &c_in, &c_out);
    assert_eq!(pis.len(), PI_LEN);
    let trace = build_trace(&c, fee, expiry, &c_in, &c_out, 2);
    let proof = prove(&cfg, &air, trace, &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "valid reconstruction must verify");

    let base = seed(&c, &c_in, &c_out, fee, expiry, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    let dig_off = specie_prover::air::digest24::PI_DIG;
    assert_eq!(&pis[dig_off..dig_off + 12], &base[..], "dig PI == native seed");

    let mut bad = pis.clone();
    bad[dig_off] += F::one();
    let p = prove(&cfg, &air, build_trace(&c, fee, expiry, &c_in, &c_out, 2), &bad);
    assert!(verify(&cfg, &air, &p, &bad).is_err(), "a wrong dig must be unprovable");

    let mut pis_fee = public_inputs(&c, fee + 7, expiry, &c_in, &c_out);
    pis_fee[dig_off..dig_off + 12].copy_from_slice(&base);
    let pf = prove(&cfg, &air, build_trace(&c, fee + 7, expiry, &c_in, &c_out, 2), &pis_fee);
    assert!(verify(&cfg, &air, &pf, &pis_fee).is_err(), "fee_max change must break the reconstructed dig");

    let mut pis_exp = public_inputs(&c, fee, expiry + 7, &c_in, &c_out);
    pis_exp[dig_off..dig_off + 12].copy_from_slice(&base);
    let pe = prove(&cfg, &air, build_trace(&c, fee, expiry + 7, &c_in, &c_out, 2), &pis_exp);
    assert!(verify(&cfg, &air, &pe, &pis_exp).is_err(), "expiry change must break the reconstructed dig");
}

#[test]
fn digest_recon_matches_worked_example_dig() {
    use specie_prover::hash::commitment_of_12;
    use specie_prover::tx_wire::{self, dig};
    let c = Consts24::frozen();
    let tx = tx_wire::worked_example();
    assert_eq!(tx.inputs.len(), N_IN);
    assert_eq!(tx.outputs.len(), N_OUT);

    let c_in: [Word12; N_IN] = core::array::from_fn(|i| {
        commitment_of_12(&c, tx.inputs[i].amount, &tx.inputs[i].owner, &tx.inputs[i].salt)
    });
    let c_out: [Word12; N_OUT] = core::array::from_fn(|j| {
        if j + 1 == N_OUT {
            specie_prover::digest_w24::change_word(&c, &tx.outputs[j].owner, &tx.outputs[j].salt)
        } else {
            commitment_of_12(&c, tx.outputs[j].amount, &tx.outputs[j].owner, &tx.outputs[j].salt)
        }
    });
    let recon = seed(&c, &c_in, &c_out, tx.fee_max, tx.expiry_height, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    assert_eq!(recon, dig(&c, &tx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap(), "reconstructed seed == tx_wire::dig(worked_example, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0))");
}
