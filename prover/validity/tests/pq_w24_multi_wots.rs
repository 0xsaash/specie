//! Tests the in-circuit width-24 batched WOTS verifier (`multi_wots_batch24`).
//! One trace at N2=12 proves N signatures' chain endpoints, the cross-group ends-set digest and the
//! message-set digest (Winternitz checksum plus digit packing). These two digests are the values
//! that the block owner and message digests weld to.
//! The circuit digests must equal the native ones, and a tampered public digest or a corrupted
//! checksum accumulator must be rejected. A second test checks that the signature-side message-set
//! digest equals the transaction-side one. Run with `--release`.

use p3_field::AbstractField as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::multi_wots_batch24::{self as mb, MultiWotsBatchAir};
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, N2};
use specie_prover::wots_w24::{self, KpSeed, CHAINS};
use specie_prover::dummy_bridge_chain::valid_digits;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}


#[test]
fn w24_multi_wots_batch_verifies() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x24_B4);
    let n = 3usize;
    let kps: Vec<KpSeed> = (0..n).map(|_| core::array::from_fn(|_| F::new(r.random::<u32>()))).collect();
    let sks: Vec<[Word12; CHAINS]> = (0..n).map(|_| core::array::from_fn(|_| nd12(&mut r))).collect();
    let digits: Vec<[u32; CHAINS]> = (0..n).map(|_| valid_digits(&mut r)).collect();
    let sigmas: Vec<[Word12; CHAINS]> = (0..n)
        .map(|g| core::array::from_fn(|i| wots_w24::chain(&c, &sks[g][i], &kps[g], i as u32, 0, digits[g][i])))
        .collect();

    let esd = mb::ends_set_digest(&c, &sigmas, &digits, &kps);
    let msd = mb::message_set_digest(&c, &digits);
    let (trace, esd2, msd2) = mb::build_trace(&c, &sigmas, &digits, &kps);
    assert_eq!(esd, esd2, "build_trace ends-set digest == native");
    assert_eq!(msd, msd2, "build_trace message-set digest == native");

    let air = MultiWotsBatchAir { c: c.clone(), n };
    let db = (n * mb::GROUP).next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = mb::public_inputs(&esd, &msd);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "width-24 batched WOTS verify (N={n}) must verify"
    );

    let mut bad = pis.clone();
    bad[0] += F::one();
    let (t_e, _, _) = mb::build_trace(&c, &sigmas, &digits, &kps);
    let pe = prove_with_preprocessed(&cfg, &air, t_e, &bad, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &pe, &bad, Some(&vk)).is_err(), "tampered ends-set must reject");

    let mut badm = pis.clone();
    badm[N2] += F::one();
    let (t_m, _, _) = mb::build_trace(&c, &sigmas, &digits, &kps);
    let pm = prove_with_preprocessed(&cfg, &air, t_m, &badm, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &pm, &badm, Some(&vk)).is_err(), "tampered message-set must reject");

    let (mut t_c, _, _) = mb::build_trace(&c, &sigmas, &digits, &kps);
    let row = 5usize;
    t_c.values[row * mb::WIDTH + mb::TACC_COL] += F::one();
    let pc = prove_with_preprocessed(&cfg, &air, t_c, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &pc, &pis, Some(&vk)).is_err(),
        "interior checksum-accumulator corruption must be UNPROVABLE (Winternitz checksum constraint)"
    );
}

#[test]
fn w24_multi_wots_message_welds_to_tx_digests() {
    use specie_prover::digest_w24;
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x24_D1);
    let n = 3usize;
    let seeds: Vec<Word12> = (0..n).map(|_| nd12(&mut r)).collect();
    let digits: Vec<[u32; CHAINS]> = seeds.iter().map(|s| digest_w24::message_digits(&c, s)).collect();

    let msd_sig = mb::message_set_digest(&c, &digits);
    let msd_tx = mb::tx_message_set_digest(&c, &seeds);
    assert_eq!(msd_sig, msd_tx, "block-side (dig tx) message-set == sig-side (digits) message-set");
    assert_eq!(mb::sig_message(&c, &digits[0]), mb::tx_message(&c, &seeds[0]), "per-tx message equivalence");
}
