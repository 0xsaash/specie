//! End-to-end production path: a 32-input / 32-output transaction with 32 real one-time WOTS
//! signatures welded into the block AIR (block transition plus batched WOTS verify).
//! Every spend is authorized (owner = its WOTS public key), the fee is conserved and all outputs
//! clear the floor. Every input signs the real transaction digest over all 32 input and 32 output
//! commitments, and a native check confirms that redirecting any output changes the digest.
//! Run with --release.

#![recursion_limit = "256"]
use p3_field::AbstractField;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24::{self as block, standalone_cb_salt, BlockAir, Op, Seg, WIDTH};
use specie_prover::air::block_wots24::{build_trace_wots, BlockWotsAir, WOTS_WIDTH};
use specie_prover::air::multi_wots_batch24 as mb;
use specie_prover::config::{make_config, V3Config};
use specie_prover::digest_w24 as txdig;
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL, FLOOR};
use specie_prover::wots_w24::{chain, KpSeed, CHAINS};
use specie_prover::dummy_bridge_chain::ends_digest;

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }
/// Generates a WOTS key whose public key (the owner) does not depend on the signed message.
fn keygen(c: &Consts24, r: &mut SmallRng) -> ([Word12; CHAINS], KpSeed, Word12) {
    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let owner = ends_digest(c, &sk, &[0u32; CHAINS], &kp);
    (sk, kp, owner)
}
/// Produces a one-time WOTS signature by revealing each chain at its digit position.
fn sign(c: &Consts24, sk: &[Word12; CHAINS], kp: &KpSeed, digits: &[u32; CHAINS]) -> [Word12; CHAINS] {
    core::array::from_fn(|i| chain(c, &sk[i], kp, i as u32, 0, digits[i]))
}

#[test]
fn max_shape_32in_32out_signed() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = EMISSION_INITIAL;
    let mut r = SmallRng::seed_from_u64(0x51_6E_32);

    let n_in = 32usize;
    let n_out = 32usize;
    let t_sig = std::time::Instant::now();
    let keys: Vec<([Word12; CHAINS], KpSeed, Word12)> = (0..n_in).map(|_| keygen(&c, &mut r)).collect();

    let a_in = 50_000_000u64;
    let sin = a_in * n_in as u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, n_in, n_out));
    let budget = sin - rfee;
    let per = budget / n_out as u64;
    assert!(per >= FLOOR, "each output clears FLOOR");
    let fee_max = 1_000_000u64;

    let in_salt: Vec<Word12> = (0..n_in).map(|_| nd12(&mut r)).collect();
    let out_own: Vec<Word12> = (0..n_out).map(|_| nd12(&mut r)).collect();
    let out_salt: Vec<Word12> = (0..n_out).map(|_| nd12(&mut r)).collect();
    let out_amt: Vec<u64> =
        (0..n_out).map(|i| if i + 1 < n_out { per } else { budget - per * (n_out as u64 - 1) }).collect();
    let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) }];
    for (i, (_, _, owner)) in keys.iter().enumerate() {
        segs.push(Seg { op: Op::InputDelete, amount: a_in, owner: *owner, salt: in_salt[i] });
    }
    for j in 0..n_out {
        segs.push(Seg { op: Op::OutputInsert, amount: out_amt[j], owner: out_own[j], salt: out_salt[j] });
    }
    assert_eq!(segs.len(), 1 + n_in + n_out);
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    assert!(realized_fee(BASE_FEE_GENESIS, vsize(1, n_in, n_out))
              + specie_prover::state_machine::sec_fee(0, sin) <= fee_max,
            "the signed ceiling must cover BOTH fee components");

    let c_in: Vec<Word12> = (0..n_in).map(|i| commitment_of_12(&c, a_in, &keys[i].2, &in_salt[i])).collect();
    let c_out: Vec<Word12> = (0..n_out)
        .map(|j| if j + 1 == n_out { txdig::change_word(&c, &out_own[j], &out_salt[j]) }
                 else { commitment_of_12(&c, out_amt[j], &out_own[j], &out_salt[j]) })
        .collect();
    let dig = txdig::seed(&c, &c_in, &c_out, fee_max, 1_000_000, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    let digits = txdig::message_digits(&c, &dig);

    let mut c_out_bad = c_out.clone();
    c_out_bad[20] = commitment_of_12(&c, out_amt[20], &nd12(&mut r), &out_salt[20]);
    assert_ne!(dig, txdig::seed(&c, &c_in, &c_out_bad, fee_max, 1_000_000, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)), "redirecting output 20 must break dig(tx)");

    let sigmas: Vec<[Word12; CHAINS]> = keys.iter().map(|(sk, kp, _)| sign(&c, sk, kp, &digits)).collect();
    let digits_v: Vec<[u32; CHAINS]> = vec![digits; n_in];
    let kps: Vec<KpSeed> = keys.iter().map(|(_, kp, _)| *kp).collect();
    let sig_gen = t_sig.elapsed();

    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();

    let t_build = std::time::Instant::now();
    let (trace, r_old, r_new) = build_trace_wots(&c, depth, emission, &segs, &sigmas, &digits_v, &kps);
    let build_t = t_build.elapsed();
    let rows = trace.values.len() / WOTS_WIDTH;

    let n_tx = n_in;
    let air = BlockWotsAir { inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx };
    let db = core::cmp::max(segs.len() * (depth + 2), n_tx * mb::GROUP).next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let msgs: Vec<Word12> = digits_v.iter().map(|d| mb::sig_message(&c, d)).collect();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);

    let t_prove = std::time::Instant::now();
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    let prove_t = t_prove.elapsed();
    let ok = verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok();

    eprintln!(
        "32-in/32-out SIGNED (32 WOTS): {rows} rows x {WOTS_WIDTH} cols (block {WIDTH} + wots {}) \
         | 32 sigs | sig-gen {:.2}s build {:.2}s prove {:.2}s | verify {}",
        WOTS_WIDTH - WIDTH, sig_gen.as_secs_f64(), build_t.as_secs_f64(), prove_t.as_secs_f64(), if ok { "OK" } else { "FAIL" }
    );
    assert!(ok, "a 32-in/32-out transaction with 32 WOTS signatures must prove and verify");
}
