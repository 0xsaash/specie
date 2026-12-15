//! Measures the production-FRI cost of a 1000-transaction block at width 24 (372-bit).
//! One proof covers the signature-native combined block (block_wots24): the state transition at
//! depth 30 plus a batched verify of 1000 WOTS signatures, welded together, under
//! make_config_production (log-blowup 1, 216 queries). Witness generation and proving wall-clock are
//! printed separately; the IVC fold and wrap costs are added on top for the end-to-end total.
//! Run: cargo test --release --test pq_w24_e2e_1000 -- --ignored --nocapture
//!
//! The test uses depth 30 and 1000 txs. Degree bits follow the intended-height formula, not the trace
//! length. The witness must be message-consistent: the tx-message binding weld compares inside a
//! segment only when depth >= 17 (below that it is vacuous), so signatures are made over the real
//! tx message.

#![recursion_limit = "256"]
use std::time::Instant;

use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::air::block_wots24::{build_trace_wots, BlockWotsAir};
use specie_prover::air::multi_wots_batch24 as mb;
use specie_prover::config::{make_config_production, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::wots_w24::{chain, KpSeed, CHAINS, L};

const NTX: usize = 1000;
const DEPTH: usize = 30;

use specie_prover::dummy_bridge_chain::valid_digits;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

#[test]
#[ignore = "production-FRI 1000-tx e2e (~2-3 min); run explicitly with --ignored"]
fn w24_1000tx_production_total() {
    let cfg: V3Config = make_config_production();
    let c = Consts24::frozen();
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut r = SmallRng::seed_from_u64(0x1000_24E2);

    let t_gen = Instant::now();
    let mut sigmas: Vec<[Word12; CHAINS]> = Vec::with_capacity(NTX);
    let mut digits_v: Vec<[u32; CHAINS]> = Vec::with_capacity(NTX);
    let mut kps: Vec<KpSeed> = Vec::with_capacity(NTX);
    let mut sks: Vec<[Word12; CHAINS]> = Vec::with_capacity(NTX);
    let mut segs: Vec<Seg> =
        vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) }];
    for _ in 0..NTX {
        let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
        let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
        let dd = valid_digits(&mut r);
        let dsig: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, dd[i]));
        let owner = specie_prover::air::block_wots24::spend_owner_root_degenerate(&c, &dsig, &dd, &kp);
        segs.push(Seg { op: Op::InputDelete, amount: 100, owner, salt: nd12(&mut r) });
        segs.push(Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) });
        sks.push(sk);
        kps.push(kp);
    }
    let seeds = specie_prover::air::block_tx24::block_tx_dig_seeds(&c, &segs, &[]);
    assert_eq!(seeds.len(), NTX, "one dig seed per tx");
    for t in 0..NTX {
        let words = specie_prover::digest_w24::expand_seed_to_message(&c, &seeds[t]);
        let mut digits = [0u32; CHAINS];
        for w in 0..words.len() {
            let val = <F as p3_field::PrimeField32>::as_canonical_u32(&words[w]);
            for k in 0..8 {
                digits[8 * w + k] = (val >> (2 * k)) & 3;
            }
        }
        let sum: u64 = (0..128).map(|i| digits[i] as u64).sum();
        let cs = 128u64 * (L as u64) - sum;
        for j in 0..5 {
            digits[128 + j] = ((cs / 4u64.pow(j as u32)) % 4) as u32;
        }
        let (sk, kp) = (&sks[t], &kps[t]);
        let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], kp, i as u32, 0, digits[i]));
        sigmas.push(sigma);
        digits_v.push(digits);
    }
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = build_trace_wots(&c, DEPTH, emission, &segs, &sigmas, &digits_v, &kps);
    let gen_s = t_gen.elapsed().as_secs_f64();

    let n_tx = NTX;
    let air =
        BlockWotsAir { inner: BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx };
    let rows = core::cmp::max(segs.len() * (DEPTH + 2), n_tx * mb::GROUP).next_power_of_two();
    let db = rows.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let msgs: Vec<Word12> = digits_v.iter().map(|d| mb::sig_message(&c, d)).collect();
    let pis = specie_prover::air::block_tx24::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);

    let t_prove = Instant::now();
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    let prove_s = t_prove.elapsed().as_secs_f64();
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "the width-24 sigs-native 1000-tx block must verify under production FRI"
    );

    let fold_step_s = 7.42;
    let wrap_s = 19.26 + 1.28;
    let fold_s = fold_step_s + wrap_s;
    println!("\n==== width-24 (372-bit) 1000-tx block — PRODUCTION FRI (log-blowup 1, 216 queries) ====");
    println!(
        "shape:   {rows} rows x {} cols (block {} + batch {} + xmss {})",
        specie_prover::air::block_wots24::WOTS_WIDTH,
        specie_prover::air::block_tx24::WIDTH,
        mb::WIDTH,
        specie_prover::air::block_wots24::XMSS_INLINE_PAD,
    );
    println!("witness gen : {gen_s:.1}s");
    println!("block prove : {prove_s:.1}s   (verify OK)");
    println!("IVC fold    : {fold_s:.1}s   (constant-size 2^15, width-independent — measured separately)");
    println!("---------------------------------------------");
    println!("TOTAL (prove + fold): {:.1}s", prove_s + fold_s);
    println!("\n  !! THIS BLOCK PROVE IS NOT THE PRODUCTION NUMBER. This test uses make_config_production");
    println!("     (blowup 2 / 216q). The production prove path (fold/specie-fold/src/prove.rs (its make_config2() call site)) uses");
    println!("     make_config2 (blowup 4 / 108q), where the SAME block costs ~106s. Blowup 4->2 is a");
    println!("     PARKED, proof-defining lever (needs a fold-VK re-pin)");
    println!("     lever #3. Measured full stack: = 133.81s/block.\n");
}
