//! Point test for the transaction-message binding weld (`MACC == TXMSG`) in the block AIR.
//! The message lane folds the digest words and the weld compares the accumulator with the tx message
//! at a fixed row. That compare row lies inside a segment only at depth 30 or more (heights are
//! powers of two), so shallower block tests never exercise it; this test uses a small depth-30 block.
//! Consistent: the coin is signed over the tx message, so the block verifies.
//! Inconsistent: it is signed over a random message, so only this weld is violated and the block
//! is unprovable. Uses dev FRI and is cheap; the same property is covered at scale by the e2e test.
//! Run with `--release`.

#![recursion_limit = "256"]
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{block_tx_dig_seeds, public_inputs_msgs, standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::air::block_wots24::{build_trace_wots, spend_owner_root_degenerate, BlockWotsAir};
use specie_prover::air::multi_wots_batch24 as mb;
use specie_prover::config::{make_config, V3Config};
use specie_prover::digest_w24::expand_seed_to_message;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::wots_w24::{chain, KpSeed, CHAINS, L};

const DEPTH: usize = 30;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}
fn random_digits(r: &mut SmallRng) -> [u32; CHAINS] {
    let mut d = [0u32; CHAINS];
    for i in 0..128 {
        d[i] = r.random::<u32>() % 4;
    }
    with_checksum(&mut d);
    d
}
fn with_checksum(d: &mut [u32; CHAINS]) {
    let sum: u64 = (0..128).map(|i| d[i] as u64).sum();
    let cs = 128u64 * (L as u64) - sum;
    for j in 0..5 {
        d[128 + j] = ((cs / 4u64.pow(j as u32)) % 4) as u32;
    }
}
fn digits_of_message(words: &[F]) -> [u32; CHAINS] {
    use p3_field::PrimeField32;
    let mut d = [0u32; CHAINS];
    for (w, mw) in words.iter().enumerate() {
        let val = mw.as_canonical_u32();
        for k in 0..8 {
            d[8 * w + k] = (val >> (2 * k)) & 3;
        }
    }
    with_checksum(&mut d);
    d
}

fn block_verifies(consistent: bool) -> bool {
    let c = Consts24::frozen();
    let cfg: V3Config = make_config();
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut r = SmallRng::seed_from_u64(0x11_5EED_24);

    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let dd = random_digits(&mut r);
    let dsig: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, dd[i]));
    let owner = spend_owner_root_degenerate(&c, &dsig, &dd, &kp);

    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner, salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];

    let seeds = block_tx_dig_seeds(&c, &segs, &[]);
    let digits = if consistent {
        digits_of_message(&expand_seed_to_message(&c, &seeds[0]))
    } else {
        random_digits(&mut r)
    };
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, digits[i]));

    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = build_trace_wots(&c, DEPTH, emission, &segs, &[sigma], &[digits], &[kp]);
    let n_tx = 1usize;
    let air =
        BlockWotsAir { inner: BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx };
    let rows = core::cmp::max(segs.len() * (DEPTH + 2), n_tx * mb::GROUP).next_power_of_two();
    let db = rows.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let msgs = vec![mb::sig_message(&c, &digits)];
    let pis = public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok()
}

#[test]
fn msg_binding_consistent_block_verifies() {
    assert!(
        block_verifies(true),
        "a DEPTH=30 block whose coin is signed over tx_message(seed) MUST verify (MACC==TXMSG holds)"
    );
}

#[test]
fn msg_binding_random_message_is_unprovable() {
    assert!(
        !block_verifies(false),
        "a DEPTH=30 block signed over a RANDOM message (sig_message(digits) != tx_message(seed)) MUST be \
         UNPROVABLE — the MACC==TXMSG weld is the sole violated constraint"
    );
}
