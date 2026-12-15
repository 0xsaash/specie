//! Block AIR coverage for an honest mixed block: one signed v1 transaction and one bridge release
//! in the same block must prove and verify at production depth (30).
//! At that depth the message weld between accumulated and signed transaction messages is live;
//! at the smaller depths used by the release-only tests it is vacuous. The test shows that a
//! trailing release segment does not disturb the transaction's last-output and message-binding
//! lane, so any mixed-block failure elsewhere is not an AIR constraint defect.

use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::config::{make_config, V3Config};
use specie_prover::hash::{bridge_derived_salt_12, coinbase_salt_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, AGG_LAG, BASE_FEE_GENESIS, EMISSION_INITIAL};

const DEPTH: usize = 30;
fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

#[test]
fn mixed_v1_and_release_block_air() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x9155_ED0B_10C2);
    let emission = EMISSION_INITIAL;
    let base_fee = BASE_FEE_GENESIS;
    let rfee1 = realized_fee(base_fee, vsize(1, 1, 1));
    let a_in = 5_000u64;
    let a_out = a_in - rfee1;

    let nf = nd12(&mut r);
    let gross = 25_000u64;
    let dest = nd12(&mut r);

    let h = AGG_LAG + 1;
    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: coinbase_salt_12(&c, h, 0) },
        Seg { op: Op::InputDelete, amount: a_in, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: a_out, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg::bridge_release(&c, nf, gross, h, dest),
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, h);
    let txfe = vec![(rfee1 + 1_000, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    let msgs = vec![tx_message(&c, &seeds[0])];

    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = block::build_trace_expiry(&c, DEPTH, emission, &segs, &msgs, 0, &[], &txfe, h);
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: h };
    let db = (segs.len() * (DEPTH + 2)).next_power_of_two().trailing_zeros() as usize;

    let cfg = make_config();
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let mut pis = block::public_inputs_fee_msgs(&c, &r_old, &r_new, emission, base_fee, &segs, &msgs);
    pis[block::PI_HEIGHT] = F::new((h & 0xFFFF) as u32);
    pis[block::PI_HEIGHT + 1] = F::new(((h >> 16) & 0xFFFF) as u32);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    let ok = verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok();
    assert!(ok, "an honest MIXED block (v1 tx + release) must PROVE + VERIFY at production depth — a fail IS the liveness finding");
}
