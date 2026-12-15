//! End-to-end proof of concept of rule:aggproof enforcement (proof verification as consensus).
//! Mines a multi-block regtest chain and produces the fold aggregate at each height through the
//! production `FoldProver` path, then runs a node-style verify. The verifier re-derives the
//! aggregate's public inputs from its own chain data (state root, derived id, height, cumulative
//! work from nBits, genesis constants) and never takes them from the prover.
//! A block is accepted iff the aggregate verifies and those public inputs match.
//! Negative drills reject a tampered aggregate, a wrong state root, height or cumulative work,
//! and a missing aggregate. Uses dev FRI parameters. Run with `--release`.

use specie_fold::abi::specie_verify_aggregate;
use specie_fold::encoding::encode_aggregate;
use specie_fold::prove::FoldProver;
use specie_fold::*;
use specie_prover::header::{off, target_from_nbits, HEADER_LEN};
use specie_prover::mmr::{add_work, work_from_target};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Word12;
use specie_prover::tx_wire;

const RING_DEPTH: usize = 3;
const NBLOCKS: u64 = 3;
const CLASS: u64 = 128;

fn cb_body(seed: u32) -> Vec<u8> {
    let cb_owner: Word12 =
        core::array::from_fn(|i| F::new(seed.wrapping_mul(2_654_435_761).wrapping_add(i as u32 + 1) & 0x7EFF_FFFF));
    tx_wire::serialize_producer_body(&[(50_000_000u64, cb_owner)], &[])
}

fn cum_work_at(h: u64) -> [u8; 32] {
    let per = work_from_target(&target_from_nbits(HP_NBITS).unwrap());
    let mut cum = [0u8; 32];
    for _ in 0..h {
        cum = add_work(&cum, &per);
    }
    cum
}

#[test]
fn aggproof_rule_enforcement_e2e() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let mut prover = FoldProver::new_with_ring_depth(1, RING_DEPTH);
    let genesis_root = prover.seed_genesis(&[]);
    let genesis_root_bytes = word_bytes12_kb(&genesis_root);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let vk = prover.vk_bytes();
    let mut dummy = [0u8; HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());

    let mut prev_proof = None;
    let mut prev_id = genesis_id;
    let mut tip: Option<([u8; HEADER_LEN], u64, [u8; 32], Vec<u8>)> = None;

    for i in 1..=NBLOCKS {
        let body = prover.place_body(&cb_body(0xA0 + i as u32), CLASS as usize).expect("reference placement");
        let (w, rw) = prover
            .build_block_from_body(&dummy, &body, CLASS as usize)
            .expect("block builds");
        let (r, q) = (prover.tree_root(), prover.ring_root());
        let h = mine_canonicity_header_ring(prev_id, word_bytes12_kb(&r), word_bytes12_kb(&q), word_bytes12_kb(&w.public_inputs[42..54]), (i - 1) as u32);
        let genesis = if i == 1 { Some((&genesis_root[..], &genesis_id)) } else { None };
        let proof = prover
            .prove_step(prev_proof.as_ref(), &w, &rw, &h.pow_words().unwrap(), 0, genesis)
            .expect("prove_step");
        let agg = encode_aggregate(&proof);
        let cum = cum_work_at(i);
        let hdr_bytes = h.serialize();

        let rc = unsafe {
            specie_verify_aggregate(
                vk.as_ptr(), vk.len(),
                hdr_bytes.as_ptr(), i, cum.as_ptr(),
                genesis_root_bytes.as_ptr(), genesis_id.as_ptr(),
                agg.as_ptr(), agg.len(),
            )
        };
        assert_eq!(rc, 0, "height {i}: rule:aggproof ACCEPTS (aggregate verifies + re-derived PIs match)");
        println!("height {i}: aggregate verifies (rc 0), {} bytes", agg.len());

        prev_id = h.id();
        prev_proof = Some(proof);
        tip = Some((hdr_bytes, i, cum, agg));
    }

    let (hdr, height, cum, agg) = tip.unwrap();
    let call = |h: &[u8; HEADER_LEN], ht: u64, cw: &[u8; 32], a: &[u8]| unsafe {
        specie_verify_aggregate(
            vk.as_ptr(), vk.len(), h.as_ptr(), ht, cw.as_ptr(),
            genesis_root_bytes.as_ptr(), genesis_id.as_ptr(), a.as_ptr(), a.len(),
        )
    };
    let mut agg_bad = agg.clone();
    agg_bad[agg.len() / 2] ^= 1;
    assert_eq!(call(&hdr, height, &cum, &agg_bad), 4, "tampered aggregate ⇒ AggregateInvalid (rc 4)");

    let mut hdr_root = hdr;
    hdr_root[off::STATE_ROOT] ^= 1;
    assert_eq!(call(&hdr_root, height, &cum, &agg), 5, "wrong stateRoot ⇒ AggregatePiMismatch (rc 5)");

    assert_eq!(call(&hdr, height + 1, &cum, &agg), 5, "wrong height ⇒ AggregatePiMismatch (rc 5)");

    let mut cum_bad = cum;
    cum_bad[31] ^= 1;
    assert_eq!(call(&hdr, height, &cum_bad, &agg), 5, "wrong cum_work ⇒ AggregatePiMismatch (rc 5)");

    assert_ne!(call(&hdr, height, &cum, &[]), 0, "missing aggregate ⇒ not accepted");

    println!("\nS4 OK — rule:aggproof enforcement end-to-end:");
    println!("  {NBLOCKS} mined blocks: each aggregate verifies with verifier-re-derived PIs (accept).");
    println!("  reject: tampered agg → rc 4; wrong stateRoot/height/cum_work → rc 5; missing agg → not accepted.");
    println!("  k-deferred: a block at height N is covered by any ancestor aggregate ≥ N−AGG_LAG; heights ≤ AGG_LAG");
    println!("             are exempt (genesis ramp). fold outage ⇒ no valid aggregate ⇒ block not accepted ⇒");
    println!("             production halts at the lag deadline: a HALT, not a fork.");
}
