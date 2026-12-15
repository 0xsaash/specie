//! Acceptance run for the capacity class boundary: a block at exactly 8c-1 capacity segments is
//! folded and verified at the class the capacity formula selects for it (class 128).
//! The Rust and C++ capacity formulas can agree with each other and still disagree with the baked
//! circuit, whose class-c wrap holds at most MAX_SEGS = 8c-1 segments. A block the formula accepts
//! but the circuit cannot represent is accepted yet unprovable, which halts a chain.
//! The boundary block is 1 coinbase + 31 one-input txs carrying 991 outputs: 1023 segments, load 128.
//! One more output gives 1024 segments, load 129, class 256. Ignored: it bakes and proves.
//!
//!     cargo test --release --test class_boundary_prove -- --ignored --nocapture
#[path = "common/prepared_prover.rs"]
mod prepared_prover;

use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::*;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{
    block_capacity_class, block_capacity_load, block_capacity_segs, realized_fee, sec_fee, vsize,
    BASE_FEE_GENESIS, EMISSION_INITIAL, MAX_OUTPUTS, SEG_PER_SIG_EQUIV, SIG_CLASSES,
};
use specie_prover::tx_wire::{self, WireOutput, WireTx};

const CLASS: usize = 128;
const N_TXS: usize = 31;
const N_OUTPUTS: usize = 991;

/// Builds a signed 1-input, `n_out`-output spend; returns funding coin, tx and security fee.
fn multi_out_spend(c: &Consts24, r: &mut Sm, n_out: usize) -> (Word12, WireTx, u64) {
    assert!(n_out >= 1 && n_out <= MAX_OUTPUTS, "n_out {n_out} outside 1..={MAX_OUTPUTS}");
    let per_out = specie_prover::state_machine::FLOOR;
    let out_total = per_out * n_out as u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, n_out));
    let mut a_in = out_total;
    for _ in 0..8 {
        a_in = out_total + rfee + sec_fee(1, a_in);
    }
    assert_eq!(a_in - out_total - rfee - sec_fee(1, a_in), 0,
        "the conservation fixed point must close exactly, or the block is value-invalid before proving");
    let extra_owners: Vec<Word12> = (1..n_out).map(|_| r.word()).collect();
    let extra_salts: Vec<Word12> = (1..n_out).map(|_| r.word()).collect();
    let (coin, tx) = signed_spend(c, r, a_in, per_out, |_owner, inp, out| {
        let mut outs = vec![out];
        for k in 1..n_out {
            outs.push(WireOutput { amount: per_out, owner: extra_owners[k - 1], salt: extra_salts[k - 1], idx: 0 });
        }
        // fee_max above A_MAX is rejected by the codec, which would make the whole body unparseable.
        WireTx::v1(specie_prover::hash::A_MAX, 1_000_000, vec![inp], outs)
    });
    (coin, tx, sec_fee(1, a_in))
}

#[test]
#[ignore = "bakes and proves at class 128; a deliberate boundary acceptance run, not regular testing"]
fn a_block_at_8c_minus_1_segments_proves_at_its_selected_class() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);

    let c = Consts24::frozen();
    let mut r = Sm(0xB0_1111_DA);
    let emission = EMISSION_INITIAL;

    let csegs = block_capacity_segs(1, N_TXS as u64, N_OUTPUTS as u64, 0, 0, 0, 0);
    let load = block_capacity_load(1, N_TXS as u64, N_OUTPUTS as u64, 0, 0, 0, 0);
    let selected = block_capacity_class(load).expect("the boundary block must select a class");
    assert_eq!(csegs, CLASS as u64 * SEG_PER_SIG_EQUIV - 1,
        "this block must sit at EXACTLY 8c-1 segments, the baked MAX_SEGS for class {CLASS}");
    assert_eq!(load, CLASS as u64, "the capacity load must be exactly the class");
    assert_eq!(selected, CLASS as u64, "the formula must select the smallest class");
    let over = block_capacity_load(1, N_TXS as u64, N_OUTPUTS as u64 + 1, 0, 0, 0, 0);
    assert_eq!(block_capacity_class(over), Some(SIG_CLASSES[1]),
        "one output more must select the NEXT class, or this block is not at the boundary");

    let mut per_tx = vec![MAX_OUTPUTS; N_TXS];
    let total: usize = per_tx.iter().sum();
    per_tx[N_TXS - 1] -= total - N_OUTPUTS;
    assert_eq!(per_tx.iter().sum::<usize>(), N_OUTPUTS, "the output split must total N_OUTPUTS");

    let cb_owner = r.word();
    let mut coins: Vec<Word12> = Vec::with_capacity(N_TXS);
    let mut txs: Vec<WireTx> = Vec::with_capacity(N_TXS);
    let mut sec_total: u64 = 0;
    for &n_out in &per_tx {
        let (coin, tx, sec) = multi_out_spend(&c, &mut r, n_out);
        sec_total += sec;
        coins.push(coin);
        txs.push(tx);
    }
    // The coinbase must equal emission plus the sum of security fees; the realized fee is burned and
    // does not appear in the block's final-row balance.
    let coinbase = vec![(emission + sec_total, cb_owner)];
    let body = tx_wire::serialize_producer_body(&coinbase, &txs);
    eprintln!("boundary block: {} txs, {} outputs, capacity_segs {} (8c-1 = {}), class {}",
              N_TXS, N_OUTPUTS, csegs, CLASS * 8 - 1, selected);

    let mut prover = prepared_prover::dev(specie_prover::ring_w24::RING_DEPTH);
    let genesis_root: Word12 = prover.seed_genesis(&coins);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let mut hdr = [0u8; specie_prover::header::HEADER_LEN];
    hdr[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8]
        .copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let placed = prover.place_body(&body, selected as usize).expect("reference placement at the selected class");
    let built = prover.build_block_from_body(&hdr, &placed, selected as usize);
    if built.is_none() {
        let why = specie_fold::prove::take_last_refusal();
        panic!(
            "THE CLAIM: a block at 8c-1 segments ({} segs, class {}) must build at that class, but the \
             build refused: {:?}. If this is a TraceUnsatisfied, the residual names the accounting that \
             disagrees; if a Reject, the line names the guard.",
            csegs, selected, why
        );
    }
    let (wrap, ring) = built.unwrap();
    let rr = prover.tree_root();
    let qq = prover.ring_root();
    let exec_root: Word12 = core::array::from_fn(|i| wrap.public_inputs[42 + i]);
    let mined = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&rr), word_bytes12_kb(&qq),
                                            word_bytes12_kb(&exec_root), 0);
    let pw = mined.pow_words().unwrap();
    let proof = prover
        .prove_step(None, &wrap, &ring, &pw, 0, Some((&genesis_root[..], &genesis_id)))
        .expect("the boundary block must PROVE at its selected class, not merely build");
    eprintln!("proved the 8c-1 boundary block at class {selected}");

    assert!(prover.verify(proof), "the boundary block's aggregate must verify");
}
