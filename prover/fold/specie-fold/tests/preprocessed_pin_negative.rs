//! Negative test: the fold's preprocessed-commitment pin rejects a block proven over a rogue table.
//! The block AIR's preprocessed table (selectors, slot powers, lane selectors) is fixed per class.
//! The block wrap exposes its commitment as its last 8 public inputs, and the fold connects the
//! selected class's commitment to the class's canonical value. Without that pin, a prover could
//! witness any table and rewrite the row-structure selectors.
//! The test proves the same honest body over a table with one inert cell toggled. The block STARK
//! and its wrap verify, so only the pin can reject it, as a copy-constraint witness conflict. A
//! control over the canonical table proves. Heavy (two class-128 block proofs, dev FRI); run with
//! --release.
mod common;
use common::*;
use specie_fold::config::{C, D, NHO};
use specie_fold::testkit::Sm;
use specie_fold::*;
type Proof = plonky2::plonk::proof::ProofWithPublicInputs<p3_koala_bear::KoalaBear, C, D, NHO>;
use specie_prover::air::block_tx24 as block;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS, EMISSION_INITIAL};
use specie_prover::tx_wire::{self, WireTx};

const CLASS: usize = 128;
const ROGUE_CELL: (usize, usize) = (3 * 32, 37);

/// Runs one fold step with panics silenced and classifies the outcome.
fn step(prover: &FoldProver, wrap: &Proof, ring: &Proof, hdr: &specie_prover::header::Header, genesis: (&[p3_koala_bear::KoalaBear], &[u8; 32])) -> FoldOutcome {
    let prev = std::panic::take_hook();
    if std::env::var("SPECIE_CLASSIFY_LOUD").is_err() { std::panic::set_hook(Box::new(|_| {})); }
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.prove_step(None, wrap, ring, &hdr.pow_words().unwrap(), 0, Some(genesis))));
    std::panic::set_hook(prev);
    classify(r, |p| prover.verify(p))
}

#[test]
fn rogue_preprocessed_table_is_a_witness_conflict() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xA51_B9E0);
    let a_in = 1_000u64;
    let a_out = a_in - realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let (coin, tx) = specie_fold::testkit::signed_spend(&c, &mut r, a_in, a_out, |_o, inp, out| WireTx::v1(100, 1_000_000, vec![inp], vec![out]));
    let body = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL, r.word())], &[tx]);

    let mut prover = FoldProver::new(1);
    let genesis_root: Word12 = prover.seed_genesis(&[coin]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; specie_prover::header::HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    let body = prover.place_body(&body, CLASS).expect("reference placement");
    let gen = (&genesis_root[..], &genesis_id);

    let snap = prover.snapshot_for_test();
    let (wrap, ring) = prover.build_block_from_body(&dummy, &body, CLASS).expect("block builds over the canonical table");
    let honest_preproc: Vec<_> = wrap.public_inputs[wrap.public_inputs.len() - 8..].to_vec();
    let hdr = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&prover.tree_root()), word_bytes12_kb(&prover.ring_root()), word_bytes12_kb(&wrap.public_inputs[42..54]), 0);
    assert_outcome("control: the honest block over the canonical preprocessed table", &step(&prover, &wrap, &ring, &hdr, gen), "proves");
    eprintln!("control ok");
    prover.restore_for_test(snap);

    let prev = block::set_forge_preprocessed_cell_for_test(Some(ROGUE_CELL));
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.build_block_from_body(&dummy, &body, CLASS)));
    block::set_forge_preprocessed_cell_for_test(prev);
    let (wrap_r, ring_r) = built.expect("harness: building over the rogue table panicked (the cell is not inert?)").expect("harness: the rogue-table block must BUILD (the cell is inert for the honest trace)");
    let rogue_preproc: Vec<_> = wrap_r.public_inputs[wrap_r.public_inputs.len() - 8..].to_vec();
    assert_ne!(rogue_preproc, honest_preproc, "precondition: the rogue table has a different commitment");
    assert_eq!(&wrap_r.public_inputs[..wrap_r.public_inputs.len() - 8], &wrap.public_inputs[..wrap.public_inputs.len() - 8],
        "precondition: every OTHER block PI (roots, digests, fee) is identical — the commitment is the only difference");
    let hdr_r = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&prover.tree_root()), word_bytes12_kb(&prover.ring_root()), word_bytes12_kb(&wrap_r.public_inputs[42..54]), 1);
    assert_outcome("a block proven over a ROGUE preprocessed table (PLO toggled on a padding row)", &step(&prover, &wrap_r, &ring_r, &hdr_r, gen), "witness-conflict (copy-constraint weld)");
    eprintln!("NEG ok: rogue preprocessed table rejected by the fold's commitment pin (witness conflict)");
}
