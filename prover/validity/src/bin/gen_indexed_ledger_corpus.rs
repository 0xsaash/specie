//! Writes the block-level indexed-tree corpus (full state machine: blocks, rejects, reverts),
//! width-24, the committed source of truth. The generator logic lives in the library
//! (`indexed_tree_w24::ledger_corpus_string`), so the freshness gate can assert that the
//! committed file matches it.
//!
//! Usage: cargo run --release --bin gen_indexed_ledger_corpus [-- <out_path>]
fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| "../../node/consensus/indexed_ledger_corpus.txt".to_string());
    std::fs::write(&out, specie_prover::indexed_tree_w24::ledger_corpus_string()).expect("write corpus");
    eprintln!("wrote {out}");
}
