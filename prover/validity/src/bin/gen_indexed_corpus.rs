//! Writes the tree-level indexed-tree corpus (width-24), the committed source of truth.
//! The generator logic lives in the library (`indexed_tree_w24::tree_corpus_string`), so the
//! freshness gate can assert that the committed file matches it.
//!
//! Usage: cargo run --release --bin gen_indexed_corpus [-- <out_path>]
fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| "../../node/consensus/indexed_tree_corpus.txt".to_string());
    std::fs::write(&out, specie_prover::indexed_tree_w24::tree_corpus_string()).expect("write corpus");
    eprintln!("wrote {out}");
}
