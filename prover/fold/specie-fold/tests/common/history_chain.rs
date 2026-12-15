//! Test helper that keeps a native history frontier and checks aggregate proofs against it.
//! After each block it compares the frontier in the verified classed aggregate (count, peaks, root)
//! with a native frontier, and includes a control that a corrupted carried peak is rejected.
//! It also checks history receipts: honest ones return the header id, wrong claims are refused.
use p3_field::AbstractField;
use plonky2::plonk::proof::ProofWithPublicInputs;
use specie_fold::abi::verify_history_receipt_against_pis;
use specie_fold::canonicity::HIST_OFF_CLASSED;
use specie_fold::fold_core::hist_frontier_of_agg;
use specie_fold::{C, D, NHO};
use specie_prover::header::{Header, HEADER_LEN};
use specie_prover::history_w24::{leaf, prove, Frontier, MemStore};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::signing_domain::Network;

type Proof = ProofWithPublicInputs<F, C, D, NHO>;

/// Native history frontier, header store and carry log used to cross-check aggregates.
pub struct HistoryChain {
    c: Consts24,
    native: Frontier,
    anchor: Word12,
    store: MemStore,
    headers: Vec<[u8; HEADER_LEN]>,
    carries: Vec<u64>,
}

impl HistoryChain {
    pub fn new(genesis_id: &[u8; 32]) -> Self {
        let c = Consts24::frozen();
        let native = Frontier::genesis(&c, genesis_id);
        let anchor = native.root(&c);
        let mut store = MemStore::new();
        store.push(&c, leaf(&c, genesis_id));
        let headers = vec![[0; HEADER_LEN]];
        assert_ne!(Header::deserialize(&headers[0]).id(), *genesis_id);
        Self { c, native, anchor, store, headers, carries: Vec::new() }
    }

    /// Appends a block header natively and asserts the aggregate's history frontier matches.
    pub fn append(&mut self, header: &Header, aggregate: &Proof, height: u64) {
        assert_eq!(self.headers.len() as u64, height);
        let next = leaf(&self.c, &header.id());
        self.native.append(&self.c, &next).unwrap();
        self.store.push(&self.c, next);
        self.headers.push(header.serialize());
        self.assert_aggregate(aggregate, height);
        if height == 3 || height == 7 {
            let slot = if height == 3 { 2 } else { 3 };
            assert!(self.native.occupied(slot));
            assert!((0..slot).all(|s| !self.native.occupied(s)));
            self.carries.push(height + 1);
            eprintln!("history carry: count={} slot={slot}", height + 1);
        }
        if height == 3 {
            let mut corrupt = aggregate.clone();
            corrupt.public_inputs[HIST_OFF_CLASSED + 12 + 2 * 12] += F::one();
            let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                self.assert_aggregate(&corrupt, height);
            }));
            let message = super::common::panic_msg(rejected.expect_err("corrupt history peak was accepted"));
            assert!(message.contains("history peaks differ"), "unexpected comparison failure: {message}");
            eprintln!("history comparison control: corrupt carried peak rejected");
        }
    }

    /// Asserts the aggregate's history count, peaks and root equal the native frontier at height.
    pub fn assert_aggregate(&self, aggregate: &Proof, height: u64) {
        let got = hist_frontier_of_agg(aggregate, HIST_OFF_CLASSED).unwrap();
        assert_eq!(got.count, height + 1, "history count at block {height}");
        assert_eq!(got.peaks, self.native.peaks, "history peaks differ at block {height}");
        assert_eq!(got.root(&self.c), self.native.root(&self.c), "history root at block {height}");
        assert_eq!(&aggregate.public_inputs[HIST_OFF_CLASSED..HIST_OFF_CLASSED + 12], &self.anchor);
    }

    /// Checks honest history receipts verify and each malformed claim is refused with its code.
    pub fn assert_receipts(&self, aggregate: &Proof) {
        assert_eq!(self.carries, [4, 8]);
        let receipt = |height, header, path: &[Word12]| {
            verify_history_receipt_against_pis(
                &aggregate.public_inputs, HIST_OFF_CLASSED, Network::Regtest, height, header, path,
            )
        };
        assert_eq!(receipt(0, &self.headers[0], &prove(&self.store, 0).unwrap().path).unwrap_err(), 9);
        for height in 1..self.headers.len() {
            let path = prove(&self.store, height as u64).unwrap().path;
            assert_eq!(receipt(height as u64, &self.headers[height], &path).unwrap(), Header::deserialize(&self.headers[height]).id());
        }
        let path = prove(&self.store, 1).unwrap().path;
        let last = self.headers.last().unwrap();
        assert_eq!(receipt(self.native.count, last, &[]).unwrap_err(), 7);
        assert_eq!(receipt(1, &self.headers[1], &path[..path.len() - 1]).unwrap_err(), 8);
        assert_eq!(receipt(1, last, &path).unwrap_err(), 9, "recent header at an older claimed height");
        assert_eq!(receipt(1, &self.headers[2], &path).unwrap_err(), 9);
        eprintln!("history receipts: {} honest, five refusals (9/7/8/9/9)", self.headers.len() - 1);
    }
}
