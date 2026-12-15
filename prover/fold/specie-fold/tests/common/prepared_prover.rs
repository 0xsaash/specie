//! Shared dev-FRI prover setup for acceptance tests.
//! Keeps one FoldProver resident per test binary so cases reuse the expensive circuit build,
//! and restores the producer state (including genesis anchor and network) after each case.
//! A case that panics drops the prover so the next case rebuilds from scratch.
use std::ops::{Deref, DerefMut};
use std::sync::{Mutex, MutexGuard};

use specie_fold::prove::TestSnapshot;
use specie_fold::FoldProver;
use specie_prover::signing_domain::Network;

static PREPARED: Mutex<Option<FoldProver>> = Mutex::new(None);

pub struct Prepared {
    held: MutexGuard<'static, Option<FoldProver>>,
    initial: Option<TestSnapshot>,
}

pub fn dev(ring_depth: usize) -> Prepared {
    let mut held = PREPARED.lock().expect("a previous acceptance case panicked");
    if held.as_ref().is_some_and(|p| p.ring_depth() as usize != ring_depth) {
        *held = None;
    }
    if held.is_none() {
        eprintln!("prepared prover: BUILD dev-FRI ring_depth={ring_depth}");
        *held = Some(FoldProver::new_with_ring_depth(1, ring_depth));
    } else {
        eprintln!("prepared prover: REUSE dev-FRI ring_depth={ring_depth}");
    }
    let prover = held.as_ref().unwrap();
    assert_eq!(prover.height(), 0);
    assert!(!prover.is_poisoned());
    assert_eq!(prover.network(), Network::Regtest);
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    assert_eq!(prover.tree_root(), specie_prover::indexed_tree_w24::BlockStateTree::new(c.clone(), specie_fold::bundle::STATE_DEPTH).root());
    assert_eq!(prover.ring_root(), specie_prover::ring_w24::CoinbaseRing::new_with_depth(c, ring_depth).root());
    let initial = Some(prover.snapshot_for_test());
    Prepared { held, initial }
}

impl Deref for Prepared {
    type Target = FoldProver;
    fn deref(&self) -> &Self::Target { self.held.as_ref().unwrap() }
}

impl DerefMut for Prepared {
    fn deref_mut(&mut self) -> &mut Self::Target { self.held.as_mut().unwrap() }
}

impl Drop for Prepared {
    fn drop(&mut self) {
        if std::thread::panicking() {
            *self.held = None;
            return;
        }
        let prover = self.held.as_mut().unwrap();
        prover.restore_for_test(self.initial.take().unwrap());
        prover.seed_genesis(&[]);
        prover.set_network(Network::Regtest);
        assert!(!prover.is_poisoned());
    }
}
