//! Native check (no proving) that an output commitment is never the empty-leaf sentinel ZERO12.
//!
//! Output-insert and matured-coinbase leaves are welded in-circuit to `commitment_of_12(amount,
//! owner, salt)`, a Poseidon2 output. Inserting the empty sentinel would need a ZERO12 preimage,
//! which is infeasible. The test confirms the commitment is nonzero for the all-zero coin and for
//! 2000 random coins, so no honest insert produces the sentinel and no extra AIR gadget is needed.
use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>())) }

/// Commitments of the zero coin and of random coins are never ZERO12.
#[test]
fn commitment_is_never_the_empty_sentinel() {
    let c = Consts24::frozen();
    assert_ne!(commitment_of_12(&c, 0, &ZERO12, &ZERO12), ZERO12, "zero-coin commitment must be nonzero");
    let mut r = SmallRng::seed_from_u64(0xA25);
    for _ in 0..2000 {
        let (a, o, s) = (r.random::<u32>() as u64, nd12(&mut r), nd12(&mut r));
        assert_ne!(commitment_of_12(&c, a, &o, &s), ZERO12, "commitment must never be the EMPTY sentinel");
    }
    println!("probe: commitment_of_12 is never ZERO12 over the zero coin + 2000 random coins — the insert-leaf weld (C == commit-perm output) blocks the EMPTY-sentinel insert; no AIR gadget needed");
}
