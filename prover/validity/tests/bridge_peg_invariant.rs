//! Peg-invariant oracle for bridge locks, with the mismatched-mint attack it must catch.
//!
//! Native conservation tests show Specie is never inflated, but not the cross-chain peg. The peg
//! invariant is: for every chain X, the wrapped Specie minted on X is at most the reserve credited
//! to X. peg_holds checks it over a list of locks. The tests confirm it accepts matched locks and
//! flags a lock that credits chain A while its mint commitment names chain B, minting unbacked value.
//! The launch gate for that attack is the circuit-level composition test in
//! fold/specie-fold/tests/consensus_composition.rs.

use specie_prover::hash::mint_commitment_12;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use std::collections::HashMap;

/// One accepted bridge-out lock with the two chain ids the peg depends on.
pub struct Lock {
    pub credited_chain: Word12,
    pub minting_chain: Word12,
    pub a_lock: u64,
    pub mint_commitment: Word12,
}

/// Checks minted <= credited per chain; Err gives the first violating chain, minted, credited.
pub fn peg_holds(locks: &[Lock]) -> Result<(), (Word12, u128, u128)> {
    let mut credited: HashMap<[u32; 12], u128> = HashMap::new();
    let mut minted: HashMap<[u32; 12], u128> = HashMap::new();
    let key = |w: &Word12| core::array::from_fn::<u32, 12, _>(|i| w[i].to_string().parse().unwrap_or(0));
    for l in locks {
        *credited.entry(key(&l.credited_chain)).or_default() += l.a_lock as u128;
        *minted.entry(key(&l.minting_chain)).or_default() += l.a_lock as u128;
    }
    for (chain, &m) in &minted {
        let c = credited.get(chain).copied().unwrap_or(0);
        if m > c {
            let w: Word12 = core::array::from_fn(|i| specie_prover::poseidon2_w24::F::new(chain[i]));
            return Err((w, m, c));
        }
    }
    Ok(())
}

fn chain(n: u32) -> Word12 {
    core::array::from_fn(|i| specie_prover::poseidon2_w24::F::new(n.wrapping_mul(2654435761).wrapping_add(i as u32)))
}

/// Builds a lock whose mint commitment names the same chain that is credited.
fn honest_lock(c: &Consts24, chain_id: &Word12, a_lock: u64) -> Lock {
    let dest = chain(0xD5);
    let nonce = chain(0xE7);
    Lock {
        credited_chain: *chain_id,
        minting_chain: *chain_id,
        a_lock,
        mint_commitment: mint_commitment_12(c, 7, chain_id, &dest, &nonce),
    }
}

/// Builds a lock crediting one chain but committing the mint to another, so it mints unbacked.
fn mismatched_mint_attack_lock(c: &Consts24, credit: &Word12, mint_for: &Word12, a_lock: u64) -> Lock {
    let dest = chain(0xD5);
    let nonce = chain(0xE7);
    Lock {
        credited_chain: *credit,
        minting_chain: *mint_for,
        a_lock,
        mint_commitment: mint_commitment_12(c, 7, mint_for, &dest, &nonce),
    }
}

#[test]
fn peg_oracle_passes_matched_locks() {
    let c = Consts24::frozen();
    let (a, b) = (chain(0xA), chain(0xB));
    let locks = vec![honest_lock(&c, &a, 500), honest_lock(&c, &b, 300), honest_lock(&c, &a, 200)];
    assert!(peg_holds(&locks).is_ok(), "honest matched locks must satisfy the peg invariant");
}

#[test]
fn peg_oracle_catches_the_mismatched_mint_attack() {
    let c = Consts24::frozen();
    let (a, b) = (chain(0xA), chain(0xB));
    let attack = mismatched_mint_attack_lock(&c, &a, &b, 1000);
    let dest = chain(0xD5);
    let nonce = chain(0xE7);
    assert_eq!(attack.mint_commitment, mint_commitment_12(&c, 7, &b, &dest, &nonce), "mint commits to B");
    assert_ne!(attack.mint_commitment, mint_commitment_12(&c, 7, &a, &dest, &nonce), "mint does NOT commit to the credited chain A");

    let verdict = peg_holds(&[attack]);
    assert!(verdict.is_err(), "the oracle MUST flag the B3.2 mint-from-nothing (it did not — the peg check is wrong)");
    let (broken, minted, credited) = verdict.unwrap_err();
    assert_eq!(broken, b, "the broken peg is chain B (the minted-for chain)");
    assert_eq!((minted, credited), (1000, 0), "B minted 1000 wrapped-Specie against 0 reserve backing");
}
