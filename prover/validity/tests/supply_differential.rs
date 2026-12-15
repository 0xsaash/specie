//! End-to-end whole-state supply differential (spec Ch11 supply invariant).
//!
//! Checks that across a multi-block run, total live value equals net issuance:
//!   live + ring + reserve == sum over heights of (emission - burned),
//! where burned = realized fees (ordinary txs and v2 locks) + F_FEE per release (gross release debit).
//! The per-block welds and the emission KAT each pin one piece; this test asserts the aggregate.
//! It uses the real consensus arithmetic (emission, realized_fee, sec_fee, F_FEE) over a model that
//! tracks only sums: realized fee burned, security fee redistributed to the coinbase, lock moves
//! live to reserve, release debits the reserve gross. A second test perturbs the rules and asserts
//! the invariant breaks. Runs under plain `cargo test`, no proving.

use std::collections::BTreeMap;

use specie_prover::state_machine::{emission, realized_fee, sec_fee, vsize, F_FEE, HALVING_INTERVAL};

const MATURITY: u64 = 4;

#[derive(Default)]
struct Supply {
    live: u128,
    ring: Vec<(u64, u64)>,
    reserve: BTreeMap<u32, u64>,
    total_emission: u128,
    total_burned: u128,
}

struct Tx { sin: u64, n_in: u64, n_out: u64, a_lock: Option<(u32, u64)> }

impl Supply {
    fn sum_ring(&self) -> u128 { self.ring.iter().map(|&(a, _)| a as u128).sum() }
    fn sum_reserve(&self) -> u128 { self.reserve.values().map(|&a| a as u128).sum() }

    fn imbalance(&self) -> i128 {
        (self.live + self.sum_ring() + self.sum_reserve()) as i128
            - (self.total_emission as i128 - self.total_burned as i128)
    }

    fn apply_block(&mut self, h: u64, b: u64, txs: &[Tx], releases: &[(u32, u64, bool)]) {
        let (matured, still): (Vec<_>, Vec<_>) =
            std::mem::take(&mut self.ring).into_iter().partition(|&(_, m)| m == h);
        for (amt, _) in matured { self.live += amt as u128; }
        self.ring = still;

        let mut sec_to_coinbase = 0u64;
        for tx in txs {
            let ver = if tx.a_lock.is_some() { 2u8 } else { 1u8 };
            let rfee = realized_fee(b, vsize(ver, tx.n_in as usize, tx.n_out as usize));
            let sfee = sec_fee(h, tx.sin);
            let a_lock = tx.a_lock.map(|(_, a)| a).unwrap_or(0);
            let leaving = rfee + sfee + a_lock;
            assert!(tx.sin >= leaving, "conserving tx: Σin ≥ realized+sec+a_lock");
            self.live -= leaving as u128;
            self.total_burned += rfee as u128;
            sec_to_coinbase += sfee;
            if let Some((cid, a)) = tx.a_lock { *self.reserve.entry(cid).or_insert(0) += a; }
        }

        for &(cid, net, honest) in releases {
            if honest {
                let bal = self.reserve.get_mut(&cid).expect("registered pool");
                *bal = bal.checked_sub(net + F_FEE).expect("reserve ≥ net + F_FEE");
                self.total_burned += F_FEE as u128;
            }
            self.live += net as u128;
        }

        self.ring.push((emission(h) + sec_to_coinbase, h + MATURITY));
        self.total_emission += emission(h) as u128;
    }
}

#[test]
fn supply_differential_holds_end_to_end() {
    let mut s = Supply::default();
    let b = 64u64;
    let cid = 7u32;
    const SEED: i128 = 50_000_000;
    s.live = SEED as u128;

    let heights = [
        1u64, 2, 3, 4, 5, 6, 7, 8,
        HALVING_INTERVAL - 1, HALVING_INTERVAL, HALVING_INTERVAL + 1,
        6 * HALVING_INTERVAL, 6 * HALVING_INTERVAL + 1,
    ];
    for (i, &h) in heights.iter().enumerate() {
        let mut txs = vec![Tx { sin: 1_000_000, n_in: 1, n_out: 2, a_lock: None }];
        if i % 3 == 1 {
            txs.push(Tx { sin: 500_000, n_in: 1, n_out: 1, a_lock: Some((cid, 250_000)) });
        }
        s.apply_block(h, b, &txs, &[]);
        assert_eq!(s.imbalance(), SEED, "supply differential must hold at height {h}");
    }

    s.apply_block(200, b, &[Tx { sin: 500_000, n_in: 1, n_out: 1, a_lock: Some((cid, 300_000)) }], &[]);
    assert_eq!(s.imbalance(), SEED, "balanced after the funding lock");
    assert!(*s.reserve.get(&cid).unwrap() >= 100_000 + F_FEE);
    s.apply_block(201, b, &[], &[(cid, 100_000, true)]);
    assert_eq!(s.imbalance(), SEED, "balanced after a GROSS-debited release (F_FEE burned, accounted)");
}

#[test]
fn supply_differential_phantom_mint_breaks() {
    let mut s = Supply::default();
    let b = 64u64;
    let cid = 9u32;
    const SEED: i128 = 50_000_000;
    let net = 100_000u64;
    s.live = SEED as u128;

    s.apply_block(1, b, &[Tx { sin: 500_000, n_in: 1, n_out: 1, a_lock: Some((cid, 300_000)) }], &[]);
    assert_eq!(s.imbalance(), SEED, "balanced after funding lock");

    s.apply_block(2, b, &[], &[(cid, net, false)]);
    assert_eq!(s.imbalance() - SEED, net as i128,
        "a phantom-mint release (no reserve debit) MUST break the supply differential by exactly the minted `net`");
}
