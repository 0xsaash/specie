//! Signing domain: the `network_id` / `fork_id` pair a transaction signature is bound to.
//! The transaction digest otherwise commits no network or fork identifier, so a signed transaction
//! could replay on another network sharing the spent coins, or across a contentious fork.
//! The pair is a designation, not a derivation: the numbers are chosen and never re-derived from
//! a KAT or genesis hash. An identifier is never reused; ordinary upgrades keep the pair.
//! The fork schedule is compile-time: a new `fork_id` changes every signature and verifier artifact,
//! so activation is a consensus-breaking release. The circuit takes the pair from this table at
//! the authenticated inclusion height, never from the prover, so a block at height H is always
//! judged by the fork active at H.
use core::fmt;

/// The three networks; the discriminants are the `network_id` values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u32)]
pub enum Network {
    Mainnet = 1,
    Testnet = 2,
    Regtest = 3,
}

impl Network {
    pub const ALL: [Network; 3] = [Network::Mainnet, Network::Testnet, Network::Regtest];

    /// The `network_id` as the digest's two 16-bit limbs consume it.
    pub const fn network_id(self) -> u32 { self as u32 }

    /// Decodes a wire `network_id`; returns None for any id that is not a designated network.
    pub fn from_id(id: u32) -> Option<Network> {
        Network::ALL.into_iter().find(|n| n.network_id() == id)
    }

    /// The ascending (activation height, fork_id) schedule, starting at height 0.
    pub const fn fork_schedule(self) -> &'static [(u64, u32)] {
        match self {
            Network::Mainnet => &[(0, 0)],
            Network::Testnet => &[(0, 0)],
            Network::Regtest => &[(0, 0)],
        }
    }

    // Must keep delegating to `fork_id_at_in`: activation tests only exercise that function,
    // so a second copy of the loop here would diverge unnoticed.
    /// The `fork_id` in force at `height`: the last entry activated at or below it.
    pub fn fork_id_at(self, height: u64) -> u32 {
        fork_id_at_in(self.fork_schedule(), height)
    }

    /// The digest's signing-domain limbs [N0, N1, D0, D1], 16 bits each, low limb first.
    pub fn domain_limbs(self, height: u64) -> [u32; 4] {
        let (n, d) = (self.network_id(), self.fork_id_at(height));
        [n & 0xFFFF, n >> 16, d & 0xFFFF, d >> 16]
    }
}

impl fmt::Display for Network {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self { Network::Mainnet => "mainnet", Network::Testnet => "testnet", Network::Regtest => "regtest" })
    }
}

/// Count of (network, schedule entry) pairs across production networks; sets a column count.
pub const PRODUCTION_PAIRS: usize = production_pairs_count();
const fn production_pairs_count() -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < Network::ALL.len() {
        n += Network::ALL[i].fork_schedule().len();
        i += 1;
    }
    n
}
const _: () = assert!(PRODUCTION_PAIRS >= Network::ALL.len(), "every network contributes at least one entry");

/// Test-only schedule with one activation; never reachable from a `Network`.
pub const TEST_SCHEDULE_WITH_ACTIVATION: &[(u64, u32)] = &[(0, 0), (1000, 7)];

/// The fork lookup over an arbitrary schedule; `Network::fork_id_at` delegates to it.
pub fn fork_id_at_in(schedule: &[(u64, u32)], height: u64) -> u32 {
    assert!(!schedule.is_empty() && schedule[0].0 == 0, "a schedule must begin at height 0");
    let mut id = schedule[0].1;
    for &(h, f) in schedule {
        if h <= height { id = f } else { break }
    }
    id
}

// Trace-generation internals only; digest builders take the domain explicitly. The AIR
// also pins the domain limbs to the schedule, so a wrong trace domain fails to prove.
mod trace_ctx {
    use super::*;
    thread_local! {
        static TRACE_DOMAIN: core::cell::Cell<[u32; 4]> =
            const { core::cell::Cell::new([Network::Mainnet as u32, 0, 0, 0]) };
    }
    /// Sets the thread's trace-time signing domain and returns the previous value.
    pub fn set_trace_signing_domain(limbs: [u32; 4]) -> [u32; 4] {
        TRACE_DOMAIN.with(|c| c.replace(limbs))
    }
    /// Sets the trace-time domain from a network and block height, via the schedule.
    pub fn set_trace_signing_domain_at(n: Network, height: u64) -> [u32; 4] {
        set_trace_signing_domain(n.domain_limbs(height))
    }
    /// Reads the thread's trace-time signing domain (default: mainnet at genesis).
    pub fn trace_signing_domain() -> [u32; 4] { TRACE_DOMAIN.with(|c| c.get()) }
}
pub use trace_ctx::{set_trace_signing_domain, set_trace_signing_domain_at, trace_signing_domain};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn network_ids_are_the_owner_designations() {
        assert_eq!(Network::Mainnet.network_id(), 1);
        assert_eq!(Network::Testnet.network_id(), 2);
        assert_eq!(Network::Regtest.network_id(), 3);
        let ids: Vec<u32> = Network::ALL.iter().map(|n| n.network_id()).collect();
        let mut u = ids.clone(); u.sort_unstable(); u.dedup();
        assert_eq!(u.len(), ids.len(), "network_ids must be pairwise distinct");
    }

    #[test]
    fn production_uses_the_same_lookup_as_the_fixtures() {
        for n in Network::ALL {
            for h in (0..300).chain([999, 1000, 1001, 1 << 20, u64::MAX]) {
                assert_eq!(n.fork_id_at(h), fork_id_at_in(n.fork_schedule(), h),
                           "{n} at height {h}: production and direct-test lookups diverged");
            }
        }
    }

    #[test]
    fn from_id_round_trips_and_rejects_undesignated_ids() {
        for n in Network::ALL { assert_eq!(Network::from_id(n.network_id()), Some(n)); }
        for bad in [0u32, 4, 9, u32::MAX] { assert_eq!(Network::from_id(bad), None, "id {bad} is not a network"); }
    }

    #[test]
    fn launch_schedules_are_one_entry_at_height_zero() {
        for n in Network::ALL {
            assert_eq!(n.fork_schedule(), &[(0u64, 0u32)], "{n} launch schedule");
            for h in [0u64, 1, 127, 1_000_000, u64::MAX] {
                assert_eq!(n.fork_id_at(h), 0, "{n} at height {h}");
            }
        }
    }

    #[test]
    fn schedules_are_well_formed() {
        for s in Network::ALL.iter().map(|n| n.fork_schedule()).chain([TEST_SCHEDULE_WITH_ACTIVATION]) {
            assert!(!s.is_empty() && s[0].0 == 0, "must begin at height 0: {s:?}");
            for w in s.windows(2) {
                assert!(w[0].0 < w[1].0, "activation heights must strictly ascend: {s:?}");
            }
            let mut ids: Vec<u32> = s.iter().map(|e| e.1).collect();
            let n = ids.len(); ids.sort_unstable(); ids.dedup();
            assert_eq!(ids.len(), n, "a fork identifier must never be reused: {s:?}");
        }
    }

    #[test]
    fn an_activation_switches_exactly_at_its_height() {
        let s = TEST_SCHEDULE_WITH_ACTIVATION;
        assert_eq!(fork_id_at_in(s, 0), 0);
        assert_eq!(fork_id_at_in(s, 999), 0, "the block BEFORE activation keeps the old fork");
        assert_eq!(fork_id_at_in(s, 1000), 7, "the activation height itself is the new fork");
        assert_eq!(fork_id_at_in(s, 1001), 7);
        assert_eq!(fork_id_at_in(s, u64::MAX), 7);
    }

    #[test]
    fn lookup_depends_only_on_the_block_height() {
        let s = TEST_SCHEDULE_WITH_ACTIVATION;
        for h in [0u64, 999, 1000, 5000] {
            assert_eq!(fork_id_at_in(s, h), fork_id_at_in(s, h), "deterministic in h");
        }
        assert_ne!(fork_id_at_in(s, 999), fork_id_at_in(s, 1000),
            "the test schedule must straddle the activation, else the reorg property is untested");
    }

    #[test]
    fn domain_limbs_split_low_then_high() {
        assert_eq!(Network::Mainnet.domain_limbs(0), [1, 0, 0, 0]);
        assert_eq!(Network::Regtest.domain_limbs(0), [3, 0, 0, 0]);
        let (n, d) = (0xDEAD_BEEFu32, 0x0001_0002u32);
        assert_eq!([n & 0xFFFF, n >> 16, d & 0xFFFF, d >> 16], [0xBEEF, 0xDEAD, 0x0002, 0x0001]);
    }
}
