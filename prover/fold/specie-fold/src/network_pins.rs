//! Network pins used by the fold base step and by native aggregate and history-receipt fixtures.
//! `gen_aggregate_kats` builds live-genesis fixtures from these constants, and the C ABI test
//! verifies them end to end. A pin edited here moves the circuit and the fixtures together.
//!
//! * `R_GENESIS_HEX`: the network-independent empty index-tree state root (conformance
//!   `r_genesis`), in the node's per-limb little-endian encoding.
//! * `REGTEST_GENESIS_ID_HEX` / `TESTNET_GENESIS_ID_HEX`: each live network's genesis header
//!   identifier (hashPow), the byte reverse of the displayed genesis hash. Mainnet's genesis is not
//!   cut yet and stays `None` in the table, which fails closed. The table is welded into the
//!   circuit, so a change here needs a verifier-key re-bake (`ci/rebake.sh`; see `canonicity.rs`).
use specie_prover::signing_domain::Network;

pub const R_GENESIS_HEX: &str = "5d380d0b121c0950d1743c00a81da830328414164e8c2263e62ad4422fac08497b2ec35f4fb11a379ebd2a0c0d27b234";
pub const REGTEST_GENESIS_ID_HEX: &str = "6ce4c35f48c44dbb8d48cb73957b5c8f5c726a3df4adbdd72ca510fe90b26877";
pub const TESTNET_GENESIS_ID_HEX: &str = "b6d028952c87197c21a45d829fcf58b6c356c728af29b578b85da5fe3e58deac";

/// Maps each network to its pinned genesis id; None means the genesis is not cut yet.
pub fn genesis_network_table() -> Vec<(Network, Option<&'static str>)> {
    vec![
        (Network::Mainnet, None),
        (Network::Testnet, Some(TESTNET_GENESIS_ID_HEX)),
        (Network::Regtest, Some(REGTEST_GENESIS_ID_HEX)),
    ]
}

/// Checks the shipped table: each network once, ids are 32-byte hex, no duplicates.
pub fn genesis_network_table_is_well_formed() -> Result<(), String> {
    genesis_network_table_is_well_formed_in(&genesis_network_table())
}

/// Applies the well-formedness rule to an arbitrary table so tests use the real validator.
pub fn genesis_network_table_is_well_formed_in(rows: &[(Network, Option<&str>)]) -> Result<(), String> {
    let mut nets: Vec<u32> = rows.iter().map(|(n, _)| n.network_id()).collect();
    nets.sort_unstable();
    if nets.windows(2).any(|w| w[0] == w[1]) { return Err("a network appears twice in the table".into()); }
    for n in Network::ALL {
        if !rows.iter().any(|(m, _)| *m == n) { return Err(format!("{n} is absent from the table")); }
    }
    let mut ids: Vec<&str> = rows.iter().filter_map(|(_, h)| *h).collect();
    for h in &ids {
        if h.len() != 64 || !h.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("genesis id {h} is not 32 bytes of hex"));
        }
    }
    ids.sort_unstable();
    if let Some(w) = ids.windows(2).find(|w| w[0] == w[1]) {
        return Err(format!("two networks claim genesis {}", w[0]));
    }
    Ok(())
}

/// Resolves a genesis id to its network; an unpinned id yields None (fail-closed).
pub fn network_of_genesis(id: &[u8; 32]) -> Option<Network> {
    genesis_network_table_is_well_formed().expect("the genesis table is a consensus constant");
    genesis_network_table().into_iter().find_map(|(n, h)| {
        let h = h?;
        (dehex(h).as_slice() == id.as_slice()).then_some(n)
    })
}

pub fn dehex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}
/// Returns the pinned genesis id that test chains must anchor on (regtest's).
pub fn fixture_genesis_id() -> [u8; 32] { live_genesis_id(true) }

/// Returns the pinned genesis id for regtest (ring depth 3) or testnet/mainnet (depth 7).
pub fn live_genesis_id(regtest: bool) -> [u8; 32] {
    dehex(if regtest { REGTEST_GENESIS_ID_HEX } else { TESTNET_GENESIS_ID_HEX }).try_into().unwrap()
}
pub fn r_genesis() -> [u8; 48] { dehex(R_GENESIS_HEX).try_into().unwrap() }

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_genesis_table_is_well_formed() {
        genesis_network_table_is_well_formed().expect("the shipped table");
    }

    #[test]
    fn genesis_pin_coverage_is_recorded() {
        let missing: Vec<String> = genesis_network_table().into_iter()
            .filter(|(_, h)| h.is_none()).map(|(n, _)| n.to_string()).collect();
        assert_eq!(missing, vec!["mainnet"],
                   "mainnet's genesis has not been cut under the width-24 profile; regtest and \
                    testnet use the node's 292-byte genesis IDs");
    }

    #[test]
    fn an_unknown_genesis_authenticates_as_no_network() {
        assert_eq!(network_of_genesis(&[0u8; 32]), None, "the zero id");
        assert_eq!(network_of_genesis(&[0xFFu8; 32]), None, "an all-ones id");
        let mut near = <[u8; 32]>::try_from(dehex(TESTNET_GENESIS_ID_HEX).as_slice()).unwrap();
        near[0] ^= 1;
        assert_eq!(network_of_genesis(&near), None, "one bit off a real pin is NOT that network");
    }

    #[test]
    fn each_pinned_genesis_resolves_to_its_own_network() {
        for (n, h) in genesis_network_table() {
            let Some(h) = h else { continue };
            let id = <[u8; 32]>::try_from(dehex(h).as_slice()).unwrap();
            assert_eq!(network_of_genesis(&id), Some(n), "{n}'s pin must resolve to {n}");
        }
    }

    #[test]
    fn conflicting_and_malformed_mappings_are_refused() {
        let check = genesis_network_table_is_well_formed_in;
        let t = TESTNET_GENESIS_ID_HEX;
        let r = REGTEST_GENESIS_ID_HEX;
        let long_bad = "z".repeat(64);
        assert!(check(&[(Network::Mainnet, None), (Network::Testnet, Some(t)), (Network::Regtest, Some(r))]).is_ok());
        assert!(check(&[(Network::Mainnet, Some(t)), (Network::Testnet, Some(t)), (Network::Regtest, Some(r))])
                .unwrap_err().contains("two networks claim genesis"));
        assert!(check(&[(Network::Mainnet, None), (Network::Mainnet, Some(t)), (Network::Testnet, Some(t)),
                        (Network::Regtest, Some(r))]).unwrap_err().contains("appears twice"));
        assert!(check(&[(Network::Mainnet, None), (Network::Testnet, Some(t))]).unwrap_err().contains("absent"));
        assert!(check(&[(Network::Mainnet, None), (Network::Testnet, Some("beef")), (Network::Regtest, Some(r))])
                .unwrap_err().contains("not 32 bytes"));
        assert!(check(&[(Network::Mainnet, None), (Network::Testnet, Some(&long_bad)), (Network::Regtest, Some(r))])
                .unwrap_err().contains("not 32 bytes"));
    }

    #[test]
    fn the_shipped_table_is_validated_by_the_same_entry_point() {
        let rows = genesis_network_table();
        assert_eq!(genesis_network_table_is_well_formed(), genesis_network_table_is_well_formed_in(&rows));
    }
}
