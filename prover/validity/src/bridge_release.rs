//! Bridge-in release core (rule:bridgein, rule:transition): the sub-transition that composes
//! the registry (balance) and the nullifier set for a block's op-type-4 releases.
//! This is the state half only; the coin insert into the state tree, the anchor-acceptance check
//! (rule:bridgein.1) and the batch-proof public-input binding are separate layers.
//!
//! The reserve check (balance[c] >= sum of releases at c) reads the registry it is given; the
//! block's bridge operations run in block order, each on the trees the previous one left. Each
//! nullifier is inserted against the carried root, so an intra-block duplicate is rejected.
//! Application is atomic: any reject rewinds both roots.

use std::collections::BTreeMap;


// spec: rule:bridgein
/// Release reject reasons shared with the C++ twin; InactivePool is a reserved, never-raised ordinal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseError {
    NotRegistered,
    InactivePool,
    ReserveUnderflow,
    ReplayedNullifier,
}

use crate::poseidon2_w24::{Consts24, Word12, ZERO12};

const RAMP_APPLY_H: u64 = crate::state_machine::AGG_LAG + 1;

/// A width-24 release record: chain_id, gross amount and nullifier.
#[derive(Clone, Copy, Debug)]
pub struct Release12 {
    pub chain_id: Word12,
    pub amount: u64,
    pub nf: Word12,
}

// spec: rule:bridgein, rule:releaseheight, rule:transition
/// Applies a block's releases atomically to the registry and nullifier set; no-op at ramp heights.
pub fn apply_releases_12(
    c: &Consts24,
    registry: &mut crate::registry_w24::Registry,
    nullifier: &mut crate::nullifier_w24::Nullifier,
    releases: &[Release12],
    height: u64,
) -> Result<(), ReleaseError> {
    if height <= crate::state_machine::AGG_LAG {
        return Ok(());
    }

    // The balance check reads `registry` as passed in: the running registry, after the block's
    // earlier bridge operations.
    let r_cp = registry.checkpoint();
    let n_cp = nullifier.checkpoint();

    let result = (|| {
        let mut per_chain: BTreeMap<[u32; 12], (Word12, u64)> = BTreeMap::new();
        for r in releases {
            let key = canon_12(&r.chain_id);
            let slot = per_chain.entry(key).or_insert((r.chain_id, 0));
            slot.1 = slot.1.checked_add(r.amount).expect("per-chain release sum overflows u64");
        }
        for (cid, sum) in per_chain.values() {
            if !registry.contains(cid) {
                return Err(ReleaseError::NotRegistered);
            }
            let bal = registry.balance(cid);
            if bal < *sum {
                return Err(ReleaseError::ReserveUnderflow);
            }
        }
        for r in releases {
            if nullifier.insert(c, &r.chain_id, &r.nf).is_err() {
                return Err(ReleaseError::ReplayedNullifier);
            }
            registry.debit(&r.chain_id, r.amount).map_err(|e| match e {
                crate::registry_w24::RegistryError::ReserveUnderflow => ReleaseError::ReserveUnderflow,
                crate::registry_w24::RegistryError::NotRegistered => ReleaseError::NotRegistered,
                _ => ReleaseError::ReserveUnderflow,
            })?;
        }
        Ok(())
    })();

    if result.is_err() {
        nullifier.revert_to(n_cp);
        registry.revert_to(r_cp);
    }
    result
}

fn canon_12(w: &Word12) -> [u32; 12] {
    use p3_field::PrimeField32;
    core::array::from_fn(|i| w[i].as_canonical_u32())
}

use crate::poseidon2_w24::hexw as hexw_12;

/// Emits bridge_release_kats.json at the 372-bit digest.
pub fn kat_json_12(c: &Consts24, spec_version: &str) -> String {
    use crate::bridge_register::{chain_id_12, param_words_of_12};
    use crate::nullifier_w24::{word_of, Nullifier};
    use crate::registry_w24::Registry;

    let cid_a = chain_id_12(c, &param_words_of_12(&[0xA1, 0xA2]));
    let cid_b = chain_id_12(c, &param_words_of_12(&[0xB1, 0xB2]));
    let ag = ZERO12;
    let mut registry = Registry::seeded();
    registry.register(&cid_a, &ag).unwrap();
    registry.register(&cid_b, &ag).unwrap();
    registry.credit(&cid_a, 300_000).unwrap();
    registry.credit(&cid_b, 250_000).unwrap();
    let mut nullifier = Nullifier::seeded();
    let pre_registry = hexw_12(&registry.root(c));
    let pre_nullifier = hexw_12(&nullifier.root(c));

    let block = [
        Release12 { chain_id: cid_a, amount: 25_000, nf: word_of(11) },
        Release12 { chain_id: cid_b, amount: 40_000, nf: word_of(22) },
        Release12 { chain_id: cid_a, amount: 10_000, nf: word_of(33) },
    ];
    apply_releases_12(c, &mut registry, &mut nullifier, &block, RAMP_APPLY_H).unwrap();
    let post_registry = hexw_12(&registry.root(c));
    let post_nullifier = hexw_12(&nullifier.root(c));
    let bal_a = registry.balance(&cid_a);
    let bal_b = registry.balance(&cid_b);

    let rel = |r: &Release12| {
        format!("{{ \"chain_id\": \"{}\", \"amount\": {}, \"nf\": \"{}\" }}", hexw_12(&r.chain_id), r.amount, hexw_12(&r.nf))
    };
    let block_json: Vec<String> = block.iter().map(|r| format!("    {}", rel(r))).collect();

    const RETIRED_MIN_INITIAL_LOCK: u64 = 210_000;
    let cid_bc = word_of(0xC1);
    let big = (1u64 << 32) - 1;
    let bcases: [(&str, u64, Vec<(u64, u32)>); 8] = [
        ("A_balance_eq_gross", 250_000, vec![(250_000, 1)]),
        ("A_prime_balance_eq_sum", 250_000, vec![(150_000, 10), (100_000, 11)]),
        ("B_balance_eq_gross_minus_1", 249_999, vec![(250_000, 2)]),
        ("C_below_retired_threshold_accepts", RETIRED_MIN_INITIAL_LOCK - 1, vec![(10_000, 3)]),
        ("D_minimal_reserve_covers_gross", crate::state_machine::MIN_LOCK_AMOUNT,
            vec![(crate::state_machine::MIN_LOCK_AMOUNT, 4)]),
        ("E_gross_eq_2p32_minus_1", big, vec![(big, 5)]),
        ("F_duplicate_nf", 300_000, vec![(10_000, 6), (10_000, 6)]),
        ("G_adjacent_nf", 300_000, vec![(10_000, 100), (10_000, 101)]),
    ];
    let mut bc_json: Vec<String> = Vec::new();
    for (name, balance, rels_spec) in &bcases {
        let mut reg = Registry::seeded();
        reg.register(&cid_bc, &ZERO12).unwrap();
        reg.credit(&cid_bc, *balance).unwrap();
        let mut nul = Nullifier::seeded();
        let rels: Vec<Release12> = rels_spec.iter().map(|(a, n)| Release12 { chain_id: cid_bc, amount: *a, nf: word_of(*n) }).collect();
        let expect = match apply_releases_12(c, &mut reg, &mut nul, &rels, RAMP_APPLY_H) {
            Ok(()) => "Ok",
            Err(ReleaseError::NotRegistered) => "NotRegistered",
            Err(ReleaseError::InactivePool) => "InactivePool",
            Err(ReleaseError::ReserveUnderflow) => "ReserveUnderflow",
            Err(ReleaseError::ReplayedNullifier) => "ReplayedNullifier",
        };
        let bal_after = reg.balance(&cid_bc);
        let rj: Vec<String> = rels_spec.iter().map(|(a, n)| format!("{{ \"amount\": {}, \"nf\": \"{}\" }}", a, hexw_12(&word_of(*n)))).collect();
        bc_json.push(format!(
            "    {{ \"name\": \"{name}\", \"chain_id\": \"{}\", \"balance\": {balance}, \"n_releases\": {}, \"releases\": [ {} ], \"expect\": \"{expect}\", \"balance_after\": {bal_after} }}",
            hexw_12(&cid_bc), rels_spec.len(), rj.join(", ")
        ));
    }

    format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"digest_width\": 24,\n  \"pre_reserves\": [ {{ \"chain_id\": \"{ca}\", \"balance\": 300000 }}, {{ \"chain_id\": \"{cb}\", \"balance\": 250000 }} ],\n  \"pre_registry_root\": \"{prer}\",\n  \"pre_nullifier_root\": \"{pren}\",\n  \"block\": [\n{block}\n  ],\n  \"post_registry_root\": \"{postr}\",\n  \"post_nullifier_root\": \"{postn}\",\n  \"balance_after\": [ {{ \"chain_id\": \"{ca}\", \"balance\": {bala} }}, {{ \"chain_id\": \"{cb}\", \"balance\": {balb} }} ],\n  \"boundary_cases\": [\n{bc}\n  ]\n}}\n",
        spec = spec_version,
        ca = hexw_12(&cid_a), cb = hexw_12(&cid_b),
        prer = pre_registry, pren = pre_nullifier,
        block = block_json.join(",\n"),
        postr = post_registry, postn = post_nullifier,
        bala = bal_a, balb = bal_b,
        bc = bc_json.join(",\n"),
    )
}

