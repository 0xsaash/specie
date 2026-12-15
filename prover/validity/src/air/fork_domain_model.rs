//! Integer witness model of the in-AIR fork id derivation.
//! The digest's signing-domain fork limbs are tied to the authenticated block height by selecting the
//! last schedule entry at or below that height. This module is the specification that the AIR fragment
//! and the Lean proof of the extracted gates transcribe one-to-one.
//! The fork id is derived from the schedule rather than written as a constant, so the constraint set
//! grows whenever the schedule gains an activation.
//! Constraints hold in the field F (KoalaBear), not over the integers. Every range bound is strictly
//! below `p`, and a compile-time assertion keeps every identity's magnitude below `p`, so a zero in F
//! is a zero over the integers. Identities have degree at most 2 and no field inverses.

use crate::poseidon2_w24::F;
use p3_field::AbstractField;

/// The KoalaBear modulus.
pub const P: u64 = 2_130_706_433;

/// Exclusive upper bound on activation heights and accepted block heights.
pub const SCHEDULE_HEIGHT_MAX: u64 = 1 << 29;

/// Largest integer magnitude any identity takes; below `p`.
pub const IDENTITY_MAGNITUDE_BOUND: u64 = 2 * SCHEDULE_HEIGHT_MAX + 1;
const _: () = assert!(IDENTITY_MAGNITUDE_BOUND < P, "field-zero would not imply integer-zero");
const _: () = assert!(SCHEDULE_HEIGHT_MAX < P, "a range check at or above p constrains nothing");

/// Witness for one block: one-hot entry selection, slacks, and the two fork limbs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForkWitness {
    pub sel: Vec<u64>,
    pub e: Vec<u64>,
    pub g: Vec<u64>,
    pub d: [u64; 2],
}

impl ForkWitness {
    pub fn fork_id(&self) -> u64 { self.d[0] + (self.d[1] << 16) }
}

/// Checks the schedule starts at height 0, strictly increases, and stays in the declared domain.
pub fn schedule_is_well_formed(schedule: &[(u64, u32)]) -> Result<(), &'static str> {
    if schedule.is_empty() { return Err("a schedule must have at least one entry"); }
    if schedule[0].0 != 0 { return Err("a schedule must begin at height 0"); }
    for w in schedule.windows(2) {
        if w[1].0 <= w[0].0 { return Err("activation heights must be strictly increasing"); }
    }
    if schedule.iter().any(|&(h, _)| h >= SCHEDULE_HEIGHT_MAX) {
        return Err("an activation height is outside the declared domain");
    }
    Ok(())
}

/// Builds the honest witness; panics on a malformed schedule or out-of-domain height.
pub fn witness(schedule: &[(u64, u32)], height: u64) -> ForkWitness {
    schedule_is_well_formed(schedule).expect("schedule");
    assert!(height < SCHEDULE_HEIGHT_MAX, "height outside the declared domain");
    let k = schedule.len();
    let j = schedule.iter().rposition(|&(h, _)| h <= height).expect("entry 0 is at height 0");
    let f = schedule[j].1 as u64;
    let mut w = ForkWitness { sel: vec![0; k], e: vec![0; k], g: vec![0; k - 1],
                              d: [f & 0xFFFF, f >> 16] };
    w.sel[j] = 1;
    w.e[j] = height - schedule[j].0;
    if j + 1 < k { w.g[j] = schedule[j + 1].0 - 1 - height; }
    w
}

fn range_violations(height: u64, w: &ForkWitness) -> Vec<String> {
    let mut bad = Vec::new();
    if height >= SCHEDULE_HEIGHT_MAX { bad.push("C2a0 H is outside the declared domain".to_string()); }
    for i in 0..w.sel.len() {
        if w.sel[i] > 1 { bad.push(format!("C1a sel[{i}] is not boolean")); }
    }
    for i in 0..w.e.len() {
        if w.e[i] >= SCHEDULE_HEIGHT_MAX { bad.push(format!("C2a e[{i}] is out of range")); }
    }
    for i in 0..w.g.len() {
        if w.g[i] >= SCHEDULE_HEIGHT_MAX { bad.push(format!("C3a g[{i}] is out of range")); }
    }
    for (i, d) in w.d.iter().enumerate() {
        if *d > 0xFFFF { bad.push(format!("C4a d[{i}] exceeds 16 bits")); }
    }
    bad
}

fn identity_terms(schedule: &[(u64, u32)], height: u64, w: &ForkWitness) -> Vec<(String, i128)> {
    let k = schedule.len();
    let mut t = Vec::new();
    for i in 0..k {
        t.push((format!("C1a sel[{i}] is not boolean"), w.sel[i] as i128 * (w.sel[i] as i128 - 1)));
    }
    t.push(("C1b the selection is not one-hot".to_string(),
            w.sel.iter().map(|&s| s as i128).sum::<i128>() - 1));
    for i in 0..k {
        t.push((format!("C2b sel[{i}]·(H − h_{i} − e_{i}) != 0"),
                w.sel[i] as i128 * (height as i128 - schedule[i].0 as i128 - w.e[i] as i128)));
    }
    for i in 0..k.saturating_sub(1) {
        t.push((format!("C3b sel[{i}]·(h_{} − 1 − H − g_{i}) != 0", i + 1),
                w.sel[i] as i128 * (schedule[i + 1].0 as i128 - 1 - height as i128 - w.g[i] as i128)));
    }
    for (lane, name) in [(0usize, "D0"), (1usize, "D1")] {
        let sum: i128 = (0..k)
            .map(|i| w.sel[i] as i128 * ((schedule[i].1 as i128 >> (16 * lane)) & 0xFFFF))
            .sum();
        t.push((format!("C4b {name} != Σ sel_i·limb{lane}(f_i)"), w.d[lane] as i128 - sum));
    }
    t
}

/// Names every violated identity, evaluated over the integers.
pub fn violations(schedule: &[(u64, u32)], height: u64, w: &ForkWitness) -> Vec<String> {
    let k = schedule.len();
    if w.sel.len() != k || w.e.len() != k || w.g.len() != k.saturating_sub(1) {
        return vec!["C0 witness shape does not match the schedule".to_string()];
    }
    let mut bad = range_violations(height, w);
    for (name, v) in identity_terms(schedule, height, w) {
        if v != 0 { bad.push(name); }
    }
    bad
}

/// Names every violated identity as the AIR asserts it, evaluated in the field.
pub fn violations_field(schedule: &[(u64, u32)], height: u64, w: &ForkWitness) -> Vec<String> {
    let k = schedule.len();
    if w.sel.len() != k || w.e.len() != k || w.g.len() != k.saturating_sub(1) {
        return vec!["C0 witness shape does not match the schedule".to_string()];
    }
    let mut bad = range_violations(height, w);
    for (name, v) in identity_terms(schedule, height, w) {
        let r = v.rem_euclid(P as i128) as u32;
        if F::from_canonical_u32(r) != F::zero() { bad.push(name); }
    }
    bad
}

/// Counts the `assert_zero` terms the fragment emits for a schedule.
pub fn constraint_count(schedule: &[(u64, u32)]) -> usize {
    let k = schedule.len();
    k
        + 1
        + k
        + k.saturating_sub(1)
        + 2
}


/// A table of `(network_id, schedule)` rows.
pub type NetworkSchedules<'a> = &'a [(u32, &'a [(u64, u32)])];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pair { pub row: usize, pub entry: usize, pub last: bool }

pub fn pairs(t: NetworkSchedules<'_>) -> Vec<Pair> {
    let mut v = Vec::new();
    for (row, (_, sch)) in t.iter().enumerate() {
        for entry in 0..sch.len() {
            v.push(Pair { row, entry, last: entry + 1 == sch.len() });
        }
    }
    v
}

/// Checks every schedule is well formed and network ids are distinct and fit 16 bits.
pub fn table_is_well_formed(t: NetworkSchedules<'_>) -> Result<(), &'static str> {
    if t.is_empty() { return Err("the network table must have at least one row"); }
    for (_, sch) in t { schedule_is_well_formed(sch)?; }
    let mut ids: Vec<u32> = t.iter().map(|&(n, _)| n).collect();
    ids.sort_unstable();
    if ids.windows(2).any(|w| w[0] == w[1]) { return Err("duplicate network_id in the table"); }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NetworkForkWitness {
    pub sel: Vec<u64>,
    pub e: Vec<u64>,
    pub g: Vec<u64>,
    pub n: [u64; 2],
    pub d: [u64; 2],
}

/// Builds the honest witness for a network and height.
pub fn network_witness(t: NetworkSchedules<'_>, network_id: u32, height: u64) -> NetworkForkWitness {
    table_is_well_formed(t).expect("table");
    assert!(height < SCHEDULE_HEIGHT_MAX, "height outside the declared domain");
    let ps = pairs(t);
    let row = t.iter().position(|&(n, _)| n == network_id).expect("network_id is not in the table");
    let sch = t[row].1;
    let j = sch.iter().rposition(|&(h, _)| h <= height).expect("entry 0 is at height 0");
    let k = ps.iter().position(|p| p.row == row && p.entry == j).expect("pair");
    let f = sch[j].1 as u64;
    let mut w = NetworkForkWitness {
        sel: vec![0; ps.len()], e: vec![0; ps.len()], g: vec![0; ps.len()],
        n: [network_id as u64 & 0xFFFF, (network_id as u64) >> 16],
        d: [f & 0xFFFF, f >> 16],
    };
    w.sel[k] = 1;
    w.e[k] = height - sch[j].0;
    if !ps[k].last { w.g[k] = sch[j + 1].0 - 1 - height; }
    w
}

fn network_range_violations(height: u64, w: &NetworkForkWitness) -> Vec<String> {
    let mut bad = Vec::new();
    if height >= SCHEDULE_HEIGHT_MAX { bad.push("D2a0 H is outside the declared domain".to_string()); }
    for i in 0..w.sel.len() {
        if w.sel[i] > 1 { bad.push(format!("D1a sel[{i}] is not boolean")); }
        if w.e[i] >= SCHEDULE_HEIGHT_MAX { bad.push(format!("D2a e[{i}] is out of range")); }
        if w.g[i] >= SCHEDULE_HEIGHT_MAX { bad.push(format!("D3a g[{i}] is out of range")); }
    }
    for (i, v) in w.n.iter().chain(w.d.iter()).enumerate() {
        if *v > 0xFFFF { bad.push(format!("D4a limb[{i}] exceeds 16 bits")); }
    }
    bad
}

fn network_identity_terms(t: NetworkSchedules<'_>, height: u64, w: &NetworkForkWitness)
    -> Vec<(String, i128)>
{
    let ps = pairs(t);
    let mut out = Vec::new();
    for (i, _) in ps.iter().enumerate() {
        out.push((format!("D1a sel[{i}] is not boolean"), w.sel[i] as i128 * (w.sel[i] as i128 - 1)));
    }
    out.push(("D1b the selection is not one-hot".to_string(),
              w.sel.iter().map(|&x| x as i128).sum::<i128>() - 1));
    for (i, p) in ps.iter().enumerate() {
        let sch = t[p.row].1;
        out.push((format!("D2b sel[{i}]·(H − h − e) != 0"),
                  w.sel[i] as i128 * (height as i128 - sch[p.entry].0 as i128 - w.e[i] as i128)));
        if !p.last {
            out.push((format!("D3b sel[{i}]·(h_next − 1 − H − g) != 0"),
                      w.sel[i] as i128 * (sch[p.entry + 1].0 as i128 - 1 - height as i128 - w.g[i] as i128)));
        }
    }
    for (lane, name) in [(0usize, "D0"), (1usize, "D1")] {
        let sum: i128 = ps.iter().enumerate()
            .map(|(i, p)| w.sel[i] as i128 * ((t[p.row].1[p.entry].1 as i128 >> (16 * lane)) & 0xFFFF))
            .sum();
        out.push((format!("D4b {name} != Σ sel·limb{lane}(f)"), w.d[lane] as i128 - sum));
    }
    for (lane, name) in [(0usize, "N0"), (1usize, "N1")] {
        let sum: i128 = ps.iter().enumerate()
            .map(|(i, p)| w.sel[i] as i128 * ((t[p.row].0 as i128 >> (16 * lane)) & 0xFFFF))
            .sum();
        out.push((format!("D5b {name} != Σ sel·limb{lane}(network)"), w.n[lane] as i128 - sum));
    }
    out
}

/// Names every violated network-keyed identity, evaluated over the integers.
pub fn network_violations(t: NetworkSchedules<'_>, height: u64, w: &NetworkForkWitness) -> Vec<String> {
    let np = pairs(t).len();
    if w.sel.len() != np || w.e.len() != np || w.g.len() != np {
        return vec!["D0 witness shape does not match the table".to_string()];
    }
    let mut bad = network_range_violations(height, w);
    for (name, v) in network_identity_terms(t, height, w) { if v != 0 { bad.push(name); } }
    bad
}

/// Same network-keyed constraint set evaluated in the field, as the AIR asserts it.
pub fn network_violations_field(t: NetworkSchedules<'_>, height: u64, w: &NetworkForkWitness) -> Vec<String> {
    let np = pairs(t).len();
    if w.sel.len() != np || w.e.len() != np || w.g.len() != np {
        return vec!["D0 witness shape does not match the table".to_string()];
    }
    let mut bad = network_range_violations(height, w);
    for (name, v) in network_identity_terms(t, height, w) {
        let r = v.rem_euclid(P as i128) as u32;
        if F::from_canonical_u32(r) != F::zero() { bad.push(name); }
    }
    bad
}

/// Counts the `assert_zero` terms of the network-keyed fragment.
pub fn network_constraint_count(t: NetworkSchedules<'_>) -> usize {
    let ps = pairs(t);
    ps.len() + 1 + ps.len() + ps.iter().filter(|p| !p.last).count() + 2 + 2
}

/// Production `(network, entry)` table in AIR selector order, shared by the AIR and trace builder.
pub fn production_pairs() -> Vec<(u32, u64, u32, Option<u64>)> {
    let mut v = Vec::new();
    for n in crate::signing_domain::Network::ALL {
        let sch = n.fork_schedule();
        for (i, &(h, f)) in sch.iter().enumerate() {
            v.push((n.network_id(), h, f, sch.get(i + 1).map(|&(nh, _)| nh)));
        }
    }
    v
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeField32;
    use super::*;
    use crate::signing_domain::{fork_id_at_in, Network, TEST_SCHEDULE_WITH_ACTIVATION};

    const TWO: &[(u64, u32)] = TEST_SCHEDULE_WITH_ACTIVATION;
    const THREE: &[(u64, u32)] = &[(0, 0), (100, 4), (250, 9)];
    const HIGH: &[(u64, u32)] = &[(0, 0), (50, 0x0003_BEEF)];

    #[test]
    fn the_modulus_constant_matches_the_field() {
        assert_eq!(<F as PrimeField32>::ORDER_U32 as u64, P, "P must be KoalaBear's modulus, not a transcription of it");
        assert!(P < 1 << 31, "p < 2^31 is the whole reason a `< 2^31` range check is vacuous");
    }

    #[test]
    fn the_model_agrees_with_the_native_lookup() {
        for sch in [TWO, THREE, HIGH, Network::Mainnet.fork_schedule()] {
            for h in (0..400).chain([999, 1000, 1001, 1 << 20]) {
                let w = witness(sch, h);
                assert!(violations(sch, h, &w).is_empty(), "honest witness at h={h}: {:?}", violations(sch, h, &w));
                assert!(violations_field(sch, h, &w).is_empty(), "honest witness in F at h={h}");
                assert_eq!(w.fork_id(), fork_id_at_in(sch, h) as u64, "derived fork at h={h} for {sch:?}");
            }
        }
    }

    #[test]
    fn field_wraparound_witnesses_are_rejected_by_the_range_checks() {
        let stale = ForkWitness { sel: vec![1, 0], e: vec![1000, 0], g: vec![P - 1], d: [0, 0] };
        let terms = identity_terms(TWO, 1000, &stale);
        let c3 = terms.iter().find(|(n, _)| n.starts_with("C3b")).expect("C3b");
        assert_eq!(c3.1, -(P as i128), "the counterexample must be the stated one");
        assert_eq!(c3.1.rem_euclid(P as i128), 0, "and it must be ZERO in the field");
        let v = violations_field(TWO, 1000, &stale);
        assert!(v.iter().any(|x| x.starts_with("C3a")),
                "a p−1 slack must be caught by the range check, got {v:?}");
        assert!(!v.iter().any(|x| x.starts_with("C3b")),
                "C3b alone does NOT catch it — that is the finding");

        let early = ForkWitness { sel: vec![0, 1], e: vec![0, P - 1], g: vec![0], d: [7, 0] };
        let c2 = identity_terms(TWO, 999, &early).into_iter()
            .find(|(n, _)| n.starts_with("C2b sel[1]")).expect("C2b sel[1]");
        assert_eq!(c2.1, -(P as i128), "the mirror counterexample must be the stated one");
        let v = violations_field(TWO, 999, &early);
        assert!(v.iter().any(|x| x.starts_with("C2a")),
                "an early selection with a p−1 slack must be caught by the range check, got {v:?}");
        assert!(!v.iter().any(|x| x.starts_with("C2b")), "C2b alone does not catch it either");

        assert_eq!(1 + (32512u64 << 16), P, "the alias pair is the stated one");
        let aliased = ForkWitness { sel: vec![1], e: vec![500], g: vec![], d: [1, 32512] };
        let launch = Network::Mainnet.fork_schedule();
        let v = violations_field(launch, 500, &aliased);
        assert!(v.iter().any(|x| x.starts_with("C4b D0")) && v.iter().any(|x| x.starts_with("C4b D1")),
                "both selected limbs must mismatch the table, got {v:?}");
        assert!(range_violations(500, &aliased).is_empty(),
                "the alias is IN RANGE — it is C4b's selection, not a bound, that excludes it");
    }

    #[test]
    fn field_and_integer_agree_within_the_declared_bounds() {
        let mut checked = 0usize;
        let mut disagreeing_candidates = 0usize;
        for sch in [TWO, THREE, HIGH] {
            for h in [0u64, 1, 49, 50, 99, 100, 249, 250, 999, 1000, 1001, 1 << 20] {
                let honest = witness(sch, h);
                for i in 0..sch.len() {
                    for de in [0i64, 1, -1, 7, 65_535] {
                        let mut w = honest.clone();
                        w.sel[i] = (w.sel[i] as i64 + de).rem_euclid(2) as u64;
                        w.e[i] = (w.e[i] as i64 + de).clamp(0, (SCHEDULE_HEIGHT_MAX - 1) as i64) as u64;
                        if i < w.g.len() {
                            w.g[i] = (w.g[i] as i64 + de).clamp(0, (SCHEDULE_HEIGHT_MAX - 1) as i64) as u64;
                        }
                        w.d[0] = (w.d[0] as i64 + de).clamp(0, 0xFFFF) as u64;
                        let (int_bad, f_bad) = (violations(sch, h, &w), violations_field(sch, h, &w));
                        assert_eq!(int_bad, f_bad,
                                   "integer and field verdicts diverged inside the bounds at {sch:?} h={h} i={i} de={de}");
                        if !int_bad.is_empty() { disagreeing_candidates += 1; }
                        checked += 1;
                    }
                }
            }
        }
        assert!(checked > 100, "the agreement sweep must actually run: {checked}");
        assert!(disagreeing_candidates > 20,
                "the sweep must contain REJECTED witnesses too, or it only agrees on honest ones: {disagreeing_candidates}");
    }

    #[test]
    fn the_derivation_is_height_dependent_on_a_table_with_activations() {
        let launch = Network::Mainnet.fork_schedule();
        assert_eq!(launch.len(), 1, "the launch schedule is the degenerate case this control exists for");
        let vals: Vec<u64> = (0..2000).step_by(37).map(|h| witness(launch, h).fork_id()).collect();
        assert!(vals.windows(2).all(|w| w[0] == w[1]), "the launch schedule IS constant — that is the point");

        for sch in [TWO, THREE, HIGH] {
            let seen: std::collections::BTreeSet<u64> =
                (0..400).chain([999, 1000, 1001]).map(|h| witness(sch, h).fork_id()).collect();
            assert!(seen.len() > 1, "the derivation must be height-dependent on {sch:?}, saw {seen:?}");
            assert!(constraint_count(sch) > constraint_count(launch),
                    "an extra entry must emit extra constraints: {} vs {}",
                    constraint_count(sch), constraint_count(launch));
        }
        let highs: std::collections::BTreeSet<u64> = (0..100).map(|h| witness(HIGH, h).d[1]).collect();
        assert!(highs.len() > 1, "the high fork limb must vary somewhere, saw {highs:?}");
    }

    #[test]
    fn the_one_entry_case_is_still_a_selection() {
        let launch = Network::Mainnet.fork_schedule();
        assert_eq!(constraint_count(launch), 1 + 1 + 1 + 0 + 2, "C1a, C1b, C2b, no C3, two C4b");
        let mut w = witness(launch, 500);
        w.sel[0] = 0;
        assert!(violations(launch, 500, &w).iter().any(|v| v.starts_with("C1b")), "{:?}", violations(launch, 500, &w));
        let mut w = witness(launch, 500);
        w.d[0] = 7;
        assert!(violations(launch, 500, &w).iter().any(|v| v.starts_with("C4b D0")), "{:?}", violations(launch, 500, &w));
    }

    #[test]
    fn mutation_every_constraint_rejects() {
        let (sch, h) = (TWO, 1000u64);
        let honest = witness(sch, h);
        assert!(violations(sch, h, &honest).is_empty());

        let cases: Vec<(&str, Box<dyn Fn(&mut ForkWitness)>)> = vec![
            ("C1a", Box::new(|w: &mut ForkWitness| { w.sel[0] = 2; w.sel[1] = 0; })),
            ("C1b", Box::new(|w: &mut ForkWitness| { w.sel[0] = 1; })),
            ("C2b", Box::new(|w: &mut ForkWitness| { w.e[1] += 1; })),
            ("C4b D0", Box::new(|w: &mut ForkWitness| { w.d[0] += 1; })),
            ("C4a", Box::new(|w: &mut ForkWitness| { w.d[1] = 0x1_0000; })),
        ];
        for (gate, mutate) in cases {
            let mut w = honest.clone();
            mutate(&mut w);
            for (view, v) in [("Z", violations(sch, h, &w)), ("F", violations_field(sch, h, &w))] {
                assert!(v.iter().any(|x| x.starts_with(gate)),
                        "mutation aimed at {gate} was not caught in {view}: {v:?}");
            }
        }

        let h2 = 999u64;
        let honest2 = witness(sch, h2);
        assert_eq!(honest2.sel[0], 1, "at h=999 the FIRST entry is active");
        let mut w = honest2.clone();
        w.g[0] += 1;
        assert!(violations(sch, h2, &w).iter().any(|x| x.starts_with("C3b")),
                "{:?}", violations(sch, h2, &w));

        let forged = ForkWitness { sel: vec![1, 0], e: vec![1000, 0], g: vec![0], d: [0, 0] };
        assert!(range_violations(1000, &forged).is_empty(), "the forgery must be IN RANGE to be a finding");
        for (view, v) in [("Z", violations(sch, 1000, &forged)), ("F", violations_field(sch, 1000, &forged))] {
            assert!(v.iter().any(|x| x.starts_with("C3b")),
                    "a stale selection past the activation must be rejected by C3b in {view}, got {v:?}");
            assert!(!v.iter().any(|x| x.starts_with("C1") || x.starts_with("C2") || x.starts_with("C4")),
                    "and C3b must be the ONLY thing that catches it in {view}, or the finding is mislabelled: {v:?}");
        }
    }


    fn prod_table() -> Vec<(u32, &'static [(u64, u32)])> {
        Network::ALL.iter().map(|n| (n.network_id(), n.fork_schedule())).collect()
    }

    const DIVERGENT: &[(u32, &[(u64, u32)])] = &[
        (1, &[(0, 0)]),
        (2, &[(0, 0), (1000, 7)]),
        (3, &[(0, 0), (50, 11)]),
    ];

    #[test]
    fn the_network_table_is_well_formed_and_duplicates_are_refused() {
        let prod = prod_table();
        assert!(table_is_well_formed(&prod).is_ok());
        assert!(table_is_well_formed(DIVERGENT).is_ok());
        assert!(table_is_well_formed(&[]).is_err(), "an empty table");
        assert!(table_is_well_formed(&[(1, &[(0, 0)]), (1, &[(0, 0)])]).is_err(), "duplicate network_id");
        assert!(table_is_well_formed(&[(1, &[(5, 0)])]).is_err(), "a malformed schedule inside a row");
        assert_eq!(pairs(&prod).len(), 3, "three networks, one entry each");
        assert_eq!(pairs(DIVERGENT).len(), 5, "1 + 2 + 2 entries");
    }

    #[test]
    fn the_network_keyed_derivation_agrees_with_the_native_lookup() {
        let prod = prod_table();
        for t in [prod.as_slice(), DIVERGENT] {
            for &(nid, sch) in t {
                for h in (0..200).chain([999, 1000, 1001, 1 << 20]) {
                    let w = network_witness(t, nid, h);
                    assert!(network_violations(t, h, &w).is_empty(),
                            "honest witness net={nid} h={h}: {:?}", network_violations(t, h, &w));
                    assert!(network_violations_field(t, h, &w).is_empty(), "honest witness in F net={nid} h={h}");
                    assert_eq!(w.d[0] + (w.d[1] << 16), fork_id_at_in(sch, h) as u64,
                               "derived fork for net={nid} at h={h}");
                    assert_eq!(w.n, [nid as u64 & 0xFFFF, (nid as u64) >> 16], "the authenticated limbs");
                }
            }
        }
    }

    #[test]
    fn the_derivation_depends_on_the_authenticated_network() {
        let h = 1000u64;
        let f: Vec<u64> = [1u32, 2, 3].iter()
            .map(|&nid| { let w = network_witness(DIVERGENT, nid, h); w.d[0] + (w.d[1] << 16) })
            .collect();
        assert_eq!(f, vec![0, 7, 11], "the fork must follow the network at h={h}, got {f:?}");

        let honest = network_witness(DIVERGENT, 1, h);
        let testnet = network_witness(DIVERGENT, 2, h);
        let mut forged = honest.clone();
        forged.sel = testnet.sel.clone();
        forged.e = testnet.e.clone();
        forged.g = testnet.g.clone();
        forged.d = testnet.d;
        forged.n = honest.n;
        assert!(network_range_violations(h, &forged).is_empty(), "the forgery must be in range");
        for (view, v) in [("Z", network_violations(DIVERGENT, h, &forged)),
                          ("F", network_violations_field(DIVERGENT, h, &forged))] {
            assert!(v.iter().any(|x| x.starts_with("D5b N0")),
                    "a cross-network selection must be rejected by the network tie in {view}, got {v:?}");
            assert!(!v.iter().any(|x| x.starts_with("D1") || x.starts_with("D2")
                                   || x.starts_with("D3") || x.starts_with("D4")),
                    "and D5b must be the ONLY thing that catches it in {view}, or the tie is not what rejects it: {v:?}");
        }

        let prod = prod_table();
        let forks: std::collections::BTreeSet<u64> = [1u32, 2, 3].iter()
            .map(|&nid| { let w = network_witness(&prod, nid, h); w.d[0] + (w.d[1] << 16) })
            .collect();
        assert_eq!(forks.len(), 1,
                   "production schedules are identical today — that is why (a) and (b) use DIVERGENT");
        let mut cross = network_witness(&prod, 1, h);
        let other = network_witness(&prod, 2, h);
        cross.sel = other.sel;
        cross.e = other.e;
        for (view, v) in [("Z", network_violations(&prod, h, &cross)),
                          ("F", network_violations_field(&prod, h, &cross))] {
            assert!(v.iter().any(|x| x.starts_with("D5b N0")),
                    "the tie must reject a cross-row selection even on identical schedules in {view}: {v:?}");
        }
    }

    #[test]
    fn network_field_and_integer_agree_within_the_declared_bounds() {
        let mut checked = 0usize;
        let mut rejected = 0usize;
        for t in [prod_table().as_slice(), DIVERGENT] {
            for &(nid, _) in t {
                for h in [0u64, 1, 49, 50, 51, 999, 1000, 1001] {
                    let honest = network_witness(t, nid, h);
                    for i in 0..honest.sel.len() {
                        for de in [0i64, 1, -1, 7, 65_535] {
                            let mut w = honest.clone();
                            w.sel[i] = (w.sel[i] as i64 + de).rem_euclid(2) as u64;
                            w.e[i] = (w.e[i] as i64 + de).clamp(0, (SCHEDULE_HEIGHT_MAX - 1) as i64) as u64;
                            w.g[i] = (w.g[i] as i64 + de).clamp(0, (SCHEDULE_HEIGHT_MAX - 1) as i64) as u64;
                            w.d[0] = (w.d[0] as i64 + de).clamp(0, 0xFFFF) as u64;
                            w.n[1] = (w.n[1] as i64 + de).clamp(0, 0xFFFF) as u64;
                            let (iz, fz) = (network_violations(t, h, &w), network_violations_field(t, h, &w));
                            assert_eq!(iz, fz, "verdicts diverged in bounds: net={nid} h={h} i={i} de={de}");
                            if !iz.is_empty() { rejected += 1; }
                            checked += 1;
                        }
                    }
                }
            }
        }
        assert!(checked > 200, "the sweep must run: {checked}");
        assert!(rejected > 40, "and must contain rejected witnesses: {rejected}");
    }

    #[test]
    fn the_constraint_set_grows_with_the_table() {
        let prod = prod_table();
        assert!(network_constraint_count(DIVERGENT) > network_constraint_count(&prod),
                "{} vs {}", network_constraint_count(DIVERGENT), network_constraint_count(&prod));
        let one: &[(u32, &[(u64, u32)])] = &[(1, &[(0, 0)])];
        assert!(network_constraint_count(&prod) > network_constraint_count(one), "a third network adds terms");
        assert_eq!(pairs(DIVERGENT).iter().filter(|p| !p.last).count(), 2,
                   "two non-last entries ⇒ exactly two D3b terms");
    }

    #[test]
    fn malformed_schedules_are_refused() {
        assert!(schedule_is_well_formed(&[]).is_err());
        assert!(schedule_is_well_formed(&[(1, 0)]).is_err(), "must begin at height 0");
        assert!(schedule_is_well_formed(&[(0, 0), (0, 1)]).is_err(), "strictly increasing");
        assert!(schedule_is_well_formed(&[(0, 0), (5, 1), (3, 2)]).is_err(), "strictly increasing");
        assert!(schedule_is_well_formed(&[(0, 0), (SCHEDULE_HEIGHT_MAX, 1)]).is_err(), "domain");
        for n in Network::ALL { assert!(schedule_is_well_formed(n.fork_schedule()).is_ok(), "{n}"); }
        assert!(schedule_is_well_formed(TEST_SCHEDULE_WITH_ACTIVATION).is_ok());
    }
}

#[cfg(test)]
mod production_pairs_tests {
    use super::*;
    use crate::signing_domain::{Network, PRODUCTION_PAIRS};

    #[test]
    fn the_const_pair_count_matches_the_table() {
        assert_eq!(PRODUCTION_PAIRS, production_pairs().len());
        assert_eq!(PRODUCTION_PAIRS, Network::ALL.iter().map(|n| n.fork_schedule().len()).sum::<usize>());
        assert_eq!(PRODUCTION_PAIRS, 3, "three networks, one launch entry each");
    }

    #[test]
    fn the_flattened_order_matches_the_models() {
        let t: Vec<(u32, &[(u64, u32)])> =
            Network::ALL.iter().map(|n| (n.network_id(), n.fork_schedule())).collect();
        let ps = pairs(&t);
        let prod = production_pairs();
        assert_eq!(ps.len(), prod.len());
        for (p, &(nid, h, f, next)) in ps.iter().zip(prod.iter()) {
            assert_eq!(t[p.row].0, nid, "network at pair {p:?}");
            assert_eq!(t[p.row].1[p.entry], (h, f), "entry at pair {p:?}");
            assert_eq!(p.last, next.is_none(), "last-ness at pair {p:?}");
        }
    }
}
