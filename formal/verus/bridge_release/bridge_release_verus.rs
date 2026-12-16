//! Verus verification of `prover/validity/src/bridge_release.rs::apply_releases_12`
//! (`rule:bridgein`, `rule:releaseheight`, `rule:transition`).
//!
//! Proves under `verus --no-cheating`:
//!   1. **Ramp-height no-op (`height <= AGG_LAG = 6`):** returns `Ok(())` leaving both
//!      registry balances and nullifier set completely unchanged.
//!   2. **Atomicity / rollback:** if ANY release fails (`NotRegistered`, `ReserveUnderflow`,
//!      or `ReplayedNullifier`, including intra-block duplicate nullifiers), BOTH the registry
//!      and nullifier set are restored byte-for-byte to their exact pre-call states.
//!   3. **Reserve conservation & no-underflow:** on `Ok(())` at `height > AGG_LAG`, every
//!      referenced chain is registered, its pre-state balance covers the full per-chain sum
//!      of releases in the block, its post-state balance equals `old_bal - chain_sum`, and
//!      every unreferenced chain's balance is unchanged.
//!   4. **Nullifier freshness & intra-block uniqueness:** on `Ok(())` at `height > AGG_LAG`,
//!      no release nullifier existed in the pre-state set, all intra-block `(chain_id, nf)`
//!      pairs are pairwise distinct, and the post-state nullifier set is the exact union of
//!      the pre-state set and the block's releases.
//!   5. **Reserved ordinal non-emission:** `ReleaseError::InactivePool` is never returned.
//!
//! Run via `formal/verus/bridge_release/verify.sh`, which mechanically pins constants and logic
//! against `prover/validity/src/{bridge_release.rs, state_machine.rs}` and kills 6 mutants.

use vstd::prelude::*;

verus! {

pub const AGG_LAG: u64 = 6;
pub const MAX_BRIDGE_PROOFS: usize = 32;
pub const MAX_RELEASE_AMOUNT: u64 = 1_000_000_000;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReleaseError {
    NotRegistered,
    InactivePool,
    ReserveUnderflow,
    ReplayedNullifier,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Release {
    pub chain_id: u64,
    pub amount: u64,
    pub nf: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RegEntry {
    pub chain_id: u64,
    pub balance: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NfKey {
    pub chain_id: u64,
    pub nf: u64,
}

pub open spec fn reg_keys_unique(reg: Seq<RegEntry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < reg.len() ==> reg[i].chain_id != reg[j].chain_id
}

pub open spec fn nf_in_set(nfs: Seq<NfKey>, k: NfKey) -> bool {
    exists|i: int| 0 <= i < nfs.len() && nfs[i] == k
}

pub open spec fn nf_set_unique(nfs: Seq<NfKey>) -> bool {
    forall|i: int, j: int| 0 <= i < j < nfs.len() ==> nfs[i] != nfs[j]
}

pub open spec fn chain_sum_spec(releases: Seq<Release>, cid: u64) -> int
    decreases releases.len(),
{
    if releases.len() == 0 {
        0
    } else {
        let last = releases.last();
        chain_sum_spec(releases.drop_last(), cid)
            + (if last.chain_id == cid { last.amount as int } else { 0 })
    }
}

pub open spec fn reg_has_chain(reg: Seq<RegEntry>, cid: u64) -> bool {
    exists|i: int| 0 <= i < reg.len() && reg[i].chain_id == cid
}

pub open spec fn reg_balance_at(reg: Seq<RegEntry>, idx: int) -> u64
    recommends 0 <= idx < reg.len(),
{
    reg[idx].balance
}

pub fn reg_find(reg: &[RegEntry], cid: u64) -> (res: Option<usize>)
    requires
        reg_keys_unique(reg@),
    ensures
        match res {
            Some(idx) => {
                &&& idx < reg.len()
                &&& reg[idx as int].chain_id == cid
                &&& forall|j: int| 0 <= j < reg.len() && reg[j].chain_id == cid ==> j == idx as int
            }
            None => !reg_has_chain(reg@, cid),
        },
{
    let mut i: usize = 0;
    while i < reg.len()
        invariant
            0 <= i <= reg.len(),
            reg_keys_unique(reg@),
            forall|j: int| 0 <= j < i ==> reg[j].chain_id != cid,
        decreases reg.len() - i,
    {
        if reg[i].chain_id == cid {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

pub fn nf_contains(nfs: &[NfKey], k: NfKey) -> (found: bool)
    ensures
        found <==> nf_in_set(nfs@, k),
{
    let mut i: usize = 0;
    while i < nfs.len()
        invariant
            0 <= i <= nfs.len(),
            forall|j: int| 0 <= j < i ==> nfs[j] != k,
        decreases nfs.len() - i,
    {
        if nfs[i].chain_id == k.chain_id && nfs[i].nf == k.nf {
            assert(nfs[i as int] == k);
            return true;
        }
        i = i + 1;
    }
    false
}

pub fn compute_chain_sum(releases: &[Release], cid: u64) -> (sum: u64)
    requires
        releases.len() <= MAX_BRIDGE_PROOFS,
        forall|k: int| 0 <= k < releases.len() ==> releases[k].amount <= MAX_RELEASE_AMOUNT,
    ensures
        sum as int == chain_sum_spec(releases@, cid),
        sum <= (releases.len() as u64) * MAX_RELEASE_AMOUNT,
{
    let mut sum: u64 = 0u64;
    let mut i: usize = 0;
    while i < releases.len()
        invariant
            0 <= i <= releases.len() <= MAX_BRIDGE_PROOFS,
            forall|k: int| 0 <= k < releases.len() ==> releases[k].amount <= MAX_RELEASE_AMOUNT,
            sum as int == chain_sum_spec(releases@.subrange(0, i as int), cid),
            sum <= (i as int) * 1_000_000_000,
        decreases releases.len() - i,
    {
        let r = releases[i];
        if r.chain_id == cid {
            sum = sum + r.amount;
        }
        proof {
            let sub_next = releases@.subrange(0, (i + 1) as int);
            assert(sub_next.drop_last() =~= releases@.subrange(0, i as int));
            assert(sub_next.last() == r);
        }
        i = i + 1;
    }
    assert(releases@.subrange(0, releases.len() as int) =~= releases@);
    sum
}

pub fn clone_reg(reg: &[RegEntry]) -> (copy: Vec<RegEntry>)
    ensures
        copy@ =~= reg@,
{
    let mut copy: Vec<RegEntry> = Vec::with_capacity(reg.len());
    let mut i: usize = 0;
    while i < reg.len()
        invariant
            0 <= i <= reg.len(),
            copy@ =~= reg@.subrange(0, i as int),
        decreases reg.len() - i,
    {
        copy.push(reg[i]);
        i = i + 1;
    }
    assert(reg@.subrange(0, reg.len() as int) =~= reg@);
    copy
}

pub fn clone_nfs(nfs: &[NfKey]) -> (copy: Vec<NfKey>)
    ensures
        copy@ =~= nfs@,
{
    let mut copy: Vec<NfKey> = Vec::with_capacity(nfs.len());
    let mut i: usize = 0;
    while i < nfs.len()
        invariant
            0 <= i <= nfs.len(),
            copy@ =~= nfs@.subrange(0, i as int),
        decreases nfs.len() - i,
    {
        copy.push(nfs[i]);
        i = i + 1;
    }
    assert(nfs@.subrange(0, nfs.len() as int) =~= nfs@);
    copy
}

pub proof fn lemma_chain_sum_nonneg(releases: Seq<Release>, cid: u64)
    ensures
        chain_sum_spec(releases, cid) >= 0,
    decreases releases.len(),
{
    if releases.len() > 0 {
        lemma_chain_sum_nonneg(releases.drop_last(), cid);
    }
}

pub proof fn lemma_chain_sum_mono_prefix(releases: Seq<Release>, k: int, cid: u64)
    requires
        0 <= k <= releases.len(),
    ensures
        chain_sum_spec(releases.subrange(0, k), cid) <= chain_sum_spec(releases, cid),
    decreases releases.len() - k,
{
    if k < releases.len() {
        lemma_chain_sum_mono_prefix(releases.drop_last(), k, cid);
        assert(releases.drop_last().subrange(0, k) =~= releases.subrange(0, k));
    } else {
        assert(releases.subrange(0, k) =~= releases);
    }
}

pub open spec fn rel_nf_key(r: Release) -> NfKey {
    NfKey { chain_id: r.chain_id, nf: r.nf }
}

pub open spec fn sum_reg_balances(reg: Seq<RegEntry>) -> int
    decreases reg.len(),
{
    if reg.len() == 0 {
        0
    } else {
        sum_reg_balances(reg.drop_last()) + (reg.last().balance as int)
    }
}

pub open spec fn sum_release_amounts(releases: Seq<Release>) -> int
    decreases releases.len(),
{
    if releases.len() == 0 {
        0
    } else {
        sum_release_amounts(releases.drop_last()) + (releases.last().amount as int)
    }
}

pub open spec fn release_in_block(releases: Seq<Release>, k: NfKey) -> bool {
    exists|j: int| 0 <= j < releases.len() && rel_nf_key(releases[j]) == k
}

pub open spec fn all_valid_releases(
    reg: Seq<RegEntry>,
    nfs: Seq<NfKey>,
    releases: Seq<Release>,
) -> bool {
    &&& forall|k: int| 0 <= k < releases.len() ==> reg_has_chain(reg, releases[k].chain_id)
    &&& forall|i: int| 0 <= i < reg.len() ==>
        (#[trigger] reg[i].balance as int) >= chain_sum_spec(releases, reg[i].chain_id)
    &&& forall|k: int| 0 <= k < releases.len() ==> !nf_in_set(nfs, rel_nf_key(releases[k]))
    &&& forall|a: int, b: int| 0 <= a < b < releases.len() ==>
        rel_nf_key(releases[a]) != rel_nf_key(releases[b])
}

/// Verified mirror of `apply_releases_12` in `bridge_release.rs`.
pub fn apply_releases_12(
    registry: &mut Vec<RegEntry>,
    nullifier: &mut Vec<NfKey>,
    releases: &[Release],
    height: u64,
) -> (res: Result<(), ReleaseError>)
    requires
        reg_keys_unique(old(registry)@),
        nf_set_unique(old(nullifier)@),
        releases.len() <= MAX_BRIDGE_PROOFS,
        forall|k: int| 0 <= k < releases.len() ==> releases[k].amount <= MAX_RELEASE_AMOUNT,
    ensures
        reg_keys_unique(final(registry)@),
        nf_set_unique(final(nullifier)@),
        res != Err::<(), ReleaseError>(ReleaseError::InactivePool),
        // 1. Ramp-height no-op (`height <= AGG_LAG`).
        height <= AGG_LAG ==> (
            res is Ok
                && final(registry)@ == old(registry)@
                && final(nullifier)@ == old(nullifier)@
        ),
        // 2. Exact acceptance iff above AGG_LAG.
        height > AGG_LAG ==> (res is Ok <==> all_valid_releases(old(registry)@, old(nullifier)@, releases@)),
        // 3. Atomicity on any error: exact rollback of both registry and nullifier set.
        res is Err ==> (
            height > AGG_LAG
                && final(registry)@ == old(registry)@
                && final(nullifier)@ == old(nullifier)@
        ),
        // 4. Reserve conservation + nullifier exact-union on Ok above AGG_LAG.
        (res is Ok && height > AGG_LAG) ==> {
            &&& final(registry).len() == old(registry).len()
            &&& forall|k: int| 0 <= k < releases.len() ==> reg_has_chain(old(registry)@, releases[k].chain_id)
            &&& forall|i: int| 0 <= i < old(registry).len() ==> {
                &&& #[trigger] final(registry)[i].chain_id == old(registry)[i].chain_id
                &&& (old(registry)[i].balance as int) >= chain_sum_spec(releases@, old(registry)[i].chain_id)
                &&& (final(registry)[i].balance as int) == (old(registry)[i].balance as int) - chain_sum_spec(releases@, old(registry)[i].chain_id)
            }
            &&& final(nullifier).len() == old(nullifier).len() + releases.len()
            &&& forall|k: int| 0 <= k < releases.len() ==> !nf_in_set(old(nullifier)@, rel_nf_key(releases[k]))
            &&& forall|a: int, b: int| 0 <= a < b < releases.len() ==>
                rel_nf_key(releases[a]) != rel_nf_key(releases[b])
            &&& forall|k: int| 0 <= k < releases.len() ==> nf_in_set(final(nullifier)@, rel_nf_key(releases[k]))
            &&& forall|i: int| 0 <= i < old(nullifier).len() ==> final(nullifier)[i] == old(nullifier)[i]
            &&& forall|x: NfKey| #[trigger] nf_in_set(final(nullifier)@, x) <==>
                (nf_in_set(old(nullifier)@, x) || release_in_block(releases@, x))
        },
{
    if height <= AGG_LAG {
        return Ok(());
    }

    let reg_cp = clone_reg(registry.as_slice());
    let nf_cp = clone_nfs(nullifier.as_slice());

    // Pre-check registration and per-chain reserve sum (matches `apply_releases_12` pre-check).
    let mut c: usize = 0;
    while c < releases.len()
        invariant
            height > AGG_LAG,
            0 <= c <= releases.len() <= MAX_BRIDGE_PROOFS,
            reg_cp@ == old(registry)@,
            nf_cp@ == old(nullifier)@,
            registry@ == reg_cp@,
            nullifier@ == nf_cp@,
            reg_keys_unique(registry@),
            nf_set_unique(nullifier@),
            forall|k: int| 0 <= k < releases.len() ==> releases[k].amount <= MAX_RELEASE_AMOUNT,
            forall|k: int| 0 <= k < c ==> reg_has_chain(registry@, releases[k].chain_id),
            forall|k: int, i: int| 0 <= k < c && 0 <= i < registry.len() && (#[trigger] registry[i]).chain_id == (#[trigger] releases[k]).chain_id ==>
                (registry[i].balance as int) >= chain_sum_spec(releases@, releases[k].chain_id),
        decreases releases.len() - c,
    {
        let cid = releases[c].chain_id;
        let idx = match reg_find(registry.as_slice(), cid) {
            Some(i) => i,
            None => {
                *registry = reg_cp;
                *nullifier = nf_cp;
                return Err(ReleaseError::NotRegistered);
            }
        };
        let sum = compute_chain_sum(releases, cid);
        if registry[idx].balance < sum {
            *registry = reg_cp;
            *nullifier = nf_cp;
            return Err(ReleaseError::ReserveUnderflow);
        }
        c = c + 1;
    }

    // Prove every registry entry's balance covers its chain sum (0 for unreferenced chains).
    proof {
        assert forall|i: int| 0 <= i < registry.len() implies
            (registry[i].balance as int) >= chain_sum_spec(releases@, registry[i].chain_id) by {
            let cid = registry[i].chain_id;
            if exists|k: int| 0 <= k < releases.len() && releases[k].chain_id == cid {
                let k = choose|k: int| 0 <= k < releases.len() && releases[k].chain_id == cid;
                assert((registry[i].balance as int) >= chain_sum_spec(releases@, releases[k].chain_id));
            } else {
                lemma_chain_sum_zero_if_absent(releases@, cid);
            }
        };
    }

    // Apply nullifier inserts and registry debits sequentially (matches `apply_releases_12`).
    let mut k: usize = 0;
    while k < releases.len()
        invariant
            height > AGG_LAG,
            0 <= k <= releases.len() <= MAX_BRIDGE_PROOFS,
            reg_keys_unique(reg_cp@),
            nf_set_unique(nf_cp@),
            reg_cp@ == old(registry)@,
            nf_cp@ == old(nullifier)@,
            registry.len() == reg_cp.len(),
            reg_keys_unique(registry@),
            nf_set_unique(nullifier@),
            nullifier.len() == nf_cp.len() + k,
            forall|j: int| 0 <= j < releases.len() ==> releases[j].amount <= MAX_RELEASE_AMOUNT,
            forall|j: int| 0 <= j < releases.len() ==> reg_has_chain(reg_cp@, releases[j].chain_id),
            forall|i: int| 0 <= i < reg_cp.len() ==> {
                &&& registry[i].chain_id == (#[trigger] reg_cp[i]).chain_id
                &&& (reg_cp[i].balance as int) >= chain_sum_spec(releases@, reg_cp[i].chain_id)
                &&& (registry[i].balance as int) == (reg_cp[i].balance as int) - chain_sum_spec(releases@.subrange(0, k as int), reg_cp[i].chain_id)
            },
            forall|i: int| 0 <= i < nf_cp.len() ==> nullifier[i] == nf_cp[i],
            forall|j: int| 0 <= j < k ==> nullifier[nf_cp.len() + j] == rel_nf_key(releases[j]),
            forall|j: int| 0 <= j < k ==> !nf_in_set(nf_cp@, rel_nf_key(releases[j])),
            forall|a: int, b: int| 0 <= a < b < k ==> rel_nf_key(releases[a]) != rel_nf_key(releases[b]),
        decreases releases.len() - k,
    {
        let r = releases[k];
        let key = NfKey { chain_id: r.chain_id, nf: r.nf };
        if nf_contains(nullifier.as_slice(), key) {
            proof {
                let m = choose|m: int| 0 <= m < nullifier.len() && nullifier[m] == key;
                if m < nf_cp.len() {
                    assert(nf_cp[m] == key);
                    assert(nf_in_set(nf_cp@, rel_nf_key(releases[k as int])));
                } else {
                    let a = m - nf_cp.len();
                    assert(0 <= a < k);
                    assert(nullifier[nf_cp.len() + a] == rel_nf_key(releases[a]));
                    assert(rel_nf_key(releases[a]) == rel_nf_key(releases[k as int]));
                }
            }
            *registry = reg_cp;
            *nullifier = nf_cp;
            return Err(ReleaseError::ReplayedNullifier);
        }
        let ghost pre_nf = nullifier@;
        nullifier.push(key);
        proof {
            assert(!nf_in_set(nf_cp@, key)) by {
                if nf_in_set(nf_cp@, key) {
                    let m = choose|m: int| 0 <= m < nf_cp.len() && nf_cp[m] == key;
                    assert(pre_nf[m] == key);
                }
            };
            assert forall|a: int| 0 <= a < k implies rel_nf_key(releases[a]) != key by {
                assert(pre_nf[nf_cp.len() + a] == rel_nf_key(releases[a]));
            };
        }

        let idx = match reg_find(registry.as_slice(), r.chain_id) {
            Some(i) => i,
            None => {
                proof {
                    // Unreachable because pre-check verified every release chain_id is in reg_cp
                    // and registry has the exact same chain_ids at every index.
                    let m = choose|m: int| 0 <= m < reg_cp.len() && reg_cp[m].chain_id == r.chain_id;
                    assert(registry[m].chain_id == r.chain_id);
                }
                *registry = reg_cp;
                *nullifier = nf_cp;
                return Err(ReleaseError::NotRegistered);
            }
        };
        proof {
            let sub_next = releases@.subrange(0, (k + 1) as int);
            assert(sub_next.drop_last() =~= releases@.subrange(0, k as int));
            assert(sub_next.last() == r);
            lemma_chain_sum_mono_prefix(releases@, (k + 1) as int, r.chain_id);
            assert(registry[idx as int].chain_id == reg_cp[idx as int].chain_id);
            assert(chain_sum_spec(sub_next, r.chain_id)
                == chain_sum_spec(releases@.subrange(0, k as int), r.chain_id) + (r.amount as int));
            assert((registry[idx as int].balance as int) >= (r.amount as int));
        }
        let cur_bal = registry[idx].balance;
        if cur_bal < r.amount {
            *registry = reg_cp;
            *nullifier = nf_cp;
            return Err(ReleaseError::ReserveUnderflow);
        }
        let ghost pre_reg = registry@;
        registry.set(idx, RegEntry { chain_id: r.chain_id, balance: cur_bal - r.amount });
        proof {
            let sub_next = releases@.subrange(0, (k + 1) as int);
            assert(sub_next.drop_last() =~= releases@.subrange(0, k as int));
            assert(sub_next.last() == r);
            assert forall|i: int| 0 <= i < reg_cp.len() implies {
                &&& registry[i].chain_id == (#[trigger] reg_cp[i]).chain_id
                &&& (reg_cp[i].balance as int) >= chain_sum_spec(releases@, reg_cp[i].chain_id)
                &&& (registry[i].balance as int) == (reg_cp[i].balance as int) - chain_sum_spec(sub_next, reg_cp[i].chain_id)
            } by {
                let cid = reg_cp[i].chain_id;
                assert(pre_reg[i].chain_id == cid);
                if i == idx as int {
                    assert(cid == r.chain_id);
                } else {
                    assert(cid != r.chain_id);
                    assert(registry[i] == pre_reg[i]);
                }
            };
        }
        k = k + 1;
    }
    proof {
        assert(releases@.subrange(0, k as int) =~= releases@);
        assert forall|i: int| 0 <= i < old(registry).len() implies {
            &&& #[trigger] registry[i].chain_id == old(registry)[i].chain_id
            &&& (old(registry)[i].balance as int) >= chain_sum_spec(releases@, old(registry)[i].chain_id)
            &&& (registry[i].balance as int) == (old(registry)[i].balance as int) - chain_sum_spec(releases@, old(registry)[i].chain_id)
        } by {
            assert(registry[i].chain_id == reg_cp[i].chain_id);
        };
        assert forall|j: int| 0 <= j < releases.len() implies
            nf_in_set(nullifier@, rel_nf_key(releases[j])) by {
            assert(nullifier[nf_cp.len() + j] == rel_nf_key(releases[j]));
        };
        assert forall|x: NfKey| #[trigger] nf_in_set(nullifier@, x) <==>
            (nf_in_set(old(nullifier)@, x) || release_in_block(releases@, x)) by {
            if nf_in_set(nullifier@, x) {
                let m = choose|m: int| 0 <= m < nullifier.len() && nullifier[m] == x;
                if m < nf_cp.len() {
                    assert(nf_cp[m] == x);
                } else {
                    let j = m - nf_cp.len();
                    assert(0 <= j < releases.len());
                    assert(rel_nf_key(releases[j]) == x);
                }
            }
            if nf_in_set(old(nullifier)@, x) {
                let m = choose|m: int| 0 <= m < nf_cp.len() && nf_cp[m] == x;
                assert(nullifier[m] == x);
            }
            if release_in_block(releases@, x) {
                let j = choose|j: int| 0 <= j < releases.len() && rel_nf_key(releases[j]) == x;
                assert(nullifier[nf_cp.len() + j] == x);
            }
        };
    }
    Ok(())
}

pub proof fn lemma_chain_sum_zero_if_absent(releases: Seq<Release>, cid: u64)
    requires
        forall|k: int| 0 <= k < releases.len() ==> releases[k].chain_id != cid,
    ensures
        chain_sum_spec(releases, cid) == 0,
    decreases releases.len(),
{
    if releases.len() > 0 {
        lemma_chain_sum_zero_if_absent(releases.drop_last(), cid);
    }
}

pub open spec fn sum_chain_sums(reg: Seq<RegEntry>, releases: Seq<Release>) -> int
    decreases reg.len(),
{
    if reg.len() == 0 {
        0
    } else {
        sum_chain_sums(reg.drop_last(), releases)
            + chain_sum_spec(releases, reg.last().chain_id)
    }
}

pub proof fn lemma_sum_chain_sums_empty_releases(reg: Seq<RegEntry>)
    ensures
        sum_chain_sums(reg, Seq::empty()) == 0,
    decreases reg.len(),
{
    if reg.len() > 0 {
        lemma_sum_chain_sums_empty_releases(reg.drop_last());
    }
}

pub proof fn lemma_sum_chain_sums_step(reg: Seq<RegEntry>, releases: Seq<Release>)
    requires
        reg_keys_unique(reg),
        releases.len() > 0,
    ensures
        sum_chain_sums(reg, releases)
            == sum_chain_sums(reg, releases.drop_last())
                + (if reg_has_chain(reg, releases.last().chain_id) {
                    releases.last().amount as int
                } else {
                    0
                }),
    decreases reg.len(),
{
    if reg.len() > 0 {
        let last_r = releases.last();
        let reg_init = reg.drop_last();
        let last_e = reg.last();
        lemma_sum_chain_sums_step(reg_init, releases);
        if last_e.chain_id == last_r.chain_id {
            assert(reg_has_chain(reg, last_r.chain_id)) by {
                assert(reg[reg.len() - 1].chain_id == last_r.chain_id);
            };
            assert(!reg_has_chain(reg_init, last_r.chain_id)) by {
                if reg_has_chain(reg_init, last_r.chain_id) {
                    let j = choose|j: int| 0 <= j < reg_init.len() && reg_init[j].chain_id == last_r.chain_id;
                    assert(reg[j].chain_id == reg[reg.len() - 1].chain_id);
                }
            };
        } else {
            assert(reg_has_chain(reg, last_r.chain_id) <==> reg_has_chain(reg_init, last_r.chain_id)) by {
                if reg_has_chain(reg, last_r.chain_id) {
                    let j = choose|j: int| 0 <= j < reg.len() && reg[j].chain_id == last_r.chain_id;
                    assert(j < reg.len() - 1);
                    assert(reg_init[j].chain_id == last_r.chain_id);
                }
                if reg_has_chain(reg_init, last_r.chain_id) {
                    let j = choose|j: int| 0 <= j < reg_init.len() && reg_init[j].chain_id == last_r.chain_id;
                    assert(reg[j].chain_id == last_r.chain_id);
                }
            };
        }
    }
}

pub proof fn lemma_sum_chain_sums_eq_total_releases(reg: Seq<RegEntry>, releases: Seq<Release>)
    requires
        reg_keys_unique(reg),
        forall|k: int| 0 <= k < releases.len() ==> reg_has_chain(reg, releases[k].chain_id),
    ensures
        sum_chain_sums(reg, releases) == sum_release_amounts(releases),
    decreases releases.len(),
{
    if releases.len() == 0 {
        assert(releases =~= Seq::empty());
        lemma_sum_chain_sums_empty_releases(reg);
    } else {
        let init = releases.drop_last();
        assert forall|k: int| 0 <= k < init.len() implies reg_has_chain(reg, init[k].chain_id) by {
            assert(init[k] == releases[k]);
        };
        assert(reg_has_chain(reg, releases[releases.len() - 1].chain_id));
        lemma_sum_chain_sums_eq_total_releases(reg, init);
        lemma_sum_chain_sums_step(reg, releases);
    }
}

pub proof fn lemma_reg_balance_diff(
    pre: Seq<RegEntry>,
    post: Seq<RegEntry>,
    releases: Seq<Release>,
)
    requires
        post.len() == pre.len(),
        forall|i: int| 0 <= i < pre.len() ==> {
            &&& #[trigger] post[i].chain_id == pre[i].chain_id
            &&& (post[i].balance as int) == (pre[i].balance as int) - chain_sum_spec(releases, pre[i].chain_id)
        },
    ensures
        sum_reg_balances(post) == sum_reg_balances(pre) - sum_chain_sums(pre, releases),
    decreases pre.len(),
{
    if pre.len() > 0 {
        let pre_init = pre.drop_last();
        let post_init = post.drop_last();
        assert forall|i: int| 0 <= i < pre_init.len() implies {
            &&& #[trigger] post_init[i].chain_id == pre_init[i].chain_id
            &&& (post_init[i].balance as int) == (pre_init[i].balance as int) - chain_sum_spec(releases, pre_init[i].chain_id)
        } by {
            assert(post[i].chain_id == pre[i].chain_id);
        };
        lemma_reg_balance_diff(pre_init, post_init, releases);
        let last_i = pre.len() - 1;
        assert(post[last_i].chain_id == pre[last_i].chain_id);
    }
}

/// Global reserve conservation theorem: across ALL registered bridge pools, the drop in
/// aggregate reserve balance equals the exact sum of released amounts in the block.
pub proof fn lemma_global_reserve_conservation(
    pre: Seq<RegEntry>,
    post: Seq<RegEntry>,
    releases: Seq<Release>,
)
    requires
        reg_keys_unique(pre),
        post.len() == pre.len(),
        forall|k: int| 0 <= k < releases.len() ==> reg_has_chain(pre, releases[k].chain_id),
        forall|i: int| 0 <= i < pre.len() ==> {
            &&& #[trigger] post[i].chain_id == pre[i].chain_id
            &&& (post[i].balance as int) == (pre[i].balance as int) - chain_sum_spec(releases, pre[i].chain_id)
        },
    ensures
        sum_reg_balances(post) == sum_reg_balances(pre) - sum_release_amounts(releases),
{
    lemma_reg_balance_diff(pre, post, releases);
    lemma_sum_chain_sums_eq_total_releases(pre, releases);
}

/// Verified exec check reproducing the KAT multi-chain block and key boundary cases
/// from `prover/validity/src/bridge_release.rs::kat_json_12`.
pub fn kat_smoke_checks() {
    // 1. Ramp height (`height == AGG_LAG = 6`): no-op even for unregistered / invalid releases.
    let mut reg_ramp: Vec<RegEntry> = Vec::new();
    let mut nf_ramp: Vec<NfKey> = Vec::new();
    let bad_rels = [Release { chain_id: 99, amount: 500, nf: 1 }];
    let r_ramp = apply_releases_12(&mut reg_ramp, &mut nf_ramp, &bad_rels, AGG_LAG);
    assert(r_ramp is Ok);
    assert(reg_ramp.len() == 0 && nf_ramp.len() == 0);

    // 2. Main KAT block (`height == AGG_LAG + 1 = 7`): A=300k, B=250k;
    //    [A:25k, B:40k, A:10k] -> A=265k, B=210k.
    let mut reg: Vec<RegEntry> = Vec::new();
    reg.push(RegEntry { chain_id: 1, balance: 300_000 });
    reg.push(RegEntry { chain_id: 2, balance: 250_000 });
    let mut nfs: Vec<NfKey> = Vec::new();
    let block = [
        Release { chain_id: 1, amount: 25_000, nf: 11 },
        Release { chain_id: 2, amount: 40_000, nf: 22 },
        Release { chain_id: 1, amount: 10_000, nf: 33 },
    ];
    let ghost pre_reg = reg@;
    let r_kat = apply_releases_12(&mut reg, &mut nfs, &block, AGG_LAG + 1);
    proof {
        assert(reg_has_chain(pre_reg, 1)) by { assert(pre_reg[0].chain_id == 1); };
        assert(reg_has_chain(pre_reg, 2)) by { assert(pre_reg[1].chain_id == 2); };
        reveal_with_fuel(chain_sum_spec, 4);
        assert(chain_sum_spec(block@, 1) == 35_000);
        assert(chain_sum_spec(block@, 2) == 40_000);
    }
    assert(r_kat is Ok);
    assert(reg[0].chain_id == 1);
    assert(reg[1].chain_id == 2);
    assert(reg[0].balance == 265_000);
    assert(reg[1].balance == 210_000);
    assert(nfs.len() == 3);
    proof {
        lemma_global_reserve_conservation(pre_reg, reg@, block@);
        reveal_with_fuel(sum_reg_balances, 3);
        reveal_with_fuel(sum_release_amounts, 4);
        assert(sum_reg_balances(reg@) == 475_000);
        assert(sum_reg_balances(pre_reg) == 550_000);
        assert(sum_release_amounts(block@) == 75_000);
    }

    // 3. Boundary case B (underflow by 1) rolls back both registry and nullifier set.
    let mut reg_b: Vec<RegEntry> = Vec::new();
    reg_b.push(RegEntry { chain_id: 1, balance: 249_999 });
    let mut nfs_b: Vec<NfKey> = Vec::new();
    let rel_b = [Release { chain_id: 1, amount: 250_000, nf: 2 }];
    let ghost pre_reg_b = reg_b@;
    let ghost pre_nfs_b = nfs_b@;
    let r_b = apply_releases_12(&mut reg_b, &mut nfs_b, &rel_b, AGG_LAG + 1);
    proof {
        reveal_with_fuel(chain_sum_spec, 2);
        assert(chain_sum_spec(rel_b@, 1) == 250_000);
        assert((pre_reg_b[0].balance as int) < chain_sum_spec(rel_b@, pre_reg_b[0].chain_id));
    }
    assert(r_b is Err);
    assert(reg_b@ == pre_reg_b);
    assert(nfs_b@ == pre_nfs_b);

    // 4. Boundary case F (intra-block duplicate nullifier) rejects and rolls back first debit & nf!
    let mut reg_f: Vec<RegEntry> = Vec::new();
    reg_f.push(RegEntry { chain_id: 1, balance: 300_000 });
    let mut nfs_f: Vec<NfKey> = Vec::new();
    let rel_f = [
        Release { chain_id: 1, amount: 10_000, nf: 6 },
        Release { chain_id: 1, amount: 10_000, nf: 6 },
    ];
    let ghost pre_reg_f = reg_f@;
    let ghost pre_nfs_f = nfs_f@;
    let r_f = apply_releases_12(&mut reg_f, &mut nfs_f, &rel_f, AGG_LAG + 1);
    proof {
        assert(rel_nf_key(rel_f@[0]) == rel_nf_key(rel_f@[1]));
    }
    assert(r_f is Err);
    assert(reg_f@ == pre_reg_f);
    assert(nfs_f@ == pre_nfs_f);
}

} // verus!

fn main() {}
