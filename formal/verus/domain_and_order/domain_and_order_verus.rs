//! Verus verification of Specie's domain separation, network pins, sorted nullifier tree
//! ordering, and coinbase maturity ring indexing:
//!   - `prover/validity/src/signing_domain.rs` (`Network`, `from_id`, `domain_limbs`,
//!     `fork_id_at_in`)
//!   - `prover/fold/specie-fold/src/network_pins.rs` (`genesis_network_table_is_well_formed_in`,
//!     `network_of_genesis`)
//!   - `prover/validity/src/nullifier_w24.rs` (`word_lt_12`, `is_infinity_12`,
//!     low-leaf non-membership)
//!   - `prover/validity/src/ring_w24.rs` (`CoinbaseRing::slot_of`, `new_with_depth`,
//!     maturity window)
//!
//! Proves under `verus --no-cheating`:
//!   1. **Signing domain (`signing_domain.rs`):**
//!      - `Network::network_id` <-> `from_id` exact bijection over `{1, 2, 3}`, rejecting others.
//!      - `domain_limbs` lossless 16-bit split: distinct `(network_id, fork_id)` pairs never
//!        collide on their 4 signing-domain limbs (prevents cross-network & cross-fork replay).
//!      - `fork_id_at_in`: panic-free over any ascending schedule starting at height 0, returns the
//!        exact fork id of the largest activation height `<= height` (deterministic in `height`).
//!   2. **Genesis network pins (`network_pins.rs`):**
//!      - `check_genesis_table` enforces every network appears once and no two networks share a
//!        genesis ID -> `resolve_network_of_genesis` is strictly injective & fail-closed (no
//!        genesis ID can authenticate as two networks, and any unpinned ID yields `None`).
//!   3. **Sorted nullifier / registry key order (`nullifier_w24.rs`):**
//!      - `word_lt_12`: strict total order over `Word12` (irreflexivity, asymmetry, transitivity,
//!        trichotomy) and `ZERO12` minimality (`!word_lt_12(w, ZERO12)`).
//!      - Low-leaf non-membership soundness (`lemma_low_leaf_interval_excludes_key`): in any
//!        strictly sorted list with sentinel `ZERO12` and `+inf` terminator (`ZERO12`), if a leaf
//!        `(v, next)` satisfies `v < key` and (`is_infinity(next)` or `key < next`), then `key`
//!        is strictly absent from the entire set.
//!   4. **Coinbase maturity ring (`ring_w24.rs`):**
//!      - `slot_of(height, depth)` (`height % (1 << depth)`) for all `1 <= depth <= 32`: always
//!        in-bounds (`< 2^depth`), exact `2^depth`-periodicity
//!        (`slot_of(h + 2^depth) == slot_of(h)`), and maturity-window collision freedom
//!        (`0 < h2 - h1 < 2^depth ==> slot_of(h1) != slot_of(h2)`, proving no coinbase commitment
//!        can be overwritten before maturing).
//!
//! Run via `formal/verus/domain_and_order/verify.sh`, which mechanically pins constants and logic
//! against all 4 production source files and kills 6 mutants.

use vstd::prelude::*;

verus! {

pub type Word12 = [u32; 12];
pub const ZERO12: Word12 = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];

// =========================================================================
// 1. Signing domain (in `signing_domain.rs`)
// =========================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Network {
    Mainnet,
    Testnet,
    Regtest,
}

impl Network {
    pub open spec fn id_spec(self) -> u32 {
        match self {
            Network::Mainnet => 1u32,
            Network::Testnet => 2u32,
            Network::Regtest => 3u32,
        }
    }

    pub fn network_id(self) -> (id: u32)
        ensures
            id == self.id_spec(),
            1 <= id <= 3,
    {
        match self {
            Network::Mainnet => 1u32,
            Network::Testnet => 2u32,
            Network::Regtest => 3u32,
        }
    }

    pub fn from_id(id: u32) -> (res: Option<Network>)
        ensures
            match res {
                Some(n) => n.id_spec() == id && 1 <= id <= 3,
                None => id == 0 || id > 3,
            },
    {
        match id {
            1u32 => Some(Network::Mainnet),
            2u32 => Some(Network::Testnet),
            3u32 => Some(Network::Regtest),
            _ => None,
        }
    }
}

mod domain_bv_lemmas {
    use vstd::prelude::*;
    verus! {
        pub broadcast proof fn lemma_u32_lo16_bound(x: u32)
            ensures
                #[trigger] (x & 0xFFFFu32) <= 0xFFFFu32,
        {
            assert((x & 0xFFFFu32) <= 0xFFFFu32) by (bit_vector);
        }

        pub broadcast proof fn lemma_u32_hi16_bound(x: u32)
            ensures
                #[trigger] (x >> 16u32) <= 0xFFFFu32,
        {
            assert((x >> 16u32) <= 0xFFFFu32) by (bit_vector);
        }
    }
}

pub open spec fn domain_limbs_spec(net_id: u32, fork_id: u32) -> [u32; 4] {
    [net_id & 0xFFFFu32, net_id >> 16u32, fork_id & 0xFFFFu32, fork_id >> 16u32]
}

impl Network {
    pub fn fork_schedule(self) -> (sched: &'static [(u64, u32)])
        ensures
            valid_fork_schedule(sched@),
            sched.len() == 1,
            sched[0] == (0u64, 0u32),
    {
        match self {
            Network::Mainnet => &[(0, 0)],
            Network::Testnet => &[(0, 0)],
            Network::Regtest => &[(0, 0)],
        }
    }

    pub fn fork_id_at(self, height: u64) -> (fid: u32)
        ensures
            fid == 0u32,
    {
        fork_id_at_in(self.fork_schedule(), height)
    }

    pub fn domain_limbs(self, height: u64) -> (limbs: [u32; 4])
        ensures
            limbs == domain_limbs_spec(self.id_spec(), 0u32),
            forall|i: int| 0 <= i < 4 ==> limbs[i] <= 0xFFFFu32,
    {
        let (n, d) = (self.network_id(), self.fork_id_at(height));
        [n & 0xFFFF, n >> 16, d & 0xFFFF, d >> 16]
    }
}

broadcast use {domain_bv_lemmas::lemma_u32_lo16_bound, domain_bv_lemmas::lemma_u32_hi16_bound};

/// Anti-replay domain separation: distinct `(network_id, fork_id)` pairs never share
/// `domain_limbs`.
pub proof fn lemma_domain_limbs_injective(n1: u32, f1: u32, n2: u32, f2: u32)
    requires
        domain_limbs_spec(n1, f1) == domain_limbs_spec(n2, f2),
    ensures
        n1 == n2 && f1 == f2,
{
    let a = domain_limbs_spec(n1, f1);
    let b = domain_limbs_spec(n2, f2);
    assert(a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]);
    assert(
        ((n1 & 0xFFFFu32) == (n2 & 0xFFFFu32) && (n1 >> 16u32) == (n2 >> 16u32)) ==> n1 == n2
    ) by (bit_vector);
    assert(
        ((f1 & 0xFFFFu32) == (f2 & 0xFFFFu32) && (f1 >> 16u32) == (f2 >> 16u32)) ==> f1 == f2
    ) by (bit_vector);
}

pub open spec fn valid_fork_schedule(sched: Seq<(u64, u32)>) -> bool {
    sched.len() >= 1
        && sched[0].0 == 0u64
        && forall|i: int, j: int| 0 <= i < j < sched.len() ==> sched[i].0 < sched[j].0
}

pub fn fork_id_at_in(schedule: &[(u64, u32)], height: u64) -> (fid: u32)
    requires
        valid_fork_schedule(schedule@),
    ensures
        exists|idx: int|
            0 <= idx < schedule.len()
                && schedule[idx].0 <= height
                && schedule[idx].1 == fid
                && (idx + 1 < schedule.len() ==> height < schedule[idx + 1].0),
{
    let mut id: u32 = schedule[0].1;
    let ghost mut best: int = 0;
    let mut i: usize = 0;
    while i < schedule.len()
        invariant
            0 <= i <= schedule.len(),
            valid_fork_schedule(schedule@),
            0 <= best < schedule.len(),
            (i == 0 ==> best == 0),
            (i > 0 ==> best == (i - 1) as int),
            schedule[best].0 <= height,
            schedule[best].1 == id,
        ensures
            0 <= best < schedule.len(),
            schedule[best].0 <= height,
            schedule[best].1 == id,
            best + 1 < schedule.len() ==> height < schedule[best + 1].0,
        decreases schedule.len() - i,
    {
        let (h, f) = schedule[i];
        if h <= height {
            id = f;
            proof { best = i as int; }
        } else {
            assert(i > 0);
            assert(best + 1 == i as int);
            break;
        }
        i = i + 1;
    }
    proof {
        assert(0 <= best < schedule.len()
            && schedule[best].0 <= height
            && schedule[best].1 == id
            && (best + 1 < schedule.len() ==> height < schedule[best + 1].0));
    }
    id
}

// =========================================================================
// 2. Genesis network pin table (in `network_pins.rs`)
// =========================================================================

pub type Hash32 = [u8; 32];

pub fn hash32_eq(a: &Hash32, b: &Hash32) -> (eq: bool)
    ensures
        eq <==> (*a == *b),
{
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            forall|j: int| 0 <= j < i ==> a[j] == b[j],
        decreases 32 - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(*a =~= *b);
    true
}

pub open spec fn genesis_rows_distinct_pin(rows: Seq<(Network, Option<Hash32>)>, i: int, j: int) -> bool
    recommends 0 <= i < rows.len() && 0 <= j < rows.len(),
{
    match (rows[i].1, rows[j].1) {
        (Some(h1), Some(h2)) => h1 != h2,
        _ => true,
    }
}

pub open spec fn genesis_table_well_formed(rows: Seq<(Network, Option<Hash32>)>) -> bool {
    // 1. No network appears twice.
    &&& forall|i: int, j: int| 0 <= i < j < rows.len() ==> rows[i].0 != rows[j].0
    // 2. Every network (Mainnet, Testnet, Regtest) appears.
    &&& exists|i: int| 0 <= i < rows.len() && rows[i].0 == Network::Mainnet
    &&& exists|i: int| 0 <= i < rows.len() && rows[i].0 == Network::Testnet
    &&& exists|i: int| 0 <= i < rows.len() && rows[i].0 == Network::Regtest
    // 3. No two distinct rows claim the same pinned genesis hash.
    &&& forall|i: int, j: int| 0 <= i < j < rows.len() ==> #[trigger] genesis_rows_distinct_pin(rows, i, j)
}

pub fn check_genesis_table(rows: &[(Network, Option<Hash32>)]) -> (ok: bool)
    ensures
        ok <==> genesis_table_well_formed(rows@),
{
    let mut seen_main = false;
    let mut seen_test = false;
    let mut seen_reg = false;
    let mut i: usize = 0;
    while i < rows.len()
        invariant
            0 <= i <= rows.len(),
            seen_main <==> exists|k: int| 0 <= k < i && rows[k].0 == Network::Mainnet,
            seen_test <==> exists|k: int| 0 <= k < i && rows[k].0 == Network::Testnet,
            seen_reg <==> exists|k: int| 0 <= k < i && rows[k].0 == Network::Regtest,
            forall|a: int, b: int| 0 <= a < b < i ==> rows[a].0 != rows[b].0,
            forall|a: int, b: int| 0 <= a < b < i ==> #[trigger] genesis_rows_distinct_pin(rows@, a, b),
        decreases rows.len() - i,
    {
        match rows[i].0 {
            Network::Mainnet => seen_main = true,
            Network::Testnet => seen_test = true,
            Network::Regtest => seen_reg = true,
        }
        let mut j: usize = 0;
        while j < i
            invariant
                0 <= j <= i < rows.len(),
                forall|a: int| 0 <= a < j ==> rows[a].0 != rows[i as int].0,
                forall|a: int| 0 <= a < j ==> #[trigger] genesis_rows_distinct_pin(rows@, a, i as int),
            decreases i - j,
        {
            if rows[j].0.network_id() == rows[i].0.network_id() {
                assert(rows[j as int].0 == rows[i as int].0);
                return false;
            }
            match (&rows[j].1, &rows[i].1) {
                (Some(h1), Some(h2)) => {
                    if hash32_eq(h1, h2) {
                        assert(!genesis_rows_distinct_pin(rows@, j as int, i as int));
                        return false;
                    }
                }
                _ => {}
            }
            j = j + 1;
        }
        i = i + 1;
    }
    seen_main && seen_test && seen_reg
}

/// Fail-closed genesis resolver: returns `Some(net)` iff a unique row pins `id`, else `None`.
pub fn resolve_network_of_genesis(
    rows: &[(Network, Option<Hash32>)],
    id: &Hash32,
) -> (res: Option<Network>)
    requires
        genesis_table_well_formed(rows@),
    ensures
        match res {
            Some(n) => {
                &&& exists|k: int| 0 <= k < rows.len() && rows[k].0 == n && rows[k].1 == Some(*id)
                &&& forall|k: int| 0 <= k < rows.len() && rows[k].1 == Some(*id) ==> rows[k].0 == n
            }
            None => forall|k: int| 0 <= k < rows.len() ==> rows[k].1 != Some(*id),
        },
{
    let mut i: usize = 0;
    while i < rows.len()
        invariant
            0 <= i <= rows.len(),
            genesis_table_well_formed(rows@),
            forall|k: int| 0 <= k < i ==> rows[k].1 != Some(*id),
        decreases rows.len() - i,
    {
        match &rows[i].1 {
            Some(h) => {
                if hash32_eq(h, id) {
                    let net = rows[i].0;
                    proof {
                        assert(rows[i as int].0 == net && rows[i as int].1 == Some(*id));
                        assert forall|k: int| 0 <= k < rows.len() && rows[k].1 == Some(*id) implies rows[k].0 == net by {
                            if k < i as int {
                                assert(rows[k].1 != Some(*id));
                            } else if k > i as int {
                                assert(genesis_rows_distinct_pin(rows@, i as int, k));
                            }
                        };
                    }
                    return Some(net);
                }
            }
            None => {}
        }
        i = i + 1;
    }
    None
}

// =========================================================================
// 3. Sorted nullifier / registry key order (in `nullifier_w24.rs`)
// =========================================================================

pub open spec fn word_lt_from(a: Word12, b: Word12, rem: int) -> bool
    decreases rem,
{
    if rem <= 0 {
        false
    } else {
        let i = rem - 1;
        if a[i] != b[i] {
            a[i] < b[i]
        } else {
            word_lt_from(a, b, i)
        }
    }
}

pub open spec fn word_lt_spec(a: Word12, b: Word12) -> bool {
    word_lt_from(a, b, 12)
}

pub open spec fn is_infinity_spec(w: Word12) -> bool {
    forall|i: int| 0 <= i < 12 ==> w[i] == 0u32
}

pub fn word_lt_12(a: &Word12, b: &Word12) -> (lt: bool)
    ensures
        lt <==> word_lt_spec(*a, *b),
{
    let mut rem: usize = 12;
    while rem > 0
        invariant
            0 <= rem <= 12,
            word_lt_spec(*a, *b) <==> word_lt_from(*a, *b, rem as int),
        decreases rem,
    {
        let i = rem - 1;
        if a[i] != b[i] {
            assert(word_lt_from(*a, *b, rem as int) <==> (a[i as int] < b[i as int]));
            return a[i] < b[i];
        }
        rem = i;
    }
    false
}

pub fn is_infinity_12(w: &Word12) -> (inf: bool)
    ensures
        inf <==> is_infinity_spec(*w),
        inf <==> (*w == ZERO12),
{
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            forall|j: int| 0 <= j < i ==> w[j] == 0u32,
        decreases 12 - i,
    {
        if w[i] != 0u32 {
            return false;
        }
        i = i + 1;
    }
    assert(*w =~= ZERO12);
    true
}

pub proof fn lemma_word_lt_from_order(a: Word12, b: Word12, c: Word12, rem: int)
    requires 0 <= rem <= 12,
    ensures
        !word_lt_from(a, a, rem),
        word_lt_from(a, b, rem) ==> !word_lt_from(b, a, rem),
        (word_lt_from(a, b, rem) && word_lt_from(b, c, rem)) ==> word_lt_from(a, c, rem),
        (!word_lt_from(a, b, rem) && !word_lt_from(b, a, rem)) ==>
            (forall|j: int| 0 <= j < rem ==> a[j] == b[j]),
    decreases rem,
{
    if rem > 0 {
        lemma_word_lt_from_order(a, b, c, rem - 1);
    }
}

/// Strict total order over `Word12` + `ZERO12` minimality.
pub proof fn lemma_word_lt_strict_total_order(a: Word12, b: Word12, c: Word12)
    ensures
        !word_lt_spec(a, a),
        word_lt_spec(a, b) ==> !word_lt_spec(b, a),
        (word_lt_spec(a, b) && word_lt_spec(b, c)) ==> word_lt_spec(a, c),
        word_lt_spec(a, b) || word_lt_spec(b, a) || a == b,
        !word_lt_spec(a, ZERO12),
{
    lemma_word_lt_from_order(a, b, c, 12);
    if !word_lt_spec(a, b) && !word_lt_spec(b, a) {
        assert(a =~= b);
    }
    reveal_with_fuel(word_lt_from, 13);
}

/// Low-leaf non-membership soundness: if a sorted list `keys` (starting at sentinel `ZERO12`)
/// has `keys[low] < key` and either `low` is the last element (`+inf` successor) or
/// `key < keys[low + 1]`, then `key` is strictly absent from EVERY position of `keys`!
pub proof fn lemma_low_leaf_interval_excludes_key(keys: Seq<Word12>, low: int, key: Word12)
    requires
        keys.len() >= 1,
        0 <= low < keys.len(),
        forall|i: int, j: int| 0 <= i < j < keys.len() ==> word_lt_spec(keys[i], keys[j]),
        word_lt_spec(keys[low], key),
        low + 1 < keys.len() ==> word_lt_spec(key, keys[low + 1]),
    ensures
        forall|i: int| 0 <= i < keys.len() ==> keys[i] != key,
{
    assert forall|i: int| 0 <= i < keys.len() implies keys[i] != key by {
        if i < low {
            assert(word_lt_spec(keys[i], keys[low]));
            lemma_word_lt_strict_total_order(keys[i], keys[low], key);
            lemma_word_lt_strict_total_order(key, key, key);
        } else if i == low {
            lemma_word_lt_strict_total_order(key, key, key);
        } else if i == low + 1 {
            lemma_word_lt_strict_total_order(key, key, key);
        } else {
            assert(low + 1 < i);
            assert(word_lt_spec(keys[low + 1], keys[i]));
            lemma_word_lt_strict_total_order(key, keys[low + 1], keys[i]);
            lemma_word_lt_strict_total_order(key, key, key);
        }
    };
}

// =========================================================================
// 4. Coinbase maturity ring indexing (in `ring_w24.rs`)
// =========================================================================

pub const RING_DEPTH: usize = 7;
pub const RING_SLOTS: usize = 128; // 1 << 7

pub open spec fn ring_slots_spec(depth: usize) -> u64
    recommends 1 <= depth <= 32,
{
    1u64 << (depth as u64)
}

pub proof fn lemma_ring_slots_positive(depth: usize)
    requires
        1 <= depth <= 32,
    ensures
        2u64 <= ring_slots_spec(depth) <= 4_294_967_296u64,
        depth == RING_DEPTH ==> ring_slots_spec(depth) == RING_SLOTS as u64,
{
    let d: u64 = depth as u64;
    assert(
        (1u64 <= d && d <= 32u64) ==> (2u64 <= (1u64 << d) && (1u64 << d) <= 4_294_967_296u64)
    ) by (bit_vector);
    assert((1u64 << 7u64) == 128u64) by (bit_vector);
}

pub struct CoinbaseRingMeta {
    pub depth: usize,
}

mod ring_bv_lemmas {
    use vstd::prelude::*;
    verus! {
        pub broadcast proof fn lemma_usize_shl_eq_u64(d: usize)
            requires
                1 <= d <= 31,
            ensures
                (#[trigger] (1usize << d)) as u64 == (1u64 << (d as u64)),
                (1usize << d) >= 2usize,
        {
            let du: u64 = d as u64;
            assert((1u64 <= du && du <= 31u64) ==> (2u64 <= (1u64 << du) && (1u64 << du) <= 2_147_483_648u64)) by (bit_vector);
            assert((1usize <= d && d <= 31usize) ==> (2usize <= (1usize << d) && ((1usize << d) as u64) == (1u64 << (d as u64)))) by (bit_vector);
        }
    }
}

mod exact_ring {
    use vstd::prelude::*;
    use super::{CoinbaseRingMeta, ring_slots_spec, ring_bv_lemmas};

    verus! {
        broadcast use ring_bv_lemmas::lemma_usize_shl_eq_u64;

        impl CoinbaseRingMeta {
            /// Exact byte-bound body of `CoinbaseRing::slots` in `ring_w24.rs`.
            pub fn slots(&self) -> (s: usize)
                requires
                    1 <= self.depth <= 31,
                ensures
                    s as u64 == ring_slots_spec(self.depth),
                    s >= 2,
            { 1 << self.depth }

            /// Exact byte-bound body of `CoinbaseRing::slot_of` in `ring_w24.rs`.
            pub fn slot_of(&self, height: u64) -> (slot: usize)
                requires
                    1 <= self.depth <= 31,
                ensures
                    slot as u64 == height % ring_slots_spec(self.depth),
                    (slot as u64) < ring_slots_spec(self.depth),
            { (height % self.slots() as u64) as usize }
        }
    }
}

/// Verified mirror of `CoinbaseRing::slot_of` in `ring_w24.rs` covering the full `1..=32` range.
pub fn ring_slot_of(height: u64, depth: usize) -> (slot: u64)
    requires
        1 <= depth <= 32,
    ensures
        slot == height % ring_slots_spec(depth),
        slot < ring_slots_spec(depth),
{
    proof { lemma_ring_slots_positive(depth); }
    let slots: u64 = 1u64 << (depth as u64);
    height % slots
}

/// Maturity-window collision freedom: two distinct heights within `< 2^depth` blocks of each
/// other NEVER map to the same ring slot (no coinbase commitment can be overwritten before
/// maturing), and heights exactly `2^depth` apart ALWAYS map to the same slot (exact pop).
pub proof fn lemma_ring_maturity_window(h1: u64, h2: u64, depth: usize)
    requires
        1 <= depth <= 32,
        h1 < h2,
        h2 - h1 < ring_slots_spec(depth),
    ensures
        (h1 % ring_slots_spec(depth)) != (h2 % ring_slots_spec(depth)),
        h1 <= u64::MAX - ring_slots_spec(depth) ==>
            (((h1 + ring_slots_spec(depth)) as u64) % ring_slots_spec(depth))
                == (h1 % ring_slots_spec(depth)),
{
    lemma_ring_slots_positive(depth);
    let m = ring_slots_spec(depth) as int;
    let d = (h2 as int) - (h1 as int);
    assert(0 < d < m);
    let q1 = (h1 as int) / m;
    let r1 = (h1 as int) % m;
    let q2 = (h2 as int) / m;
    let r2 = (h2 as int) % m;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(h1 as int, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(h2 as int, m);
    if r1 == r2 {
        assert((q2 - q1) * m == d) by (nonlinear_arith)
            requires
                h1 as int == m * q1 + r1,
                h2 as int == m * q2 + r2,
                r1 == r2,
                d == h2 as int - h1 as int;
        assert(false) by (nonlinear_arith)
            requires
                m >= 2,
                0 < d < m,
                (q2 - q1) * m == d;
    }
    if h1 <= u64::MAX - ring_slots_spec(depth) {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(h1 as int, m);
    }
}

} // verus!

fn main() {}
