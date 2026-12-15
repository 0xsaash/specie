//! Reference (test/oracle) width-24 sorted indexed Merkle tree for the bridge-in nullifier set
//! (def:nullifierset). Depth 30, sentinel seed, low-leaf non-membership, +inf successor, and a
//! reversible splice journal. Every hash is `hash_two_n12` over 12-limb `Word12` digests.
//!
//! Leaf encoding over 12-limb Words:
//!   v    = h2_12(chain_id, h2_12(nf, [DOM_NULLIFIER, 0^11]))   (chain-separated key)
//!   ptr  = h2_12(next_value, [next_index, 0^11])
//!   leaf = h2_12(v, ptr)
//! An empty slot is ZERO12. Index 0 is the sentinel (0,0,0) covering [0, inf); a next_value of 0
//! means +inf. Keys are ordered as 12-limb integers, most-significant limb (limb 11) first.

use std::collections::BTreeMap;

use crate::poseidon2::F;
use crate::poseidon2_w24::{hash_two_n12, Consts24, Word12, N2, ZERO12};
use p3_field::{AbstractField, PrimeField32};

// spec: def:nullifierset
/// Tree depth: 2^30 leaf slots.
pub const DEPTH: usize = 30;
/// Domain tag (ASCII "NULL") that keys the nullifier hash.
pub const DOM_NULLIFIER: u32 = 0x4E55_4C4C;

/// Builds [x, 0^11]: a small integer placed in limb 0 of a 12-limb Word.
pub fn limb0_12(x: u32) -> Word12 {
    let mut w = [F::zero(); N2];
    w[0] = F::from_canonical_u32(x);
    w
}
/// Chain-separated nullifier key h2_12(chain_id, h2_12(nf, [DOM_NULLIFIER, 0^11])).
pub fn nf_key_12(c: &Consts24, chain_id: &Word12, nf: &Word12) -> Word12 {
    let inner = hash_two_n12(c, nf, &limb0_12(DOM_NULLIFIER));
    hash_two_n12(c, chain_id, &inner)
}
/// Leaf hash h2_12(v, h2_12(next_value, [next_index, 0^11])).
pub fn leaf_hash_12(c: &Consts24, v: &Word12, next_value: &Word12, next_index: u32) -> Word12 {
    let ptr = hash_two_n12(c, next_value, &limb0_12(next_index));
    hash_two_n12(c, v, &ptr)
}
/// Equality over all 12 limbs.
#[inline]
pub fn word_eq_12(a: &Word12, b: &Word12) -> bool {
    (0..N2).all(|i| a[i] == b[i])
}
/// Strict order as 12-limb integers, most-significant limb (limb 11) first.
pub fn word_lt_12(a: &Word12, b: &Word12) -> bool {
    for i in (0..N2).rev() {
        let (x, y) = (a[i].as_canonical_u32(), b[i].as_canonical_u32());
        if x != y {
            return x < y;
        }
    }
    false
}
/// True iff the word is the +inf sentinel (all limbs zero).
#[inline]
pub fn is_infinity_12(w: &Word12) -> bool {
    w.iter().all(|x| x.as_canonical_u32() == 0)
}

#[inline]
fn zero() -> Word12 {
    ZERO12
}

/// A live leaf: nullifier key `v` and its forward pointer to the next key in sorted order.
#[derive(Clone, Debug)]
pub struct Leaf {
    pub v: Word12,
    pub next_index: u64,
    pub next_value: Word12,
}

/// Hash of a leaf as h2_12(v, h2_12(next_value, [next_index, 0^11])).
pub fn leaf_hash(c: &Consts24, l: &Leaf) -> Word12 {
    leaf_hash_12(c, &l.v, &l.next_value, l.next_index as u32)
}

/// The chain-separated nullifier key for `(chain_id, nf)`.
pub fn nf_key(c: &Consts24, chain_id: &Word12, nf: &Word12) -> Word12 {
    nf_key_12(c, chain_id, nf)
}

/// Empty-subtree roots: z[0] is the empty leaf, z[k+1] = h2_12(z[k], z[k]).
pub fn zero_ladder(c: &Consts24) -> [Word12; DEPTH + 1] {
    let mut z = [zero(); DEPTH + 1];
    for k in 0..DEPTH {
        z[k + 1] = hash_two_n12(c, &z[k], &z[k]);
    }
    z
}

fn subtree_root(c: &Consts24, occ: &[(u64, Word12)], level: usize, z: &[Word12; DEPTH + 1]) -> Word12 {
    if occ.is_empty() {
        return z[level];
    }
    if level == 0 {
        return occ[0].1;
    }
    let bit = level - 1;
    let mut left = Vec::new();
    let mut right = Vec::new();
    for &(idx, val) in occ {
        if (idx >> bit) & 1 == 0 {
            left.push((idx, val));
        } else {
            right.push((idx, val));
        }
    }
    hash_two_n12(c, &subtree_root(c, &left, level - 1, z), &subtree_root(c, &right, level - 1, z))
}

// spec: rule:reorg
/// One reversible splice: enough to undo an insert exactly (rule:reorg).
#[derive(Clone, Debug)]
pub struct Undo {
    pub new_index: u64,
    pub low_index: u64,
    pub low_prev_next_index: u64,
    pub low_prev_next_value: Word12,
}

/// The reference nullifier set: sentinel plus inserted leaves, high-water mark and journal.
#[derive(Clone)]
pub struct Nullifier {
    pub leaves: BTreeMap<u64, Leaf>,
    pub h: u64,
    // spec: rule:reorg
    pub journal: Vec<Undo>,
}

impl Default for Nullifier {
    fn default() -> Self {
        Self::seeded()
    }
}

impl Nullifier {
    /// Genesis state: index 0 holds the sentinel (0,0,0) and the high-water mark is 1.
    pub fn seeded() -> Self {
        let mut leaves = BTreeMap::new();
        leaves.insert(0, Leaf { v: zero(), next_index: 0, next_value: zero() });
        Nullifier { leaves, h: 1, journal: Vec::new() }
    }

    fn occupied(&self, c: &Consts24) -> Vec<(u64, Word12)> {
        self.leaves.iter().map(|(&i, l)| (i, leaf_hash(c, l))).collect()
    }

    pub fn root(&self, c: &Consts24) -> Word12 {
        let z = zero_ladder(c);
        subtree_root(c, &self.occupied(c), DEPTH, &z)
    }

    /// Bottom-up authentication path (30 siblings) for `index`.
    pub fn path(&self, c: &Consts24, index: u64) -> Vec<Word12> {
        let z = zero_ladder(c);
        let occ = self.occupied(c);
        let mut sibs = Vec::with_capacity(DEPTH);
        for level in 0..DEPTH {
            let want_hi = index >> (level + 1);
            let ibit = (index >> level) & 1;
            let sib: Vec<(u64, Word12)> = occ
                .iter()
                .cloned()
                .filter(|(j, _)| (j >> (level + 1)) == want_hi && ((j >> level) & 1) != ibit)
                .collect();
            sibs.push(subtree_root(c, &sib, level, &z));
        }
        sibs
    }

    /// Recomputes the root from a leaf value and its path (the verifier's check).
    pub fn root_from_path(c: &Consts24, index: u64, leaf: &Word12, path: &[Word12]) -> Word12 {
        let mut node = *leaf;
        for (level, sib) in path.iter().enumerate() {
            node = if (index >> level) & 1 == 0 {
                hash_two_n12(c, &node, sib)
            } else {
                hash_two_n12(c, sib, &node)
            };
        }
        node
    }

    /// Index of the low leaf covering `v`, i.e. v_low < v < v_next (+inf is an open top).
    pub fn low_leaf(&self, v: &Word12) -> u64 {
        for (&i, l) in &self.leaves {
            let below = word_lt_12(&l.v, v);
            let above = is_infinity_12(&l.next_value) || word_lt_12(v, &l.next_value);
            if below && above {
                return i;
            }
        }
        unreachable!("indexed MT invariant: the sorted list always covers every value")
    }

    /// True iff some leaf already stores key `v` (a replayed burn).
    pub fn contains_key(&self, v: &Word12) -> bool {
        self.leaves.values().any(|l| word_eq_12(&l.v, v))
    }

    // spec: rule:reorg
    // Primitive only: block-level releases must go through `bridge_release::apply_releases_12`,
    // which also enforces the aggregate balance check, the prior-block registry and atomicity.
    /// Inserts a nullifier and journals the splice; Err on replay or a full tree.
    pub fn insert(&mut self, c: &Consts24, chain_id: &Word12, nf: &Word12) -> Result<u64, ()> {
        let v = nf_key(c, chain_id, nf);
        if self.contains_key(&v) {
            return Err(());
        }
        // At 2^30 leaves a further index would alias a lower leaf, so insertion fails closed.
        if self.h >= (1u64 << DEPTH) {
            return Err(());
        }
        let low = self.low_leaf(&v);
        let low_leaf = self.leaves[&low].clone();
        let j = self.h;
        self.h += 1;
        self.leaves.insert(j, Leaf { v, next_index: low_leaf.next_index, next_value: low_leaf.next_value });
        let lm = self.leaves.get_mut(&low).unwrap();
        lm.next_index = j;
        lm.next_value = v;
        self.journal.push(Undo {
            new_index: j,
            low_index: low,
            low_prev_next_index: low_leaf.next_index,
            low_prev_next_value: low_leaf.next_value,
        });
        Ok(j)
    }

    /// Journal position to pass to `revert_to` to disconnect later inserts.
    pub fn checkpoint(&self) -> usize {
        self.journal.len()
    }

    /// Undoes the most recent insert exactly; false if the journal is empty.
    pub fn revert_last(&mut self) -> bool {
        let Some(u) = self.journal.pop() else { return false };
        self.leaves.remove(&u.new_index);
        let lm = self.leaves.get_mut(&u.low_index).expect("low leaf present");
        lm.next_index = u.low_prev_next_index;
        lm.next_value = u.low_prev_next_value;
        self.h = u.new_index;
        true
    }

    /// Reverts inserts back to a checkpoint, restoring the exact prior root.
    pub fn revert_to(&mut self, checkpoint: usize) {
        while self.journal.len() > checkpoint {
            self.revert_last();
        }
    }
}

pub use crate::poseidon2_w24::hexw;

/// A test nullifier Word12 from a small integer in limb 0.
pub fn word_of(x: u32) -> Word12 {
    limb0_12(x)
}

/// Emits the nullifier known-answer-test JSON at the width-24 digest.
pub fn kat_json(c: &Consts24, spec_version: &str) -> String {
    let quote = |w: &Word12| format!("\"{}\"", hexw(w));
    let path_json = |p: &[Word12]| -> String {
        let items: Vec<String> = p.iter().map(quote).collect();
        format!("[{}]", items.join(","))
    };
    let seq: [(&str, u32); 4] = [
        ("insert_first_low_is_sentinel", 1),
        ("insert_tail_append", 6),
        ("insert_interior_splice", 5),
        ("insert_new_maximum_low_is_current_max", 4),
    ];

    let mut t = Nullifier::seeded();
    let genesis_root = t.root(c);
    let sentinel_leaf = leaf_hash(c, &t.leaves[&0]);
    let chain_id = word_of(0xC0DE_0001);
    let chain_id_b = word_of(0xC0DE_0002);

    let mut vectors: Vec<String> = Vec::new();
    for (name, k) in seq {
        let nf = word_of(k);
        let v = nf_key(c, &chain_id, &nf);
        let pre_root = t.root(c);
        let low = t.low_leaf(&v);
        let low_leaf = t.leaves[&low].clone();
        let low_path = t.path(c, low);
        let new_index = t.insert(c, &chain_id, &nf).expect("valid insert");
        let new_leaf = t.leaves[&new_index].clone();
        let post_root = t.root(c);
        vectors.push(format!(
            "    {{ \"name\": \"{name}\", \"nf\": {nf}, \"v\": {v}, \"pre_root\": {pre}, \"low_leaf\": {{ \"index\": {low}, \"v\": {lv}, \"next_index\": {lni}, \"next_value\": {lnv} }}, \"low_leaf_path\": {path}, \"new_index\": {ni}, \"new_leaf\": {{ \"v\": {nv}, \"next_index\": {nni}, \"next_value\": {nnv} }}, \"post_root\": {post} }}",
            nf = quote(&nf), v = quote(&v), pre = quote(&pre_root),
            low = low, lv = quote(&low_leaf.v), lni = low_leaf.next_index, lnv = quote(&low_leaf.next_value),
            path = path_json(&low_path),
            ni = new_index, nv = quote(&new_leaf.v), nni = new_leaf.next_index, nnv = quote(&new_leaf.next_value),
            post = quote(&post_root),
        ));
    }
    let replay_nf = word_of(1);
    let replay_v = nf_key(c, &chain_id, &replay_nf);
    let present_at = *t.leaves.iter().find(|(_, l)| word_eq_12(&l.v, &replay_v)).map(|(i, _)| i).unwrap();
    let pre_replay_root = t.root(c);
    let replay_rejects = t.insert(c, &chain_id, &replay_nf).is_err();
    let replay_root_unchanged = word_eq_12(&pre_replay_root, &t.root(c));
    let sep_v = nf_key(c, &chain_id_b, &replay_nf);
    let sep_pre_root = t.root(c);
    let sep_low = t.low_leaf(&sep_v);
    let sep_low_leaf = t.leaves[&sep_low].clone();
    let sep_low_path = t.path(c, sep_low);
    let sep_new_index = t.insert(c, &chain_id_b, &replay_nf).expect("chain-separated nf is a distinct key");
    let sep_new_leaf = t.leaves[&sep_new_index].clone();
    let final_root = t.root(c);

    format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"depth\": {depth},\n  \"digest_width\": 24,\n  \"digest_limbs\": 12,\n  \"dom_nullifier\": \"0x4e554c4c\",\n  \"chain_id\": {cid},\n  \"chain_id_b\": {cidb},\n  \"empty_leaf\": \"{empty}\",\n  \"r_genesis\": \"{rgen}\",\n  \"sentinel_leaf\": {sentinel},\n  \"genesis_root\": {genesis},\n  \"genesis_root_is_not_r_genesis\": true,\n  \"vectors\": [\n{vecs}\n  ],\n  \"replay\": {{ \"name\": \"replay_rejects\", \"nf\": {rnf}, \"v\": {rv}, \"already_present_at_index\": {pa}, \"rejects\": {rej}, \"root_unchanged\": {rootsame} }},\n  \"chain_separation\": {{ \"name\": \"same_nf_other_chain_is_distinct\", \"nf\": {rnf}, \"chain_id_b\": {cidb}, \"v\": {sv}, \"pre_root\": {spre}, \"low_leaf\": {{ \"index\": {slow}, \"v\": {slv}, \"next_index\": {slni}, \"next_value\": {slnv} }}, \"low_leaf_path\": {spath}, \"new_index\": {sni}, \"new_leaf\": {{ \"v\": {snv}, \"next_index\": {snni}, \"next_value\": {snnv} }}, \"post_root\": {spost} }}\n}}\n",
        spec = spec_version,
        depth = DEPTH,
        empty = hexw(&zero()),
        rgen = hexw(&zero_ladder(c)[DEPTH]),
        cid = quote(&chain_id),
        cidb = quote(&chain_id_b),
        sentinel = quote(&sentinel_leaf),
        genesis = quote(&genesis_root),
        vecs = vectors.join(",\n"),
        rnf = quote(&replay_nf),
        rv = quote(&replay_v),
        pa = present_at,
        rej = replay_rejects,
        rootsame = replay_root_unchanged,
        sv = quote(&sep_v),
        spre = quote(&sep_pre_root),
        slow = sep_low, slv = quote(&sep_low_leaf.v), slni = sep_low_leaf.next_index, slnv = quote(&sep_low_leaf.next_value),
        spath = path_json(&sep_low_path),
        sni = sep_new_index, snv = quote(&sep_new_leaf.v), snni = sep_new_leaf.next_index, snnv = quote(&sep_new_leaf.next_value),
        spost = quote(&final_root),
    )
}
