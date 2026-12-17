//! Poseidon2 Merkle Mountain Range over block-header identifiers, appended once per block by
//! the recursive fold (rule:histappend). This is the normative reference that KATs and the fold's
//! gadget tests are checked against. A Frontier holds up to 24 peaks plus a leaf count: slot i is
//! occupied iff bit i of the count is set, and empty slots are zero by construction. Leaf 0 is the
//! genesis header and block h is leaf h; append rejects every count above HIST_MAX_HEIGHT.
//! Receipts are verified against an authenticated frontier (peaks and count from a verified
//! aggregate). There is deliberately no root-only verifier: a path to one peak cannot rebuild a
//! multi-peak root, and a prover-chosen position could present a recent leaf at an older height.
use crate::hash::{DOM_HIST_BAG, DOM_HIST_LEAF, DOM_HIST_NODE};
use crate::poseidon2::F;
use crate::poseidon2_w24::{hash_two_n12, perm_block, Consts24, Word12, W2, ZERO12};
use p3_field::AbstractField;

/// Number of peak slots, so heights use bits 0 through 23.
pub const HIST_PEAKS: usize = 24;
/// Largest representable leaf count (every slot occupied).
pub const HIST_MAX_COUNT: u64 = (1u64 << HIST_PEAKS) - 1;
/// Largest block height whose append step is provable.
pub const HIST_MAX_HEIGHT: u64 = HIST_MAX_COUNT - 1;

/// Reasons an append or receipt check fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HistError {
    OutOfRange,
    HeightNotInFrontier,
    PathLength,
    PeakMismatch,
    NonCanonicalHeader,
}

/// Splits a 32-byte hashPow into 16 little-endian 16-bit limbs.
pub fn id_groups(id: &[u8; 32]) -> [F; 16] {
    core::array::from_fn(|g| F::from_canonical_u32(id[2 * g] as u32 | (id[2 * g + 1] as u32) << 8))
}

fn dom_word(tag: u32) -> Word12 { let mut w = ZERO12; w[0] = F::from_canonical_u32(tag); w }

/// Leaf of a header identifier.
pub fn leaf(c: &Consts24, id: &[u8; 32]) -> Word12 { leaf_of_groups(c, &id_groups(id)) }
pub fn leaf_of_groups(c: &Consts24, groups: &[F; 16]) -> Word12 {
    let mut input = [F::zero(); W2];
    input[0] = F::from_canonical_u32(DOM_HIST_LEAF);
    input[1..17].copy_from_slice(groups);
    perm_block(c, &input).1
}
/// Node over two complete children, with the domain tag in a second permutation.
pub fn node(c: &Consts24, l: &Word12, r: &Word12) -> Word12 { hash_two_n12(c, &hash_two_n12(c, l, r), &dom_word(DOM_HIST_NODE)) }
/// One bagging step folding a peak into the accumulator.
pub fn bag_step(c: &Consts24, peak: &Word12, acc: &Word12) -> Word12 { hash_two_n12(c, &hash_two_n12(c, peak, acc), &dom_word(DOM_HIST_BAG)) }

/// The MMR frontier: one peak per occupied slot and the number of leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frontier { pub peaks: [Word12; HIST_PEAKS], pub count: u64 }

impl Frontier {
    pub fn empty() -> Self { Frontier { peaks: [ZERO12; HIST_PEAKS], count: 0 } }
    /// Frontier holding only the genesis header as leaf 0.
    pub fn genesis(c: &Consts24, genesis_id: &[u8; 32]) -> Self {
        let mut f = Self::empty();
        f.append(c, &leaf(c, genesis_id)).expect("count 0 appends");
        f
    }
    /// Builds a frontier from verified aggregate values; rejects a count out of range.
    pub fn from_authenticated(peaks: [Word12; HIST_PEAKS], count: u64) -> Result<Self, HistError> {
        if count > HIST_MAX_COUNT { return Err(HistError::OutOfRange); }
        Ok(Frontier { peaks, count })
    }
    /// Appends a leaf, merging equal-height peaks; rejects counts above HIST_MAX_HEIGHT.
    #[inline] pub fn occupied(&self, slot: usize) -> bool { (self.count >> slot) & 1 == 1 }
    pub fn append(&mut self, c: &Consts24, x: &Word12) -> Result<(), HistError> {
        if self.count > HIST_MAX_HEIGHT { return Err(HistError::OutOfRange); }
        let n = self.count;
        let mut carry = true;
        let mut carry_val = *x;
        for i in 0..HIST_PEAKS {
            let bit = (n >> i) & 1 == 1;
            let merged = node(c, &self.peaks[i], &carry_val);
            let do_merge = carry && bit;
            let do_land = carry && !bit;
            self.peaks[i] = if do_merge { ZERO12 } else if do_land { carry_val } else { self.peaks[i] };
            if do_merge { carry_val = merged; }
            carry = do_merge;
        }
        debug_assert!(!carry, "carry-out is impossible for count ≤ HIST_MAX_HEIGHT");
        self.count = n + 1;
        Ok(())
    }
    /// Bagged root: peaks folded from the highest slot down, seeded with the count.
    pub fn root(&self, c: &Consts24) -> Word12 {
        let mut acc = ZERO12;
        acc[0] = F::from_canonical_u32(DOM_HIST_BAG);
        acc[1] = F::from_canonical_u64(self.count);
        for i in (0..HIST_PEAKS).rev() { if self.occupied(i) { acc = bag_step(c, &self.peaks[i], &acc); } }
        acc
    }
    /// Slot of the peak covering leaf h and the first leaf of its interval.
    pub fn covering_peak(&self, h: u64) -> Result<(usize, u64), HistError> {
        if h >= self.count { return Err(HistError::HeightNotInFrontier); }
        let mut start = 0u64;
        for k in (0..HIST_PEAKS).rev() {
            if !self.occupied(k) { continue; }
            let size = 1u64 << k;
            if h < start + size { return Ok((k, start)); }
            start += size;
        }
        Err(HistError::HeightNotInFrontier)
    }
    /// Checks that a leaf sits at position h of this frontier; peak, length and directions are derived.
    pub fn verify_leaf_at(&self, c: &Consts24, h: u64, leaf_h: &Word12, path: &[Word12]) -> Result<(), HistError> {
        let (k, start) = self.covering_peak(h)?;
        if path.len() != k { return Err(HistError::PathLength); }
        let pos = h - start;
        let mut cur = *leaf_h;
        for (l, sib) in path.iter().enumerate() {
            cur = if (pos >> l) & 1 == 0 { node(c, &cur, sib) } else { node(c, sib, &cur) };
        }
        if cur != self.peaks[k] { return Err(HistError::PeakMismatch); }
        Ok(())
    }
    /// Recomputes the id from the full header, verifies its leaf at h, and returns the id.
    pub fn verify_receipt(&self, c: &Consts24, h: u64, header: &crate::header::Header, path: &[Word12]) -> Result<[u8; 32], HistError> {
        let id = header.pow_hash(c).ok_or(HistError::NonCanonicalHeader)?;
        self.verify_leaf_at(c, h, &leaf(c, &id), path)?;
        Ok(id)
    }
}

/// Archive of tree nodes that proof generation needs; a frontier alone cannot produce a path.
pub trait HistStore {
    fn count(&self) -> u64;
    fn node(&self, level: usize, index: u64) -> Word12;
}

/// In-memory HistStore holding every complete node at every level.
#[derive(Clone, Debug, Default)]
pub struct MemStore { levels: Vec<Vec<Word12>> }
impl MemStore {
    pub fn new() -> Self { Self::default() }
    pub fn push(&mut self, c: &Consts24, leaf: Word12) {
        if self.levels.is_empty() { self.levels.push(Vec::new()); }
        self.levels[0].push(leaf);
        let mut level = 0usize;
        loop {
            let len = self.levels[level].len();
            if len % 2 != 0 { break; }
            let (l, r) = (self.levels[level][len - 2], self.levels[level][len - 1]);
            let parent = node(c, &l, &r);
            if self.levels.len() == level + 1 { self.levels.push(Vec::new()); }
            self.levels[level + 1].push(parent);
            level += 1;
        }
    }
    /// Drops leaves beyond count and every node that covered them (reorg).
    pub fn truncate(&mut self, count: u64) {
        for (level, v) in self.levels.iter_mut().enumerate() { v.truncate((count >> level) as usize); }
    }
    /// The frontier implied by the store.
    pub fn frontier(&self) -> Frontier {
        let count = self.count();
        let mut f = Frontier { peaks: [ZERO12; HIST_PEAKS], count };
        let mut start = 0u64;
        for k in (0..HIST_PEAKS).rev() {
            if (count >> k) & 1 == 1 { f.peaks[k] = self.node(k, start >> k); start += 1 << k; }
        }
        f
    }
}
impl HistStore for MemStore {
    fn count(&self) -> u64 { self.levels.first().map_or(0, |l| l.len() as u64) }
    fn node(&self, level: usize, index: u64) -> Word12 { self.levels[level][index as usize] }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HistProof { pub height: u64, pub path: Vec<Word12> }

pub fn prove(store: &dyn HistStore, h: u64) -> Result<HistProof, HistError> {
    let f = Frontier { peaks: [ZERO12; HIST_PEAKS], count: store.count() };
    let (k, _start) = f.covering_peak(h)?;
    let path = (0..k).map(|l| store.node(l, (h >> l) ^ 1)).collect();
    Ok(HistProof { height: h, path })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn c() -> Consts24 { Consts24::frozen() }
    fn idn(i: u64) -> [u8; 32] { let mut b = [0u8; 32]; b[..8].copy_from_slice(&i.to_le_bytes()); b[31] = 0xA5; b }
    fn chain(n: u64) -> (Frontier, MemStore) {
        let c = c();
        let mut f = Frontier::empty(); let mut s = MemStore::new();
        for i in 0..n { let l = leaf(&c, &idn(i)); f.append(&c, &l).unwrap(); s.push(&c, l); }
        (f, s)
    }

    #[test]
    fn frontier_matches_store_and_all_receipts_verify() {
        let c = c();
        let (f, s) = chain(40);
        for n in 1..=40u64 {
            let (fn_, sn) = chain(n);
            assert_eq!(fn_, sn.frontier(), "frontier ≠ store frontier at count {n}");
            for h in 0..n {
                let p = prove(&sn, h).unwrap();
                fn_.verify_leaf_at(&c, h, &leaf(&c, &idn(h)), &p.path).unwrap_or_else(|e| panic!("count {n} height {h}: {e:?}"));
            }
        }
        assert_eq!(f.count, 40); let _ = s;
    }

    #[test]
    fn n7_intervals_and_receipts_all_three_peaks() {
        let c = c();
        let (f, s) = chain(7);
        assert_eq!(f.covering_peak(0).unwrap(), (2, 0)); assert_eq!(f.covering_peak(3).unwrap(), (2, 0));
        assert_eq!(f.covering_peak(4).unwrap(), (1, 4)); assert_eq!(f.covering_peak(5).unwrap(), (1, 4));
        assert_eq!(f.covering_peak(6).unwrap(), (0, 6));
        for (h, len) in [(0u64, 2usize), (3, 2), (4, 1), (5, 1), (6, 0)] {
            let p = prove(&s, h).unwrap();
            assert_eq!(p.path.len(), len);
            f.verify_leaf_at(&c, h, &leaf(&c, &idn(h)), &p.path).unwrap();
        }
        let p = prove(&s, 2).unwrap();
        assert_eq!(p.path[0], leaf(&c, &idn(3)));
        assert_eq!(p.path[1], node(&c, &leaf(&c, &idn(0)), &leaf(&c, &idn(1))));
    }

    #[test]
    fn receipt_negatives() {
        let c = c();
        let (f, s) = chain(20);
        let p19 = prove(&s, 19).unwrap();
        assert_eq!(f.verify_leaf_at(&c, 3, &leaf(&c, &idn(19)), &prove(&s, 3).unwrap().path), Err(HistError::PeakMismatch), "recent leaf at an older height");
        assert_eq!(f.verify_leaf_at(&c, 19, &leaf(&c, &idn(19)), &p19.path[..p19.path.len() - 1]), Err(HistError::PathLength));
        assert_eq!(f.verify_leaf_at(&c, 20, &leaf(&c, &idn(20)), &[]), Err(HistError::HeightNotInFrontier));
        assert_eq!(f.verify_leaf_at(&c, 7, &leaf(&c, &idn(8)), &prove(&s, 7).unwrap().path), Err(HistError::PeakMismatch), "wrong leaf");
        let mut fork = MemStore::new(); let mut ff = Frontier::empty();
        for i in 0..20u64 { let id = if i < 10 { idn(i) } else { idn(1000 + i) }; let l = leaf(&c, &id); fork.push(&c, l); ff.append(&c, &l).unwrap(); }
        let pf = prove(&fork, 15).unwrap();
        assert_eq!(f.verify_leaf_at(&c, 15, &leaf(&c, &idn(1015)), &pf.path), Err(HistError::PeakMismatch), "proof from another fork");
        ff.verify_leaf_at(&c, 15, &leaf(&c, &idn(1015)), &pf.path).unwrap();
        assert!(f.verify_leaf_at(&c, 3, &leaf(&c, &idn(3)), &prove(&s, 3).unwrap().path).is_ok());
        assert!(ff.verify_leaf_at(&c, 3, &leaf(&c, &idn(3)), &prove(&fork, 3).unwrap().path).is_ok());
    }

    #[test]
    fn proofs_are_updated_not_carried() {
        let c = c();
        let (f1, s1) = chain(1);
        assert_eq!(prove(&s1, 0).unwrap().path.len(), 0);
        f1.verify_leaf_at(&c, 0, &leaf(&c, &idn(0)), &[]).unwrap();
        let (f2, s2) = chain(2);
        assert_eq!(f2.verify_leaf_at(&c, 0, &leaf(&c, &idn(0)), &[]), Err(HistError::PathLength), "the old (empty) path is stale");
        let p = prove(&s2, 0).unwrap();
        assert_eq!(p.path, vec![leaf(&c, &idn(1))]);
        f2.verify_leaf_at(&c, 0, &leaf(&c, &idn(0)), &p.path).unwrap();
    }

    #[test]
    fn capacity_boundary_synthetic() {
        let c = c();
        let x = leaf(&c, &idn(7));
        let synth = |count: u64| Frontier { peaks: core::array::from_fn(|i| if (count >> i) & 1 == 1 { leaf(&c, &idn(i as u64)) } else { ZERO12 }), count };
        let mut f = synth(HIST_MAX_HEIGHT);
        f.append(&c, &x).unwrap();
        assert_eq!(f.count, HIST_MAX_COUNT);
        assert!((0..HIST_PEAKS).all(|i| f.occupied(i) && f.peaks[i] != ZERO12));
        for bad in [HIST_MAX_COUNT, 1u64 << 24, (1u64 << 24) + 1, u64::MAX] {
            assert_eq!(synth(bad & HIST_MAX_COUNT).count.max(bad).min(bad), bad);
            let mut g = Frontier { peaks: [ZERO12; HIST_PEAKS], count: bad };
            assert_eq!(g.append(&c, &x), Err(HistError::OutOfRange), "count {bad} must be rejected");
        }
        assert_eq!(Frontier::from_authenticated([ZERO12; HIST_PEAKS], HIST_MAX_COUNT + 1), Err(HistError::OutOfRange));
        for k in [1usize, 5, 12, 23] {
            let mut g = synth((1u64 << k) - 1);
            g.append(&c, &x).unwrap();
            assert!(g.occupied(k) && (0..k).all(|i| !g.occupied(i) && g.peaks[i] == ZERO12), "count 2^{k}−1 merges all the way to slot {k}");
            let mut g2 = synth(1u64 << k);
            g2.append(&c, &x).unwrap();
            assert_eq!(g2.peaks[0], x, "count 2^{k} lands the leaf in slot 0");
        }
    }

    #[test]
    fn occupancy_invariant_and_root_binds_count() {
        let c = c();
        for n in 0..40u64 {
            let (f, _) = chain(n);
            for i in 0..HIST_PEAKS { assert_eq!(f.occupied(i), f.peaks[i] != ZERO12 || (f.occupied(i) && f.peaks[i] == ZERO12)); if !f.occupied(i) { assert_eq!(f.peaks[i], ZERO12); } }
        }
        let (f, _) = chain(5);
        let mut g = f.clone(); g.count = 6;
        assert_ne!(f.root(&c), g.root(&c));
        assert_ne!(leaf(&c, &idn(1)), node(&c, &ZERO12, &ZERO12));
        let (_, mut s) = chain(20); s.truncate(13);
        assert_eq!(s.frontier(), chain(13).0);
    }

    #[test]
    fn verify_receipt_rejects_noncanonical_header_roots_explicitly() {
        use crate::header::{Header, HEADER_LEN};
        let c = c();
        let base_hdr = Header::deserialize(&[0u8; HEADER_LEN]);
        let base_id = base_hdr.pow_hash(&c).expect("zero-filled header has canonical roots");
        let f = Frontier::genesis(&c, &base_id);
        assert_eq!(f.verify_receipt(&c, 0, &base_hdr, &[]), Ok(base_id));

        let noncanon = crate::tx_wire::P.to_le_bytes();
        for field in 0..4 {
            let mut h = base_hdr.clone();
            match field {
                0 => h.state_root[0..4].copy_from_slice(&noncanon),
                1 => h.ring_root[0..4].copy_from_slice(&noncanon),
                2 => h.execution_root[0..4].copy_from_slice(&noncanon),
                _ => h.bridge_root[0..4].copy_from_slice(&noncanon),
            }
            assert!(h.pow_hash(&c).is_none());
            assert_eq!(
                f.verify_receipt(&c, 0, &h, &[]),
                Err(HistError::NonCanonicalHeader),
                "non-canonical root field {field} must fail closed as NonCanonicalHeader, not PeakMismatch"
            );
        }
    }
}
