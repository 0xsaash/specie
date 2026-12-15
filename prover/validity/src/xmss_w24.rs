//! XMSS over the production width-24 WOTS+: the many-time owner root.
//!
//! The coin owner is the XMSS root, not a single WOTS public key. One static address can receive
//! forever and each spend uses a different leaf, so the one-time limit of WOTS never binds.
//! Leaves are bare WOTS keys from `crate::wots_w24`; per-leaf domain separation comes from a
//! per-leaf `kp_seed` derived from the tree `kp_seed`, so there is a single chain construction.
//! This file holds key generation, the Merkle tree, sign/verify (a test oracle), the BDS auth-path
//! traversal for fast signing, and the stateful wallet cursor and serialization of signer state.

use p3_field::AbstractField;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::wots_w24 as wots;
use crate::poseidon2_w24::{hash_two_n12, Consts24, Word12, F, ZERO12};

/// Number of field elements in the tree `kp_seed` (the WOTS `kp_seed` has 5).
pub const KP: usize = 4;

/// Consensus XMSS tree height: 2^H signatures per address, fixed chain-wide.
pub const H: usize = 16;

pub const DOM_TREE: u32 = 0x58_4d_53_53;

pub type KpSeed = [F; KP];








/// Derives the secret WOTS chain bottoms for a leaf from the secret seed.
pub fn wots_sk(c: &Consts24, sk_seed: &Word12, leaf: u32) -> [Word12; wots::CHAINS] {
    core::array::from_fn(|i| {
        let mut idx = ZERO12;
        idx[0] = F::new(leaf);
        idx[1] = F::new(i as u32);
        hash_two_n12(c, sk_seed, &idx)
    })
}

/// Derives the per-leaf WOTS randomizer from the tree `kp_seed`, separating leaves.
pub fn wots_kp_for_leaf(c: &Consts24, kp: &KpSeed, leaf: u32) -> wots::KpSeed {
    let mut idx = ZERO12;
    idx[0] = F::new(leaf);
    let mut seed = ZERO12;
    seed[..KP].copy_from_slice(kp);
    let h = hash_two_n12(c, &seed, &idx);
    core::array::from_fn(|i| h[i])
}

/// Computes the Merkle leaf value: full WOTS chains then public-key compression.
pub fn wots_leaf_pk(c: &Consts24, sk_seed: &Word12, kp: &KpSeed, leaf: u32) -> Word12 {
    let sk = wots_sk(c, sk_seed, leaf);
    let wkp = wots_kp_for_leaf(c, kp, leaf);
    let ends: [Word12; wots::CHAINS] =
        core::array::from_fn(|i| wots::chain(c, &sk[i], &wkp, i as u32, 0, wots::L as u32));
    wots::compress_pk(c, &ends, &wkp)
}


/// Builds the tree-node tweak block `[DOM_TREE, height, index, kp_seed, 0]`.
pub fn tree_tweak(kp: &KpSeed, height: u32, index: u32) -> Word12 {
    let mut t = ZERO12;
    t[0] = F::new(DOM_TREE);
    t[1] = F::new(height);
    t[2] = F::new(index);
    t[3..3 + KP].copy_from_slice(kp);
    t
}

/// Hashes two children into a tweaked parent node (two permutations).
pub fn tree_node(c: &Consts24, left: &Word12, right: &Word12, kp: &KpSeed, height: u32, index: u32) -> Word12 {
    let inner = hash_two_n12(c, left, right);
    hash_two_n12(c, &inner, &tree_tweak(kp, height, index))
}

/// A materialized XMSS keypair: secret seed, public seed, all leaf keys and the root.
pub struct Xmss {
    pub h: usize,
    pub sk_seed: Word12,
    pub kp: KpSeed,
    pub leaves: Vec<Word12>,
    pub root: Word12,
}

impl Xmss {
    fn fold_level(c: &Consts24, level: &[Word12], kp: &KpSeed, ht: u32) -> Vec<Word12> {
        (0..level.len() / 2)
            .map(|j| tree_node(c, &level[2 * j], &level[2 * j + 1], kp, ht, j as u32))
            .collect()
    }

    /// Returns the `h` sibling nodes from leaf `idx` up to the root.
    pub fn auth_path(&self, c: &Consts24, idx: usize) -> Vec<Word12> {
        assert!(idx < (1usize << self.h), "Xmss::auth_path: leaf index >= 2^h (OOB)");
        let mut path = Vec::with_capacity(self.h);
        let mut level = self.leaves.clone();
        let mut i = idx;
        for ht in 0..self.h {
            path.push(level[i ^ 1]);
            level = Self::fold_level(c, &level, &self.kp, ht as u32);
            i >>= 1;
        }
        path
    }
}

/// Builds the full tree of height `h`; cost is 2^h WOTS leaf computations.
pub fn keygen(c: &Consts24, h: usize, sk_seed: Word12, kp: KpSeed) -> Xmss {
    let leaves = leaves_of(c, h, &sk_seed, &kp, false);
    let mut level = leaves.clone();
    for ht in 0..h {
        level = Xmss::fold_level(c, &level, &kp, ht as u32);
    }
    let root = level[0];
    Xmss { h, sk_seed, kp, leaves, root }
}

/// Same result as `keygen`, computing the leaves across all CPUs.
pub fn keygen_parallel(c: &Consts24, h: usize, sk_seed: Word12, kp: KpSeed) -> Xmss {
    let leaves = leaves_of(c, h, &sk_seed, &kp, true);
    let mut level = leaves.clone();
    for ht in 0..h {
        level = Xmss::fold_level(c, &level, &kp, ht as u32);
    }
    let root = level[0];
    Xmss { h, sk_seed, kp, leaves, root }
}

/// Parallel keygen that reports completed leaves via `done` and stops early on `abort`.
pub fn keygen_progress(
    c: &Consts24, h: usize, sk_seed: Word12, kp: KpSeed, done: &AtomicUsize, abort: &AtomicBool,
) -> Xmss {
    let leaves = leaves_progress(c, h, &sk_seed, &kp, done, abort);
    let mut level = leaves.clone();
    for ht in 0..h {
        if abort.load(Ordering::Relaxed) { break; }
        level = Xmss::fold_level(c, &level, &kp, ht as u32);
    }
    let root = level[0];
    Xmss { h, sk_seed, kp, leaves, root }
}

fn leaves_progress(
    c: &Consts24, h: usize, sk_seed: &Word12, kp: &KpSeed, done: &AtomicUsize, abort: &AtomicBool,
) -> Vec<Word12> {
    let n = 1usize << h;
    let mut leaves = vec![ZERO12; n];
    let nthreads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(1).min(n);
    let chunk = n.div_ceil(nthreads);
    std::thread::scope(|s| {
        for (t, slot) in leaves.chunks_mut(chunk).enumerate() {
            let base = t * chunk;
            s.spawn(move || {
                for (j, w) in slot.iter_mut().enumerate() {
                    if abort.load(Ordering::Relaxed) { break; }
                    *w = wots_leaf_pk(c, sk_seed, kp, (base + j) as u32);
                    done.fetch_add(1, Ordering::Relaxed);
                }
            });
        }
    });
    leaves
}

fn leaves_of(c: &Consts24, h: usize, sk_seed: &Word12, kp: &KpSeed, parallel: bool) -> Vec<Word12> {
    let n = 1usize << h;
    if !parallel || n < 1024 {
        return (0..n).map(|l| wots_leaf_pk(c, sk_seed, kp, l as u32)).collect();
    }
    let mut leaves = vec![ZERO12; n];
    let nthreads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(1).min(n);
    let chunk = n.div_ceil(nthreads);
    std::thread::scope(|s| {
        for (t, slot) in leaves.chunks_mut(chunk).enumerate() {
            let base = t * chunk;
            s.spawn(move || {
                for (j, w) in slot.iter_mut().enumerate() {
                    *w = wots_leaf_pk(c, sk_seed, kp, (base + j) as u32);
                }
            });
        }
    });
    leaves
}

fn build_levels(c: &Consts24, h: usize, sk_seed: &Word12, kp: &KpSeed) -> Vec<Vec<Word12>> {
    let mut levels = Vec::with_capacity(h + 1);
    levels.push(leaves_of(c, h, sk_seed, kp, true));
    for ht in 0..h {
        let next = Xmss::fold_level(c, &levels[ht], kp, ht as u32);
        levels.push(next);
    }
    levels
}


/// An internal XMSS signature: leaf index, WOTS sigma, auth path and tree kp.
pub struct Signature {
    pub leaf_index: u32,
    pub sigma: [Word12; wots::CHAINS],
    pub auth: Vec<Word12>,
    pub kp: KpSeed,
}

/// Signs with the given leaf; the caller must never reuse a leaf.
pub fn sign(c: &Consts24, x: &Xmss, leaf_index: u32, digits: &[u32; wots::CHAINS]) -> Signature {
    assert!((leaf_index as u64) < (1u64 << x.h), "xmss::sign: leaf_index >= 2^h");
    let sk = wots_sk(c, &x.sk_seed, leaf_index);
    let wkp = wots_kp_for_leaf(c, &x.kp, leaf_index);
    let sigma: [Word12; wots::CHAINS] =
        core::array::from_fn(|i| wots::chain(c, &sk[i], &wkp, i as u32, 0, digits[i]));
    let auth = x.auth_path(c, leaf_index as usize);
    Signature { leaf_index, sigma, auth, kp: x.kp }
}

// Test oracle only: it re-derives the leaf kp, so a wire-fed path would ignore a tampered kp.
// Consensus code must use `xmss_sig::verify`.
/// Test oracle for the internal signature form; not the consensus verify.
pub fn verify(c: &Consts24, root: &Word12, sig: &Signature, digits: &[u32; wots::CHAINS]) -> bool {
    let wkp = wots_kp_for_leaf(c, &sig.kp, sig.leaf_index);
    let ends: [Word12; wots::CHAINS] = core::array::from_fn(|i| {
        wots::chain(c, &sig.sigma[i], &wkp, i as u32, digits[i], wots::L as u32)
    });
    let mut node = wots::compress_pk(c, &ends, &wkp);
    let mut i = sig.leaf_index as usize;
    for (ht, sib) in sig.auth.iter().enumerate() {
        let pidx = (i >> 1) as u32;
        node = if i & 1 == 0 {
            tree_node(c, &node, sib, &sig.kp, ht as u32, pidx)
        } else {
            tree_node(c, sib, &node, &sig.kp, ht as u32, pidx)
        };
        i >>= 1;
    }
    &node == root
}


struct TreeHashI {
    height: usize,
    next_idx: u64,
    completed: bool,
    stackusage: usize,
    node: Word12,
}

/// BDS signer state: a monotonic leaf cursor plus incremental auth-path machinery.
pub struct Bds {
    pub h: usize,
    pub k: usize,
    c: Consts24,
    sk_seed: Word12,
    kp: KpSeed,
    pub root: Word12,
    pub leaf_idx: u64,
    auth: Vec<Word12>,
    keep: Vec<Word12>,
    treehash: Vec<TreeHashI>,
    retain: Vec<Word12>,
    stack: Vec<(Word12, usize)>,
}

impl Bds {
    /// Initializes the signer at leaf 0; requires 2 <= k <= h and h-k even.
    pub fn new(c: &Consts24, h: usize, k: usize, sk_seed: Word12, kp: KpSeed) -> Bds {
        assert!(k >= 2 && k <= h && (h - k) % 2 == 0, "BDS requires 2<=k<=h and h-k even");
        let levels = build_levels(c, h, &sk_seed, &kp);
        let auth: Vec<Word12> = (0..h).map(|i| levels[i][1]).collect();
        let treehash: Vec<TreeHashI> = (0..(h - k))
            .map(|i| TreeHashI { height: i, next_idx: 0, completed: true, stackusage: 0, node: levels[i][3] })
            .collect();
        let mut retain = vec![ZERO12; (1usize << k) - k - 1];
        for i in (h - k)..h {
            let off = (1usize << (h - 1 - i)) + i - h;
            let count = (1usize << (h - i - 1)).saturating_sub(1);
            for rowidx in 0..count {
                retain[off + rowidx] = levels[i][2 * rowidx + 3];
            }
        }
        Bds {
            h, k, c: c.clone(), sk_seed, kp, root: levels[h][0], leaf_idx: 0,
            auth, keep: vec![ZERO12; h], treehash, retain, stack: Vec::new(),
        }
    }

    /// Returns the authentication path for the current leaf index.
    pub fn current_auth(&self) -> &[Word12] { &self.auth }

    /// Returns the per-address tree randomizer that feeds `tree_tweak`.
    pub fn kp_tree(&self) -> KpSeed { self.kp }

    /// Signs with the current leaf and advances the cursor, so a leaf is never reused.
    pub fn sign(&mut self, digits: &[u32; wots::CHAINS]) -> Signature {
        assert!(self.leaf_idx < (1u64 << self.h), "Bds::sign: address exhausted (all 2^h leaves used)");
        let leaf = self.leaf_idx as u32;
        let sk = wots_sk(&self.c, &self.sk_seed, leaf);
        let sigma: [Word12; wots::CHAINS] =
            core::array::from_fn(|i| {
                let wkp = wots_kp_for_leaf(&self.c, &self.kp, leaf);
                wots::chain(&self.c, &sk[i], &wkp, i as u32, 0, digits[i])
            });
        let sig = Signature { leaf_index: leaf, sigma, auth: self.auth.clone(), kp: self.kp };
        self.advance();
        sig
    }

    /// Moves the auth path from leaf_idx to leaf_idx+1 in O(h) hashes.
    pub fn advance(&mut self) {
        if self.leaf_idx >= (1u64 << self.h) { return; }
        let phi = self.leaf_idx;
        self.leaf_idx += 1;
        if self.leaf_idx >= (1u64 << self.h) { return; }
        self.bds_round(phi);
        self.bds_treehash_update((self.h - self.k) / 2);
    }

    fn bds_round(&mut self, leaf_idx: u64) {
        let (h, k) = (self.h, self.k);
        let mut tau = h;
        for i in 0..h {
            if (leaf_idx >> i) & 1 == 0 { tau = i; break; }
        }
        let (mut buf_l, mut buf_r) = (ZERO12, ZERO12);
        if tau > 0 {
            buf_l = self.auth[tau - 1];
            buf_r = self.keep[(tau - 1) >> 1];
        }
        if (leaf_idx >> (tau + 1)) & 1 == 0 && tau < h - 1 {
            self.keep[tau >> 1] = self.auth[tau];
        }
        if tau == 0 {
            self.auth[0] = wots_leaf_pk(&self.c, &self.sk_seed, &self.kp, leaf_idx as u32);
        } else {
            self.auth[tau] = tree_node(&self.c, &buf_l, &buf_r, &self.kp, (tau - 1) as u32, (leaf_idx >> tau) as u32);
            for i in 0..tau {
                if i < h - k {
                    self.auth[i] = self.treehash[i].node;
                } else {
                    let off = (1usize << (h - 1 - i)) + i - h;
                    let rowidx = (((leaf_idx >> i) - 1) >> 1) as usize;
                    self.auth[i] = self.retain[off + rowidx];
                }
            }
            let lim = tau.min(h - k);
            for i in 0..lim {
                let startidx = leaf_idx + 1 + 3 * (1u64 << i);
                if startidx < (1u64 << h) {
                    debug_assert_eq!(self.treehash[i].stackusage, 0, "resetting a non-idle treehash");
                    self.treehash[i].height = i;
                    self.treehash[i].next_idx = startidx;
                    self.treehash[i].completed = false;
                    self.treehash[i].stackusage = 0;
                }
            }
        }
    }

    fn treehash_minheight_on_stack(&self, ti: usize) -> usize {
        let mut r = self.h;
        for i in 0..self.treehash[ti].stackusage {
            let lvl = self.stack[self.stack.len() - i - 1].1;
            if lvl < r { r = lvl; }
        }
        r
    }

    fn treehash_update(&mut self, ti: usize) {
        let mut node = wots_leaf_pk(&self.c, &self.sk_seed, &self.kp, self.treehash[ti].next_idx as u32);
        let mut nodeheight = 0usize;
        while self.treehash[ti].stackusage > 0 && self.stack.last().unwrap().1 == nodeheight {
            let (left, _) = self.stack.pop().unwrap();
            let parent_index = self.treehash[ti].next_idx >> (nodeheight + 1);
            node = tree_node(&self.c, &left, &node, &self.kp, nodeheight as u32, parent_index as u32);
            nodeheight += 1;
            self.treehash[ti].stackusage -= 1;
        }
        if nodeheight == self.treehash[ti].height {
            self.treehash[ti].node = node;
            self.treehash[ti].completed = true;
        } else {
            self.stack.push((node, nodeheight));
            self.treehash[ti].stackusage += 1;
            self.treehash[ti].next_idx += 1;
        }
    }

    fn bds_treehash_update(&mut self, updates: usize) {
        let (h, k) = (self.h, self.k);
        for _ in 0..updates {
            let mut l_min = h;
            let mut level = h - k;
            for i in 0..(h - k) {
                let low = if self.treehash[i].completed {
                    h
                } else if self.treehash[i].stackusage == 0 {
                    i
                } else {
                    self.treehash_minheight_on_stack(i)
                };
                if low < l_min { level = i; l_min = low; }
            }
            if level == h - k { break; }
            self.treehash_update(level);
        }
    }
}


/// Errors from wallet index management: exhausted range, index regression, invalid range.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WalletError {
    Exhausted,
    IndexRegression { backup_next: u64, observed_next: u64 },
    RangeInvalid,
}

/// A monotonic leaf-index cursor over a reserved sub-range of the 2^h leaf space.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Wallet {
    pub h: usize,
    pub range_start: u64,
    pub range_end: u64,
    pub next: u64,
}

impl Wallet {
    /// Creates a wallet owning the whole 2^h index space.
    pub fn new(h: usize) -> Self {
        Self { h, range_start: 0, range_end: 1u64 << h, next: 0 }
    }

    /// Reserves one of `n_devices` equal contiguous ranges so devices never share an index.
    pub fn reserve_device(h: usize, n_devices: u64, device_id: u64) -> Result<Self, WalletError> {
        let total = 1u64 << h;
        if n_devices == 0 || device_id >= n_devices { return Err(WalletError::RangeInvalid); }
        let span = total / n_devices;
        let start = device_id * span;
        let end = if device_id + 1 == n_devices { total } else { start + span };
        Self::reserve(h, start, end)
    }

    /// Reserves the explicit sub-range `[start, end)`.
    pub fn reserve(h: usize, start: u64, end: u64) -> Result<Self, WalletError> {
        if start >= end || end > (1u64 << h) { return Err(WalletError::RangeInvalid); }
        Ok(Self { h, range_start: start, range_end: end, next: start })
    }

    /// Returns how many indices are still available in this range.
    pub fn remaining(&self) -> u64 { self.range_end.saturating_sub(self.next) }

    /// True once remaining indices fall to the threshold, signalling a rotation.
    pub fn is_low(&self, threshold: u64) -> bool { self.remaining() <= threshold }

    /// Consumes and returns the next unused leaf index, strictly monotonic.
    pub fn next_index(&mut self) -> Result<u64, WalletError> {
        if self.next >= self.range_end { return Err(WalletError::Exhausted); }
        let i = self.next;
        self.next += 1;
        Ok(i)
    }

    /// Restores from a backup; fails with IndexRegression if the backup is behind the chain.
    pub fn restore(
        h: usize,
        start: u64,
        end: u64,
        backup_next: u64,
        observed_next: u64,
    ) -> Result<Self, WalletError> {
        if start >= end || end > (1u64 << h) { return Err(WalletError::RangeInvalid); }
        if backup_next < start || backup_next > end { return Err(WalletError::RangeInvalid); }
        if backup_next < observed_next {
            return Err(WalletError::IndexRegression { backup_next, observed_next });
        }
        Ok(Self { h, range_start: start, range_end: end, next: backup_next })
    }
}

const BDS_MAGIC: [u8; 4] = *b"SPXB";
const BDS_VER: u32 = 1;

#[inline]
fn put_w(out: &mut Vec<u8>, w: &Word12) {
    use p3_field::PrimeField32;
    for limb in w.iter() { out.extend_from_slice(&limb.as_canonical_u32().to_le_bytes()); }
}
#[inline]
fn get_w(b: &[u8], off: &mut usize) -> Option<Word12> {
    let mut w = ZERO12;
    for limb in w.iter_mut() {
        let v = u32::from_le_bytes(b.get(*off..*off + 4)?.try_into().ok()?);
        if v >= 0x7F00_0001 { return None; }
        *limb = F::new(v);
        *off += 4;
    }
    Some(w)
}
#[inline]
fn get_u32(b: &[u8], off: &mut usize) -> Option<u32> {
    let v = u32::from_le_bytes(b.get(*off..*off + 4)?.try_into().ok()?);
    *off += 4;
    Some(v)
}
#[inline]
fn get_u64(b: &[u8], off: &mut usize) -> Option<u64> {
    let v = u64::from_le_bytes(b.get(*off..*off + 8)?.try_into().ok()?);
    *off += 8;
    Some(v)
}

impl Bds {
    /// Serializes the full signer state, including the cursor.
    pub fn save(&self) -> Vec<u8> {
        use p3_field::PrimeField32;
        let mut o = Vec::with_capacity(4096);
        o.extend_from_slice(&BDS_MAGIC);
        o.extend_from_slice(&BDS_VER.to_le_bytes());
        o.extend_from_slice(&(self.h as u32).to_le_bytes());
        o.extend_from_slice(&(self.k as u32).to_le_bytes());
        o.extend_from_slice(&self.leaf_idx.to_le_bytes());
        put_w(&mut o, &self.sk_seed);
        for e in self.kp.iter() { o.extend_from_slice(&e.as_canonical_u32().to_le_bytes()); }
        put_w(&mut o, &self.root);
        for w in &self.auth { put_w(&mut o, w); }
        for w in &self.keep { put_w(&mut o, w); }
        for t in &self.treehash {
            o.extend_from_slice(&(t.height as u32).to_le_bytes());
            o.extend_from_slice(&t.next_idx.to_le_bytes());
            o.push(u8::from(t.completed));
            o.extend_from_slice(&(t.stackusage as u32).to_le_bytes());
            put_w(&mut o, &t.node);
        }
        for w in &self.retain { put_w(&mut o, w); }
        o.extend_from_slice(&(self.stack.len() as u32).to_le_bytes());
        for (w, ht) in &self.stack {
            put_w(&mut o, w);
            o.extend_from_slice(&(*ht as u32).to_le_bytes());
        }
        o
    }

    /// Restores a signer from `save` bytes; None on any deviation.
    pub fn load(c: &Consts24, b: &[u8]) -> Option<Bds> {
        let mut off = 0usize;
        if b.get(..4)? != BDS_MAGIC { return None; }
        off += 4;
        if get_u32(b, &mut off)? != BDS_VER { return None; }
        let h = get_u32(b, &mut off)? as usize;
        let k = get_u32(b, &mut off)? as usize;
        if !(k >= 2 && k <= h && (h - k) % 2 == 0 && h <= 32) { return None; }
        let leaf_idx = get_u64(b, &mut off)?;
        if leaf_idx > (1u64 << h) { return None; }
        let sk_seed = get_w(b, &mut off)?;
        let mut kp: KpSeed = [F::zero(); KP];
        for e in kp.iter_mut() {
            let v = get_u32(b, &mut off)?;
            if v >= 0x7F00_0001 { return None; }
            *e = F::new(v);
        }
        let root = get_w(b, &mut off)?;
        let mut auth = Vec::with_capacity(h);
        for _ in 0..h { auth.push(get_w(b, &mut off)?); }
        let mut keep = Vec::with_capacity(h);
        for _ in 0..h { keep.push(get_w(b, &mut off)?); }
        let mut treehash = Vec::with_capacity(h - k);
        for _ in 0..(h - k) {
            let height = get_u32(b, &mut off)? as usize;
            let next_idx = get_u64(b, &mut off)?;
            let completed = *b.get(off)? != 0;
            off += 1;
            let stackusage = get_u32(b, &mut off)? as usize;
            let node = get_w(b, &mut off)?;
            treehash.push(TreeHashI { height, next_idx, completed, stackusage, node });
        }
        let nret = (1usize << k) - k - 1;
        if nret > (b.len() - off) / 48 { return None; }
        let mut retain = Vec::with_capacity(nret);
        for _ in 0..nret { retain.push(get_w(b, &mut off)?); }
        let slen = get_u32(b, &mut off)? as usize;
        if slen > 2 * h + 2 { return None; }
        if treehash.iter().map(|t| t.stackusage).sum::<usize>() != slen {
            return None;
        }
        let mut stack = Vec::with_capacity(slen);
        for _ in 0..slen {
            let w = get_w(b, &mut off)?;
            let ht = get_u32(b, &mut off)? as usize;
            stack.push((w, ht));
        }
        if off != b.len() { return None; }
        Some(Bds { h, k, c: c.clone(), sk_seed, kp, root, leaf_idx, auth, keep, treehash, retain, stack })
    }
}


#[cfg(test)]
mod dos_load_tests {
    use super::*;

    #[test]
    fn oversize_retain_k_rejected_before_alloc() {
        let c = Consts24::frozen();
        let mut blob = Vec::new();
        blob.extend_from_slice(&BDS_MAGIC);
        blob.extend_from_slice(&BDS_VER.to_le_bytes());
        blob.extend_from_slice(&32u32.to_le_bytes());
        blob.extend_from_slice(&32u32.to_le_bytes());
        blob.resize(16 + 64 * 1024, 0);
        assert!(Bds::load(&c, &blob).is_none(), "oversize-k blob must be rejected pre-allocation, not OOM");
    }
}
