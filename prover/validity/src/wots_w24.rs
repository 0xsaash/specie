//! Width-24 WOTS+ one-time signatures: the signature layer under the XMSS owner tree.
//!
//! Winternitz parameter w=4 (chain length 3), 133 chains (message digits plus checksum), over
//! 12-limb Words and the width-24 Poseidon2 permutation.
//! Each chain step is `perm([x(12) || T(12)])[0..12]` with tweak `T = [DOM, chain, step, kp_seed(5)]`,
//! so every (key, chain, step) position is a distinct hash function. This removes the multi-target
//! advantage an untagged chain gives an attacker. `kp_seed` is a 155-bit per-key randomizer carried
//! in the signature. The public key is the sequential compression of the chain ends, and the
//! domain constants are fixed tags that only need to be distinct and stable.

use p3_field::AbstractField;
use crate::poseidon2::F;
use crate::poseidon2_w24::{hash_two_n12, perm_block, Consts24, Word12, N2, W2, ZERO12};

pub const WW: usize = 4;
pub const L: usize = WW - 1;
pub const CHAINS: usize = 133;
pub const KP: usize = 5;

pub const DOM_CHAIN: u32 = 0x57_4f_43_48;
pub const DOM_PK: u32 = 0x57_4f_50_4b;

pub type KpSeed = [F; KP];

/// Builds the chain-step tweak block `[DOM_CHAIN, chain_i, step_j, kp_seed]`.
pub fn chain_tweak(kp: &KpSeed, chain_i: u32, step_j: u32) -> Word12 {
    let mut t = ZERO12;
    t[0] = F::new(DOM_CHAIN);
    t[1] = F::new(chain_i);
    t[2] = F::new(step_j);
    t[3..3 + KP].copy_from_slice(kp);
    t
}

/// Advances value `x` from position `step_j` to `step_j+1` in chain `chain_i`.
pub fn chain_step(c: &Consts24, x: &Word12, kp: &KpSeed, chain_i: u32, step_j: u32) -> Word12 {
    let t = chain_tweak(kp, chain_i, step_j);
    let mut input = [F::zero(); W2];
    input[..N2].copy_from_slice(x);
    input[N2..].copy_from_slice(&t);
    perm_block(c, &input).1
}

/// Applies the chain steps at positions `from..to` (exclusive) in chain `chain_i`.
pub fn chain(c: &Consts24, x: &Word12, kp: &KpSeed, chain_i: u32, from: u32, to: u32) -> Word12 {
    let mut cur = *x;
    for j in from..to { cur = chain_step(c, &cur, kp, chain_i, j); }
    cur
}

/// Builds the public-key compression tag block `[DOM_PK, kp_seed, zeros]`.
pub fn pk_tag(kp: &KpSeed) -> Word12 {
    let mut tag = ZERO12;
    tag[0] = F::new(DOM_PK);
    tag[1..1 + KP].copy_from_slice(kp);
    tag
}

/// Folds the chain ends sequentially, then binds `kp_seed`, giving the owner key.
pub fn compress_pk(c: &Consts24, ends: &[Word12; CHAINS], kp: &KpSeed) -> Word12 {
    let mut acc = ends[0];
    for e in &ends[1..] { acc = hash_two_n12(c, &acc, e); }
    hash_two_n12(c, &acc, &pk_tag(kp))
}

/// A one-time keypair: chain secrets, chain ends, compressed owner key and `kp_seed`.
pub struct Keypair { pub sk: [Word12; CHAINS], pub ends: [Word12; CHAINS], pub owner: Word12, pub kp: KpSeed }

pub fn keygen(c: &Consts24, sk: [Word12; CHAINS], kp: KpSeed) -> Keypair {
    let ends: [Word12; CHAINS] = core::array::from_fn(|i| chain(c, &sk[i], &kp, i as u32, 0, L as u32));
    let owner = compress_pk(c, &ends, &kp);
    Keypair { sk, ends, owner, kp }
}

/// A signature: one chain value per digit plus the public `kp_seed`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature { pub sigma: [Word12; CHAINS], pub kp: KpSeed }

pub fn sign(c: &Consts24, kpr: &Keypair, digits: &[u32; CHAINS]) -> Signature {
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(c, &kpr.sk[i], &kpr.kp, i as u32, 0, digits[i]));
    Signature { sigma, kp: kpr.kp }
}

/// Recomputes the chain ends from the signature and checks they compress to `owner`.
pub fn verify(c: &Consts24, owner: &Word12, sig: &Signature, digits: &[u32; CHAINS]) -> bool {
    let ends: [Word12; CHAINS] = core::array::from_fn(|i| chain(c, &sig.sigma[i], &sig.kp, i as u32, digits[i], L as u32));
    &compress_pk(c, &ends, &sig.kp) == owner
}

/// Returns the chain end reached from `sigma` at digit `d`, using positions d..L-1.
pub fn endpoint(c: &Consts24, sigma: &Word12, d: u32, kp: &KpSeed, chain_i: u32) -> Word12 {
    chain(c, sigma, kp, chain_i, d, L as u32)
}
