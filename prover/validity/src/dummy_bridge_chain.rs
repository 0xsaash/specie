//! Reference source chain and translator for end-to-end bridge testing.
//! `DummyBridgeChain` behaves like a registered remote chain so the bridge loop (register, lock,
//! burn, release) can be exercised with real proofs. It provides:
//!   1. a self-certifying identity: chain_id folds the release-verifier descriptor, burn contract
//!      and genesis anchor, so a chain cannot later swap its verifier;
//!   2. a fixed anchored head: release requires it to equal the registered anchor (rule:bridgein.1);
//!   3. a burn log of (amount, dest, nullifier) entries;
//!   4. a translator that emits a real STARK over the v1 `BurnAttestAir` burn-attestation envelope.
//! The file also holds shared WOTS fixtures for signature-carrying block tests.

use crate::bridge_verify::{expected_nf, prove_burn, BurnPIs, ReleaseWitness, ENVELOPE_VERSION_V1};
use crate::config::V3Config;
use crate::poseidon2::F;
use crate::poseidon2_w24::{Consts24, Word12, ZERO12};
use crate::registry_w24::Registry;
use crate::tx_wire::RegParams;

/// One recorded burn: amount, destination owner, nullifier and the chain's unique burn id.
#[derive(Clone, Copy, Debug)]
pub struct Burn {
    pub amount: u64,
    pub dest_owner: Word12,
    pub nf: Word12,
    pub burn_id: Word12,
}

/// A minimal real source chain: self-certifying registration, burn log and burn proofs.
pub struct DummyBridgeChain {
    c: Consts24,
    pub burn_contract: Word12,
    pub anchor_genesis: Word12,
    pub release_vk_commit: Word12,
    burns: Vec<Burn>,
}

fn seed_word(seed: u32, tag: u32) -> Word12 {
    core::array::from_fn(|i| {
        F::new(seed.wrapping_mul(0x9E37_79B1).wrapping_add(tag.wrapping_mul(0x85EB_CA77)).wrapping_add(i as u32))
    })
}

impl DummyBridgeChain {
    /// A fresh chain keyed by `seed`; distinct seeds give distinct ids, contracts and anchors.
    pub fn new(c: &Consts24, seed: u32) -> Self {
        Self {
            c: c.clone(),
            burn_contract: seed_word(seed, 0x9),
            anchor_genesis: seed_word(seed, 0xA),
            release_vk_commit: seed_word(0, 0xC),
            burns: Vec::new(),
        }
    }

    /// Sets the registered wrap VK commit, needed to drive the chain through the fold.
    pub fn with_release_vk_commit(mut self, commit: Word12) -> Self {
        self.release_vk_commit = commit;
        self
    }

    /// The registration parameters whose fold is the chain id.
    pub fn reg_params(&self) -> RegParams {
        RegParams {
            burn_contract: self.burn_contract,
            anchor_genesis: self.anchor_genesis,
            recovery_rule: ZERO12,
            release_vk_commit: self.release_vk_commit,
            envelope_version: ENVELOPE_VERSION_V1,
            staleness_window: 100,
        }
    }

    /// The chain's self-certified id.
    pub fn chain_id(&self) -> Word12 {
        self.reg_params().chain_id(&self.c)
    }

    /// Registers the chain in a registry at its chain id with the genesis anchor.
    pub fn register_into(&self, registry: &mut Registry) {
        registry.register(&self.chain_id(), &self.anchor_genesis).expect("register dummy chain");
    }

    /// Registration lookup for the release gate: chain id to (envelope version, burn contract).
    pub fn params_closure(&self) -> impl Fn(&Word12) -> Option<(u32, Word12)> {
        let cid = self.chain_id();
        let bc = self.burn_contract;
        move |x: &Word12| if *x == cid { Some((ENVELOPE_VERSION_V1, bc)) } else { None }
    }

    /// Records a burn with a unique burn id and returns it with its nullifier.
    pub fn burn(&mut self, amount: u64, dest: Word12) -> Burn {
        let burn_id = seed_word(self.burns.len() as u32, 0xB17);
        let nf = expected_nf(&self.c, &self.chain_id(), &burn_id);
        let b = Burn { amount, dest_owner: dest, nf, burn_id };
        self.burns.push(b);
        b
    }

    /// Burn public inputs bound to this chain's id, anchor and contract.
    pub fn burn_pis(&self, b: &Burn) -> BurnPIs {
        BurnPIs {
            remote_chain_id: self.chain_id(),
            anchored_head: self.anchor_genesis,
            burn_contract: self.burn_contract,
            amount: b.amount,
            dest_owner: b.dest_owner,
            nf: b.nf,
            burn_id: b.burn_id,
        }
    }

    /// Full release bundle for a burn, including a real burn-attestation STARK.
    pub fn release_witness(&self, config: &V3Config, b: &Burn) -> ReleaseWitness {
        let pis = self.burn_pis(b);
        let proof = prove_burn(&self.c, config, &pis);
        ReleaseWitness { chain_id: self.chain_id(), amount: b.amount, dest_owner: b.dest_owner, nf: b.nf, pis, proof }
    }
}


/// Random well-formed WOTS digit vector: 128 message digits plus 5 checksum digits.
pub fn valid_digits(r: &mut rand::rngs::SmallRng) -> [u32; crate::wots_w24::CHAINS] {
    use crate::wots_w24::{CHAINS, L};
    use rand::RngExt;
    let mut d = [0u32; CHAINS];
    for i in 0..128 {
        d[i] = r.random::<u32>() % 4;
    }
    let sum: u64 = (0..128).map(|i| d[i] as u64).sum();
    let cs = 128u64 * (L as u64) - sum;
    for j in 0..5 {
        d[128 + j] = ((cs / 4u64.pow(j as u32)) % 4) as u32;
    }
    d
}

/// The coin owner for a fixture WOTS key: chain endpoints folded to a leaf, then to the XMSS root.
pub fn ends_digest(
    c: &Consts24,
    sigma: &[Word12; crate::wots_w24::CHAINS],
    digits: &[u32; crate::wots_w24::CHAINS],
    kp: &crate::wots_w24::KpSeed,
) -> Word12 {
    use crate::poseidon2_w24::hash_two_n12;
    use crate::wots_w24::{endpoint, pk_tag, CHAINS};
    use p3_field::AbstractField;
    let mut acc = ZERO12;
    for r in 0..CHAINS {
        let e = endpoint(c, &sigma[r], digits[r], kp, r as u32);
        acc = if r == 0 { e } else { hash_two_n12(c, &acc, &e) };
    }
    let leaf = hash_two_n12(c, &acc, &pk_tag(kp));
    crate::air::block_wots24::xmss_root_from_leaf(
        c, &leaf, 0, &[F::zero(); 4], &vec![ZERO12; crate::xmss_w24::H],
    )
}
