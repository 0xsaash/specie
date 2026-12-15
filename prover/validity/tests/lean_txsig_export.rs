//! Exports a really-signed authorization over the reference transaction's own digest.
//! The Lean model needs a signature over the digest of the transaction the instance is about, with
//! the input's owner equal to the XMSS root the signature verifies at.
//! Output: formal/kat/txsig_vectors.json.
//! The owner is the XMSS root and the digest folds the owner, which looks circular. It is not: the
//! one-time secret does not depend on the message, so the root is computed from key material alone,
//! before any transaction exists. Order: key material, root, owner, transaction, digest, signature.
//! The test asserts this by recomputing the root from the finished signature.

use p3_field::{AbstractField, PrimeField32};
use specie_prover::air::block_wots24::xmss_root_from_leaf;
use specie_prover::digest_w24;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::wots_w24::{self, CHAINS};
use specie_prover::xmss_w24::{self, H};
use specie_prover::{tx_wire, xmss_sig};

struct Sm(u64);
impl Sm {
    fn u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ (z >> 31)) as u32
    }
    fn word(&mut self) -> Word12 {
        core::array::from_fn(|_| F::new(self.u32() % 2_130_706_433))
    }
}

fn word_of(a: u32) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::new(a);
    w
}
fn limbs(x: &Word12) -> Vec<u32> {
    x.iter().map(|l| l.as_canonical_u32()).collect()
}
fn js(v: &[u32]) -> String {
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
}
fn jwords(xs: &[Word12]) -> String {
    xs.iter().map(|x| format!("[{}]", js(&limbs(x)))).collect::<Vec<_>>().join(",\n    ")
}

const IN_AMOUNT: u64 = 50_000;
const SIGNING_HEIGHT: u64 = 0;
const OUT0_AMOUNT: u64 = 21_000;
const OUT1_AMOUNT: u64 = 28_978;
const IN_SLOT: u32 = 7;
const OUT0_SLOT: u32 = 11;
const OUT1_SLOT: u32 = 12;
const FEE_MAX_SPEND: u64 = 22;
const FEE_MAX_LOCK: u64 = 22;
const FEE_MAX_REG: u64 = 442;
const EXPIRY: u64 = 100;
const IN_SALT: u32 = 21;
const OUT0_OWNER: u32 = 12;
const OUT0_SALT: u32 = 22;
const OUT1_OWNER: u32 = 13;
const OUT1_SALT: u32 = 23;

fn root_of(c: &Consts24, sk_seed: &Word12, kp_tree: &xmss_w24::KpSeed, leaf_index: u32,
           auth: &[Word12]) -> (Word12, Word12) {
    let wkp = xmss_w24::wots_kp_for_leaf(c, kp_tree, leaf_index);
    let sk = xmss_w24::wots_sk(c, sk_seed, leaf_index);
    let ends: [Word12; CHAINS] =
        core::array::from_fn(|i| wots_w24::chain(c, &sk[i], &wkp, i as u32, 0, wots_w24::L as u32));
    let leaf = wots_w24::compress_pk(c, &ends, &wkp);
    (leaf, xmss_root_from_leaf(c, &leaf, leaf_index, kp_tree, auth))
}

fn block(c: &Consts24, name: &str, tx: &tx_wire::WireTx, sk_seed: &Word12,
         kp_tree: &xmss_w24::KpSeed, leaf_index: u32, auth: &[Word12]) -> String {
    let (leaf, root) = root_of(c, sk_seed, kp_tree, leaf_index, auth);
    assert_eq!(tx.inputs[0].owner, root, "{name}: the input's owner must BE the XMSS root");
    let seed = tx_wire::dig(c, tx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(SIGNING_HEIGHT)).unwrap_or_else(|_| panic!("{name}: dig failed"));
    let sig = xmss_sig::sign(c, sk_seed, kp_tree, leaf_index, &seed, auth);

    let leaf_back = xmss_sig::leaf_of(c, &seed, &sig);
    assert_eq!(leaf_back, leaf, "{name}: the leaf is NOT message-independent");
    assert_eq!(xmss_root_from_leaf(c, &leaf_back, leaf_index, kp_tree, auth), root,
               "{name}: the root from the finished signature differs from the owner");
    assert!(xmss_sig::verify(c, &root, &seed, &sig), "{name}: must verify under production");
    let mut tx2 = tx.clone();
    tx2.inputs[0].owner = word_of(1);
    let seed2 = tx_wire::dig(c, &tx2, specie_prover::signing_domain::Network::Mainnet.domain_limbs(SIGNING_HEIGHT)).unwrap();
    assert_ne!(seed2, seed, "{name}: dig does not depend on the input's owner");
    assert!(!xmss_sig::verify(c, &root, &seed2, &sig), "{name}: must not verify at another digest");

    let digits = digest_w24::message_digits(c, &seed);
    let words = digest_w24::expand_seed_to_message(c, &seed);
    format!(
        "  \"{}\": {{\n    \"owner_root\": [{}],\n    \"seed\": [{}],\n    \"leaf\": [{}],\n\
    \"leaf_index\": {},\n    \"kp\": [{}],\n    \"kp_tree\": [{}],\n\
    \"digits\": [{}],\n    \"expansion_words\": [{}],\n\
    \"sigma\": [\n      {}\n    ],\n    \"auth\": [\n      {}\n    ],\n    \"verify\": true\n  }}",
        name,
        js(&limbs(&root)), js(&limbs(&seed)), js(&limbs(&leaf)), leaf_index,
        js(&sig.wots.kp.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        js(&sig.kp_tree.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        js(&digits),
        js(&words.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        jwords(&sig.wots.sigma), jwords(&sig.auth),
    )
}

const LOCK_A: u64 = 28_978;
const LOCK_CHAIN: u32 = 31;
const LOCK_TOKEN: u32 = 7;
const LOCK_DEST: u32 = 32;
const LOCK_NONCE: u32 = 33;
const REG_IN: u64 = 1_100_000;
const REG_OUT: u64 = REG_IN - specie_prover::bridge_register::REGISTRATION_FEE - 442;
const REG_IN_SLOT: u32 = 8;
const REG_OUT_SLOT: u32 = 13;
const REG_IN_SALT: u32 = 61;
const REG_OUT_OWNER: u32 = 62;
const REG_OUT_SALT: u32 = 63;
const REG_ENVELOPE: u32 = 47;

#[test]
fn export_reference_tx_authorization() {
    let c = Consts24::frozen();
    let mut r = Sm(0x5EED_1234_ABCD_0001);
    let sk_seed: Word12 = r.word();
    let kp_tree: xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32() % 2_130_706_433));

    let spend_idx: u32 = 4_242;
    let lock_idx: u32 = 4_243;
    let reg_idx: u32 = 4_244;
    for ix in [spend_idx, lock_idx, reg_idx] {
        assert!((ix as u64) < (1u64 << H), "leaf_index must be < 2^H");
    }
    let spend_auth: Vec<Word12> = (0..H).map(|_| r.word()).collect();
    let lock_auth: Vec<Word12> = (0..H).map(|_| r.word()).collect();
    let reg_auth: Vec<Word12> = (0..H).map(|_| r.word()).collect();

    let (_, spend_root) = root_of(&c, &sk_seed, &kp_tree, spend_idx, &spend_auth);
    let (_, lock_root) = root_of(&c, &sk_seed, &kp_tree, lock_idx, &lock_auth);
    let (_, reg_root) = root_of(&c, &sk_seed, &kp_tree, reg_idx, &reg_auth);
    assert_ne!(spend_root, lock_root, "distinct leaves must give distinct owners here");
    assert_ne!(lock_root, reg_root, "distinct leaves must give distinct owners here");

    let out0 = tx_wire::WireOutput {
        amount: OUT0_AMOUNT, owner: word_of(OUT0_OWNER), salt: word_of(OUT0_SALT), idx: OUT0_SLOT };
    let out1 = tx_wire::WireOutput {
        amount: OUT1_AMOUNT, owner: word_of(OUT1_OWNER), salt: word_of(OUT1_SALT), idx: OUT1_SLOT };

    let tx_spend = tx_wire::WireTx {
        version: 1, fee_max: FEE_MAX_SPEND, expiry_height: EXPIRY,
        inputs: vec![tx_wire::WireInput {
            amount: IN_AMOUNT, owner: spend_root, salt: word_of(IN_SALT), idx: IN_SLOT, sig: Vec::new() }],
        outputs: vec![out0.clone(), out1.clone()],
        lock: None, reg_params: None };

    let tx_lock = tx_wire::WireTx {
        version: 2, fee_max: FEE_MAX_LOCK, expiry_height: EXPIRY,
        inputs: vec![tx_wire::WireInput {
            amount: IN_AMOUNT, owner: lock_root, salt: word_of(IN_SALT), idx: IN_SLOT, sig: Vec::new() }],
        outputs: vec![out0.clone()],
        lock: Some(tx_wire::LockFields {
            chain_id: word_of(LOCK_CHAIN), a_lock: LOCK_A, mint_selector: LOCK_TOKEN,
            dest: word_of(LOCK_DEST), nonce: word_of(LOCK_NONCE) }),
        reg_params: None };

    let reg_params = tx_wire::RegParams {
        burn_contract: word_of(43),
        anchor_genesis: word_of(44), recovery_rule: word_of(45), release_vk_commit: word_of(46),
        envelope_version: REG_ENVELOPE, staleness_window: 0 };
    let tx_reg = tx_wire::WireTx {
        version: 3, fee_max: FEE_MAX_REG, expiry_height: EXPIRY,
        inputs: vec![tx_wire::WireInput {
            amount: REG_IN, owner: reg_root, salt: word_of(REG_IN_SALT), idx: REG_IN_SLOT,
            sig: Vec::new() }],
        outputs: vec![tx_wire::WireOutput {
            amount: REG_OUT, owner: word_of(REG_OUT_OWNER), salt: word_of(REG_OUT_SALT),
            idx: REG_OUT_SLOT }],
        lock: None, reg_params: Some(reg_params.clone()) };

    let mint_c = tx_lock.lock.as_ref().unwrap().mint_commitment(&c);
    let chain_id = reg_params.chain_id(&c);

    let b_spend = block(&c, "spend", &tx_spend, &sk_seed, &kp_tree, spend_idx, &spend_auth);
    let b_lock = block(&c, "lock", &tx_lock, &sk_seed, &kp_tree, lock_idx, &lock_auth);
    let b_reg = block(&c, "register", &tx_reg, &sk_seed, &kp_tree, reg_idx, &reg_auth);

    let out = format!(
        "{{\n  \"_comment\": \"PRODUCTION's really-signed authorizations over the RefChain reference \
transactions' own dig(tx) — a v1 SPEND, a v2 BRIDGE_LOCK and a v3 BRIDGE_REGISTER. Each input's owner IS \
the XMSS root its signature verifies at; the root is derived from key material BEFORE the transaction \
exists (xmss_sig::sign's one-time secret is message-independent). THREE LEAVES, because WOTS is one-time: \
one coin cannot authorize three spends, so the three transactions have three owners. Written by \
prover/validity/tests/lean_txsig_export.rs.\",\n\
  \"signing\": {{ \"network\": \"Mainnet\", \"network_id\": {}, \"height\": {}, \"domain_limbs\": [{}] }},\n\
  \"derived\": {{ \"mint_commitment\": [{}], \"chain_id\": [{}], \"envelope_version\": {} }},\n\
{},\n{},\n{}\n}}\n",
        specie_prover::signing_domain::Network::Mainnet as u32,
        SIGNING_HEIGHT,
        js(&specie_prover::signing_domain::Network::Mainnet
            .domain_limbs(SIGNING_HEIGHT).iter().map(|x| *x as u32).collect::<Vec<_>>()),
        js(&limbs(&mint_c)), js(&limbs(&chain_id)), REG_ENVELOPE, b_spend, b_lock, b_reg);
    let dest = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/txsig_vectors.json");
    std::fs::write(dest, out).expect("write txsig_vectors.json");
    eprintln!("wrote formal/kat/txsig_vectors.json (spend + lock + register, three leaves)");
}
