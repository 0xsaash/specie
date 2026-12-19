//! Batched sequential bridge-block AIR: up to 32 ordered ops (lock, release, register,
//! and trailing NOP) and 4 release batches in one fixed-shape Plonky3 STARK
//! (2048 rows, no preprocessed columns, max constraint degree 3).
//! Registry, nullifier, and bridge-digest roots thread R_i -> R_{i+1} so a block may
//! mix register, locks, and releases on the same chain. Inserts enforce indexed-Merkle
//! order, empty destination, and a non-empty predecessor at `alloc_idx - 1`.
//! LOCK credits and RELEASE debits a 4x16-bit balance (final carry 0); RELEASE caps
//! gross at MAX_RELEASE_AMOUNT. chain_id is a 5-word DOM_CHAIN_ID fold; LOCK binds
//! mint_commitment to that chain. Each release folds into one of four batch slots.
//! Public inputs: 72 core roots plus 4 batch summaries of stride 62, then the
//! two network limbs and two height limbs (324 total). The batch seed folds the
//! signing-domain pair active at the row height, derived by the same fork-table
//! fragment the transaction AIR uses.

use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::{AbstractField, Field, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;

use crate::air::chain_id_fold24::NW as CID_NW;
use crate::bridge_register::DOM_CHAIN_ID;
use crate::air::block_tx24::{fork_pair_table, FD_PAIRS, FD_SLACK_BITS};
use crate::bridge_verify::{batch_seed, DOM_BURN_BATCH, ENVELOPE_VERSION_V1};
use crate::hash::{DOM_BRIDGE_MINT, DOM_BRIDGE_SALT};
use crate::nullifier_w24::{leaf_hash_12 as null_leaf_hash_12, nf_key_12, DOM_NULLIFIER};
use crate::poseidon2::F;
use crate::poseidon2_w24::{
    emit_perm, hash_two_n12, pend_out, perm_block, Consts24, Word12, N2, PB2, W2, ZERO12,
};
use crate::registry_w24::{
    leaf_hash as reg_leaf_hash, Entry as RegEntry, DEPTH, DOM_REGISTRY, MAX_BRIDGE_PROOFS,
    MAX_RELEASE_BATCHES,
};
use crate::state_machine::MAX_RELEASE_AMOUNT;

/// Maximum bridge operations per block (K = 32).
pub const MAX_OPS: usize = MAX_BRIDGE_PROOFS as usize;
/// Maximum independent Pi_meta release batches per block (M = 4).
pub const MAX_BATCHES: usize = MAX_RELEASE_BATCHES as usize;
/// Rows per bridge-op segment (power of two, covering the pipe and two Merkle rails).
pub const SEG_ROWS: usize = 64;
/// Fixed trace height (32 * 64 = 2048 = 2^11).
pub const TOTAL_ROWS: usize = MAX_OPS * SEG_ROWS;

const _: () = assert!(MAX_OPS == 32);
const _: () = assert!(MAX_BATCHES == 4);
const _: () = assert!(DEPTH == 30);
const _: () = assert!(TOTAL_ROWS.is_power_of_two());


pub const PI_REG_IN: usize = 0;
pub const PI_NULL_IN: usize = PI_REG_IN + N2;
pub const PI_BD_IN: usize = PI_NULL_IN + N2;
pub const PI_REG_OUT: usize = PI_BD_IN + N2;
pub const PI_NULL_OUT: usize = PI_REG_OUT + N2;
pub const PI_BD_OUT: usize = PI_NULL_OUT + N2;
pub const PI_CORE_COUNT: usize = PI_BD_OUT + N2;

pub const PI_BATCH_BASE: usize = PI_CORE_COUNT;
pub const BATCH_OFF_ACTIVE: usize = 0;
pub const BATCH_OFF_CHAIN_ID: usize = 1;
pub const BATCH_OFF_ANCHOR: usize = BATCH_OFF_CHAIN_ID + N2;
pub const BATCH_OFF_BURN_CONTRACT: usize = BATCH_OFF_ANCHOR + N2;
pub const BATCH_OFF_VK_COMMIT: usize = BATCH_OFF_BURN_CONTRACT + N2;
pub const BATCH_OFF_DIGEST: usize = BATCH_OFF_VK_COMMIT + N2;
pub const BATCH_OFF_COUNT: usize = BATCH_OFF_DIGEST + N2;
pub const BATCH_PI_STRIDE: usize = BATCH_OFF_COUNT + 1;
pub const PI_NETWORK: usize = PI_BATCH_BASE + MAX_BATCHES * BATCH_PI_STRIDE;
pub const PI_HEIGHT: usize = PI_NETWORK + 2;
pub const NUM_PIS: usize = PI_HEIGHT + 2;

#[inline]
pub const fn pi_batch_off(m: usize) -> usize {
    PI_BATCH_BASE + m * BATCH_PI_STRIDE
}


const RSEL: usize = 0;

const S_LOCK: usize = RSEL + SEG_ROWS;
const S_REL: usize = S_LOCK + 1;
const S_REG: usize = S_REL + 1;
const S_NOP: usize = S_REG + 1;
const BSEL: usize = S_NOP + 1;

const REG_IN: usize = BSEL + MAX_BATCHES;
const REG_OUT: usize = REG_IN + N2;
const NULL_IN: usize = REG_OUT + N2;
const NULL_OUT: usize = NULL_IN + N2;
const BD_IN: usize = NULL_OUT + N2;
const BACC: usize = BD_IN + N2;
const BCNT: usize = BACC + MAX_BATCHES * N2;

const TXI: usize = BCNT + MAX_BATCHES;
const SLOT_LO: usize = TXI + 1;
const SLOT_HI: usize = SLOT_LO + 1;
const AMT_LO: usize = SLOT_HI + 1;
const AMT_HI: usize = AMT_LO + 1;
const MINT_SEL: usize = AMT_HI + 1;
const NET_LO: usize = MINT_SEL + 1;
const NET_HI: usize = NET_LO + 1;
const ALLOC_IDX: usize = NET_HI + 1;
const REG_NEXT_IDX: usize = ALLOC_IDX + 1;
const NULL_NEXT_IDX: usize = REG_NEXT_IDX + 1;
const MONO_LO: usize = NULL_NEXT_IDX + 1;
const MONO_HI: usize = MONO_LO + 1;
const BAL_OLD: usize = MONO_HI + 1;
const BAL_NEW: usize = BAL_OLD + 4;

const CHAIN_ID: usize = BAL_NEW + 4;
const ANCHOR: usize = CHAIN_ID + N2;
const REG_NEXT_VAL: usize = ANCHOR + N2;
const LOW_KEY: usize = REG_NEXT_VAL + N2;
const NULL_NEXT_VAL: usize = LOW_KEY + N2;
const DEST: usize = NULL_NEXT_VAL + N2;
const AUX_WORD: usize = DEST + N2;
const W_PARAM: usize = AUX_WORD + N2;
const MID_ROOT: usize = W_PARAM + CID_NW * N2;
const PREV_LEAF: usize = MID_ROOT + N2;

const H_REG_OLD: usize = PREV_LEAF + N2;
const H_REG_NEW: usize = H_REG_OLD + N2;
const H_APP_LEAF: usize = H_REG_NEW + N2;
const H_NLO_OLD: usize = H_APP_LEAF + N2;
const H_NLO_NEW: usize = H_NLO_OLD + N2;
const H_NKEY: usize = H_NLO_NEW + N2;

const P_TMP1: usize = H_NKEY + N2;
const P_TMP2: usize = P_TMP1 + N2;
const P_TMP3: usize = P_TMP2 + N2;

const HP_IN: usize = P_TMP3 + N2;
const HP_PERM: usize = HP_IN + W2;

const MA_BIT: usize = HP_PERM + PB2;
const MA_ONODE: usize = MA_BIT + 1;
const MA_NNODE: usize = MA_ONODE + N2;
const MA_SIB: usize = MA_NNODE + N2;
const MA_OIN: usize = MA_SIB + N2;
const MA_NIN: usize = MA_OIN + W2;
const MA_OPERM: usize = MA_NIN + W2;
const MA_NPERM: usize = MA_OPERM + PB2;
const MA_IDX: usize = MA_NPERM + PB2;
const MA_POW: usize = MA_IDX + 1;

const MB_BIT: usize = MA_POW + 1;
const MB_ONODE: usize = MB_BIT + 1;
const MB_NNODE: usize = MB_ONODE + N2;
const MB_SIB: usize = MB_NNODE + N2;
const MB_OIN: usize = MB_SIB + N2;
const MB_NIN: usize = MB_OIN + W2;
const MB_OPERM: usize = MB_NIN + W2;
const MB_NPERM: usize = MB_OPERM + PB2;
const MB_IDX: usize = MB_NPERM + PB2;
const MB_POW: usize = MB_IDX + 1;

const LB: usize = 31;
const HIGH_MAX: u32 = 0x7f;
const SH_A: usize = MB_POW + 1;
const SH_B: usize = SH_A + N2;
const CA_BITS: usize = SH_B + N2;
const CB_BITS: usize = CA_BITS + LB;
const CD_BITS: usize = CB_BITS + LB;
const C_MAXA: usize = CD_BITS + LB;
const C_INVA: usize = C_MAXA + 1;
const C_MAXB: usize = C_INVA + 1;
const C_INVB: usize = C_MAXB + 1;
const C_LT: usize = C_INVB + 1;
const C_BORROW: usize = C_LT + 1;
const C_EQ: usize = C_BORROW + 1;
const C_INVAB: usize = C_EQ + 1;
const C_DEC: usize = C_INVAB + 1;
const C_RES: usize = C_DEC + 1;
const C_DEC_NEXT: usize = C_RES + 1;
const C_RES_NEXT: usize = C_DEC_NEXT + 1;
const C_BZ: usize = C_RES_NEXT + 1;
const C_BINV: usize = C_BZ + 1;
const C_BALLZ: usize = C_BINV + 1;
const C_BALLZ_NEXT: usize = C_BALLZ + 1;
const C_WIN2_OK: usize = C_BALLZ_NEXT + 1;

const BW_C_IN: usize = C_WIN2_OK + 1;
const BW_C_OUT: usize = BW_C_IN + 1;
const BW_CC_IN: usize = BW_C_OUT + 1;
const BW_CC_OUT: usize = BW_CC_IN + 1;

pub const CHAIN_ID_INV: usize = BW_CC_OUT + 1;
const FD_SEL: usize = CHAIN_ID_INV + N2;
const FD_E: usize = FD_SEL + FD_PAIRS;
const FD_EB: usize = FD_E + 1;
const FD_G: usize = FD_EB + FD_SLACK_BITS;
const FD_GB: usize = FD_G + 1;
const FD_D: usize = FD_GB + FD_SLACK_BITS;
const FD_DB: usize = FD_D + 2;
const FD_HB: usize = FD_DB + 32;

// Release-slot partition weld (spec def:release, proof partition): BDIFF0/BDIFF1 encode
// the slot step to the next release segment as bd0 + 2*bd1, and CNT_INV+m carries
// the inverse of batch slot m's release count for the active-slot check.
const BDIFF0: usize = FD_HB + FD_SLACK_BITS;
const BDIFF1: usize = BDIFF0 + 1;
const CNT_INV: usize = BDIFF1 + 1;
pub const WIDTH: usize = CNT_INV + MAX_BATCHES;


/// Witness for a single BRIDGE_LOCK (op 3) operation.
#[derive(Clone, Debug)]
pub struct BridgeLockWitness {
    pub tx_index: u32,
    pub a_lock: u64,
    pub mint_selector: u32,
    pub dest: Word12,
    pub nonce: Word12,
    pub entry_old: RegEntry,
    pub entry_new: RegEntry,
    pub reg_sibs: Vec<Word12>,
    pub reg_bits: Vec<bool>,
}

/// Witness for a single BRIDGE_REGISTER (op 5) operation.
#[derive(Clone, Debug)]
pub struct BridgeRegisterWitness {
    pub tx_index: u32,
    pub param_words: [Word12; CID_NW],
    pub low_old: RegEntry,
    pub low_sibs: Vec<Word12>,
    pub low_bits: Vec<bool>,
    pub alloc_idx: u32,
    pub app_sibs: Vec<Word12>,
    pub app_bits: Vec<bool>,
    pub prev_leaf: Word12,
    pub prev_sibs: Vec<Word12>,
}

/// Witness for a single BRIDGE_RELEASE (op 4) operation.
#[derive(Clone, Debug)]
pub struct BridgeReleaseWitness {
    pub tx_index: u32,
    pub coin_slot: u32,
    pub gross_amount: u64,
    pub net_amount: u64,
    pub dest: Word12,
    pub nf: Word12,
    pub batch_slot: usize,
    pub param_words: [Word12; CID_NW],
    pub reg_old: RegEntry,
    pub reg_new: RegEntry,
    pub reg_sibs: Vec<Word12>,
    pub reg_bits: Vec<bool>,
    pub null_low_v: Word12,
    pub null_low_next_val: Word12,
    pub null_low_next_idx: u32,
    pub null_low_sibs: Vec<Word12>,
    pub null_low_bits: Vec<bool>,
    pub null_alloc_idx: u32,
    pub null_app_sibs: Vec<Word12>,
    pub null_app_bits: Vec<bool>,
    pub null_prev_leaf: Word12,
    pub null_prev_sibs: Vec<Word12>,
}

/// One sequential bridge operation in canonical block order.
#[derive(Clone, Debug)]
pub enum BridgeOpWitness {
    Lock(BridgeLockWitness),
    Register(BridgeRegisterWitness),
    Release(BridgeReleaseWitness),
}

/// Batch metadata exposed as public inputs of BridgeBlock24Air for one slot m in 0..4.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchSummary {
    pub active: bool,
    pub chain_id: Word12,
    pub anchor: Word12,
    pub burn_contract: Word12,
    pub vk_commit: Word12,
    pub digest: Word12,
    pub count: u32,
}

impl Default for BatchSummary {
    fn default() -> Self {
        let mut d = ZERO12;
        d[0] = F::new(DOM_BURN_BATCH);
        Self {
            active: false,
            chain_id: ZERO12,
            anchor: ZERO12,
            burn_contract: ZERO12,
            vk_commit: ZERO12,
            digest: d,
            count: 0,
        }
    }
}

/// Full witness input to build a BridgeBlock24Air trace and its 324 public inputs.
#[derive(Clone, Debug)]
pub struct BridgeBlockWitness {
    pub height: u64,
    pub reg_in: Word12,
    pub null_in: Word12,
    pub bd_in: Word12,
    pub ops: Vec<BridgeOpWitness>,
}

/// Decoded 324 public inputs of BridgeBlock24Air.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeBlockPIs {
    pub reg_in: Word12,
    pub null_in: Word12,
    pub bd_in: Word12,
    pub reg_out: Word12,
    pub null_out: Word12,
    pub bd_out: Word12,
    pub batches: [BatchSummary; MAX_BATCHES],
    pub network: [F; 2],
    pub height: [F; 2],
}

impl BridgeBlockPIs {
    pub fn to_vec(&self) -> Vec<F> {
        let mut v = Vec::with_capacity(NUM_PIS);
        v.extend_from_slice(&self.reg_in);
        v.extend_from_slice(&self.null_in);
        v.extend_from_slice(&self.bd_in);
        v.extend_from_slice(&self.reg_out);
        v.extend_from_slice(&self.null_out);
        v.extend_from_slice(&self.bd_out);
        for b in &self.batches {
            v.push(F::from_bool(b.active));
            v.extend_from_slice(&b.chain_id);
            v.extend_from_slice(&b.anchor);
            v.extend_from_slice(&b.burn_contract);
            v.extend_from_slice(&b.vk_commit);
            v.extend_from_slice(&b.digest);
            v.push(F::new(b.count));
        }
        v.extend_from_slice(&self.network);
        v.extend_from_slice(&self.height);
        debug_assert_eq!(v.len(), NUM_PIS);
        v
    }
}


#[inline]
fn order_w2(node: &Word12, sib: &Word12, bit: bool) -> [F; W2] {
    let mut s = [F::zero(); W2];
    let (l, r) = if bit { (sib, node) } else { (node, sib) };
    s[..N2].copy_from_slice(l);
    s[N2..].copy_from_slice(r);
    s
}

#[inline]
fn fold_merkle_root(c: &Consts24, leaf: &Word12, sibs: &[Word12], bits: &[bool]) -> Word12 {
    assert_eq!(sibs.len(), DEPTH);
    assert_eq!(bits.len(), DEPTH);
    let mut cur = *leaf;
    for l in 0..DEPTH {
        cur = perm_block(c, &order_w2(&cur, &sibs[l], bits[l])).1;
    }
    cur
}

#[inline]
fn u64_to_u16_limbs<const K: usize>(v: u64) -> [u32; K] {
    core::array::from_fn(|i| ((v >> (16 * i)) & 0xFFFF) as u32)
}

#[inline]
fn fill_bits(dst: &mut [F], base: usize, val: u32, nbits: usize) {
    for j in 0..nbits {
        dst[base + j] = F::from_bool(((val >> j) & 1) == 1);
    }
}

#[cfg(feature = "test-fixtures")]
thread_local! {
    static FORGE_RELEASE_SLOTS: core::cell::RefCell<Option<Vec<u32>>> =
        const { core::cell::RefCell::new(None) };
}
/// Overrides the recorded batch slot of the release at segment index `seg`; returns the previous value.
#[cfg(feature = "test-fixtures")]
pub fn set_forge_release_slots_for_test(s: Option<Vec<u32>>) -> Option<Vec<u32>> {
    FORGE_RELEASE_SLOTS.with(|c| c.replace(s))
}
#[cfg(feature = "test-fixtures")]
fn forging_release_slots() -> bool {
    FORGE_RELEASE_SLOTS.with(|c| c.borrow().is_some())
}
#[cfg(not(feature = "test-fixtures"))]
fn forging_release_slots() -> bool {
    false
}
/// The recorded batch slot of the release at segment `seg` (honest witness or forged override).
#[cfg(feature = "test-fixtures")]
fn release_slot(seg: usize, rel: &BridgeReleaseWitness) -> u32 {
    FORGE_RELEASE_SLOTS.with(|c| {
        c.borrow()
            .as_ref()
            .and_then(|v| v.get(seg).copied())
            .unwrap_or(rel.batch_slot as u32)
    })
}
#[cfg(not(feature = "test-fixtures"))]
fn release_slot(_seg: usize, rel: &BridgeReleaseWitness) -> u32 {
    rel.batch_slot as u32
}

/// Builds the fixed 2048 x WIDTH trace and 324 public inputs for 0..=32 bridge ops.
pub fn build_trace_and_pis(c: &Consts24, w: &BridgeBlockWitness) -> (RowMajorMatrix<F>, BridgeBlockPIs) {
    assert!(
        w.ops.len() <= MAX_OPS,
        "bridge op count {} exceeds MAX_OPS={MAX_OPS}",
        w.ops.len()
    );

    let mut batches: [BatchSummary; MAX_BATCHES] = core::array::from_fn(|_| BatchSummary::default());
    for (seg, op) in w.ops.iter().enumerate() {
        if let BridgeOpWitness::Release(rel) = op {
            let slot = release_slot(seg, rel) as usize;
            assert!(slot < MAX_BATCHES, "batch slot {} out of range", slot);
            let bs = &mut batches[slot];
            let cid = crate::bridge_register::chain_id_12(c, &rel.param_words);
            if !bs.active {
                bs.active = true;
                bs.chain_id = cid;
                bs.anchor = rel.reg_old.anchor_state;
                bs.burn_contract = rel.param_words[crate::tx_wire::pw::BURN_CONTRACT];
                bs.vk_commit = rel.param_words[crate::tx_wire::pw::RELEASE_VK_COMMIT];
            }
            bs.count += 1;
        }
    }
    let domain = crate::signing_domain::trace_signing_domain();
    for bs in &mut batches {
        bs.digest = batch_seed(bs.count, domain);
    }
    let cnt_inv: [F; MAX_BATCHES] = core::array::from_fn(|m| {
        if batches[m].active {
            assert!(
                batches[m].count >= 1,
                "an occupied batch slot must carry at least one release (#release-batch-atomicity)"
            );
            F::new(batches[m].count).inverse()
        } else {
            F::zero()
        }
    });

    let mut cur_reg = w.reg_in;
    let mut cur_null = w.null_in;
    let mut cur_bd = w.bd_in;
    let mut cur_bacc: [Word12; MAX_BATCHES] = core::array::from_fn(|m| batches[m].digest);
    let mut cur_bcnt: [u32; MAX_BATCHES] = [0; MAX_BATCHES];

    let mut values = vec![F::zero(); TOTAL_ROWS * WIDTH];

    for seg in 0..MAX_OPS {
        let op_opt = w.ops.get(seg);

        let mut s_lock = false;
        let mut s_rel = false;
        let mut s_reg = false;
        let mut s_nop = false;
        let mut bsel = [false; MAX_BATCHES];

        let mut txi = 0u32;
        let mut slot_lo = 0u32;
        let mut slot_hi = 0u32;
        let mut amt_lo = 0u32;
        let mut amt_hi = 0u32;
        let mut mint_sel = 0u32;
        let mut net_lo = 0u32;
        let mut net_hi = 0u32;
        let mut alloc_idx = 0u32;
        let mut reg_next_idx = 0u32;
        let mut null_next_idx = 0u32;
        let mut mono_lo = 0u32;
        let mut mono_hi = 0u32;
        let mut bal_old = [0u32; 4];
        let mut bal_new = [0u32; 4];

        let mut chain_id = ZERO12;
        let mut anchor = ZERO12;
        let mut reg_next_val = ZERO12;
        let mut low_key = ZERO12;
        let mut null_next_val = ZERO12;
        let mut dest = ZERO12;
        let mut aux_word = ZERO12;
        let mut w_param = [ZERO12; CID_NW];
        let mut mid_root = ZERO12;
        let mut prev_leaf = ZERO12;

        let mut h_reg_old = ZERO12;
        let mut h_reg_new = ZERO12;
        let mut h_app_leaf = ZERO12;
        let mut h_nlo_old = ZERO12;
        let mut h_nlo_new = ZERO12;
        let mut h_nkey = ZERO12;
        let h_pair;
        let mut h_bacc_next = ZERO12;

        let mut next_reg = cur_reg;
        let mut next_null = cur_null;
        let mut next_bd = cur_bd;

        let zero_sibs = vec![ZERO12; DEPTH];
        let zero_bits = vec![false; DEPTH];
        let mut ma_h1_sibs = zero_sibs.clone();
        let mut ma_h1_bits = zero_bits.clone();
        let mut ma_h2_sibs = zero_sibs.clone();
        let mut ma_h2_bits = zero_bits.clone();
        let mut mb_h1_sibs = zero_sibs.clone();
        let mut mb_h1_bits = zero_bits.clone();
        let mut mb_h2_sibs = zero_sibs.clone();
        let mut mb_h2_bits = zero_bits.clone();

        let mut bd_val = 0u32;
        match op_opt {
            None => {
                s_nop = true;
            }
            Some(BridgeOpWitness::Lock(lk)) => {
                s_lock = true;
                txi = lk.tx_index;
                let al = u64_to_u16_limbs::<2>(lk.a_lock);
                amt_lo = al[0];
                amt_hi = al[1];
                mint_sel = lk.mint_selector;
                reg_next_idx = lk.entry_old.next_index as u32;
                mono_lo = lk.entry_old.mono & 0xFFFF;
                mono_hi = (lk.entry_old.mono >> 16) & 0xFFFF;
                bal_old = u64_to_u16_limbs::<4>(lk.entry_old.balance);
                bal_new = u64_to_u16_limbs::<4>(lk.entry_new.balance);
                chain_id = lk.entry_old.chain_id;
                anchor = lk.entry_old.anchor_state;
                reg_next_val = lk.entry_old.next_value;
                dest = lk.dest;
                aux_word = lk.nonce;

                h_reg_old = reg_leaf_hash(c, &lk.entry_old);
                h_reg_new = reg_leaf_hash(c, &lk.entry_new);
                let c_mint = crate::hash::mint_commitment_12(c, mint_sel, &chain_id, &dest, &aux_word);
                h_pair = hash_two_n12(c, &crate::hash::amount_word_12(lk.a_lock), &c_mint);
                let mut op_w = ZERO12;
                op_w[0] = F::new(3);
                op_w[1] = F::new(txi);
                let op_leaf = hash_two_n12(c, &op_w, &h_pair);
                next_bd = hash_two_n12(c, &cur_bd, &op_leaf);
                next_reg = fold_merkle_root(c, &h_reg_new, &lk.reg_sibs, &lk.reg_bits);

                ma_h1_sibs = lk.reg_sibs.clone();
                ma_h1_bits = lk.reg_bits.clone();
            }
            Some(BridgeOpWitness::Register(rg)) => {
                s_reg = true;
                txi = rg.tx_index;
                alloc_idx = rg.alloc_idx;
                reg_next_idx = rg.low_old.next_index as u32;
                mono_lo = rg.low_old.mono & 0xFFFF;
                mono_hi = (rg.low_old.mono >> 16) & 0xFFFF;
                bal_old = u64_to_u16_limbs::<4>(rg.low_old.balance);
                w_param = rg.param_words;
                chain_id = crate::bridge_register::chain_id_12(c, &w_param);
                anchor = rg.low_old.anchor_state;
                reg_next_val = rg.low_old.next_value;
                low_key = rg.low_old.chain_id;
                prev_leaf = rg.prev_leaf;

                h_reg_old = reg_leaf_hash(c, &rg.low_old);
                let low_spliced = RegEntry {
                    chain_id: rg.low_old.chain_id,
                    anchor_state: rg.low_old.anchor_state,
                    mono: rg.low_old.mono,
                    balance: rg.low_old.balance,
                    next_value: chain_id,
                    next_index: alloc_idx as u64,
                };
                h_reg_new = reg_leaf_hash(c, &low_spliced);
                let new_entry = RegEntry {
                    chain_id,
                    anchor_state: w_param[crate::tx_wire::pw::ANCHOR_GENESIS],
                    mono: 0,
                    balance: 0,
                    next_value: rg.low_old.next_value,
                    next_index: rg.low_old.next_index,
                };
                h_app_leaf = reg_leaf_hash(c, &new_entry);
                mid_root = fold_merkle_root(c, &h_reg_new, &rg.low_sibs, &rg.low_bits);
                next_reg = fold_merkle_root(c, &h_app_leaf, &rg.app_sibs, &rg.app_bits);

                h_pair = hash_two_n12(c, &chain_id, &chain_id);
                let mut op_w = ZERO12;
                op_w[0] = F::new(5);
                op_w[1] = F::new(txi);
                let op_leaf = hash_two_n12(c, &op_w, &h_pair);
                next_bd = hash_two_n12(c, &cur_bd, &op_leaf);

                ma_h1_sibs = rg.low_sibs.clone();
                ma_h1_bits = rg.low_bits.clone();
                mb_h1_sibs = rg.app_sibs.clone();
                mb_h1_bits = rg.app_bits.clone();
                mb_h2_sibs = rg.prev_sibs.clone();
                let prev_idx = alloc_idx.wrapping_sub(1);
                mb_h2_bits = (0..DEPTH).map(|l| ((prev_idx >> l) & 1) == 1).collect();
            }
            Some(BridgeOpWitness::Release(rel)) => {
                s_rel = true;
                let rel_slot = release_slot(seg, rel);
                bsel[rel_slot as usize] = true;
                bd_val = match w.ops.get(seg + 1) {
                    Some(BridgeOpWitness::Release(next)) => {
                        let next_slot = release_slot(seg + 1, next);
                        if next_slot >= rel_slot {
                            next_slot - rel_slot
                        } else {
                            assert!(
                                forging_release_slots(),
                                "release batch slots must be non-decreasing across the block \
                                 (contiguous in-order batch partition)"
                            );
                            0
                        }
                    }
                    _ => 0,
                };
                txi = rel.tx_index;
                slot_lo = rel.coin_slot & 0xFFFF;
                slot_hi = (rel.coin_slot >> 16) & 0xFFFF;
                let gl = u64_to_u16_limbs::<2>(rel.gross_amount);
                amt_lo = gl[0];
                amt_hi = gl[1];
                let nl = u64_to_u16_limbs::<2>(rel.net_amount);
                net_lo = nl[0];
                net_hi = nl[1];
                alloc_idx = rel.null_alloc_idx;
                reg_next_idx = rel.reg_old.next_index as u32;
                null_next_idx = rel.null_low_next_idx;
                mono_lo = rel.reg_old.mono & 0xFFFF;
                mono_hi = (rel.reg_old.mono >> 16) & 0xFFFF;
                bal_old = u64_to_u16_limbs::<4>(rel.reg_old.balance);
                bal_new = u64_to_u16_limbs::<4>(rel.reg_new.balance);
                w_param = rel.param_words;
                chain_id = crate::bridge_register::chain_id_12(c, &w_param);
                anchor = rel.reg_old.anchor_state;
                reg_next_val = rel.reg_old.next_value;
                low_key = rel.null_low_v;
                null_next_val = rel.null_low_next_val;
                dest = rel.dest;
                aux_word = rel.nf;
                prev_leaf = rel.null_prev_leaf;

                h_reg_old = reg_leaf_hash(c, &rel.reg_old);
                h_reg_new = reg_leaf_hash(c, &rel.reg_new);
                h_nkey = nf_key_12(c, &chain_id, &rel.nf);
                h_nlo_old = null_leaf_hash_12(c, &rel.null_low_v, &rel.null_low_next_val, rel.null_low_next_idx);
                h_nlo_new = null_leaf_hash_12(c, &rel.null_low_v, &h_nkey, rel.null_alloc_idx);
                h_app_leaf = null_leaf_hash_12(c, &h_nkey, &rel.null_low_next_val, rel.null_low_next_idx);

                next_reg = fold_merkle_root(c, &h_reg_new, &rel.reg_sibs, &rel.reg_bits);
                mid_root = fold_merkle_root(c, &h_nlo_new, &rel.null_low_sibs, &rel.null_low_bits);
                next_null = fold_merkle_root(c, &h_app_leaf, &rel.null_app_sibs, &rel.null_app_bits);

                let coin = crate::hash::bridge_released_coin_12(c, rel.net_amount, &rel.dest, &rel.nf);
                h_pair = hash_two_n12(c, &coin, &rel.nf);
                let mut op_w = ZERO12;
                op_w[0] = F::new(4);
                op_w[1] = F::new(txi);
                op_w[2] = F::new(slot_lo);
                op_w[3] = F::new(slot_hi);
                op_w[4] = F::new(amt_lo);
                op_w[5] = F::new(amt_hi);
                let op_leaf = hash_two_n12(c, &op_w, &h_pair);
                next_bd = hash_two_n12(c, &cur_bd, &op_leaf);

                let mut gross_w = ZERO12;
                gross_w[0] = F::new(amt_lo);
                gross_w[1] = F::new(amt_hi);
                let ba1 = hash_two_n12(c, &cur_bacc[rel.batch_slot], &gross_w);
                let ba2 = hash_two_n12(c, &ba1, &dest);
                h_bacc_next = hash_two_n12(c, &ba2, &rel.nf);

                ma_h1_sibs = rel.reg_sibs.clone();
                ma_h1_bits = rel.reg_bits.clone();
                ma_h2_sibs = rel.null_app_sibs.clone();
                ma_h2_bits = rel.null_app_bits.clone();
                mb_h1_sibs = rel.null_low_sibs.clone();
                mb_h1_bits = rel.null_low_bits.clone();
                mb_h2_sibs = rel.null_prev_sibs.clone();
                let prev_idx = alloc_idx.wrapping_sub(1);
                mb_h2_bits = (0..DEPTH).map(|l| ((prev_idx >> l) & 1) == 1).collect();
            }
        }

        let mut p1 = ZERO12;
        let mut p2 = ZERO12;
        let mut p3 = ZERO12;

        let mut ma_onode = h_reg_old;
        let mut ma_nnode = h_reg_new;
        let mut ma_idx = 0u64;
        let mut ma_pow = 1u64;

        let mut mb_onode = if s_rel { h_nlo_old } else { ZERO12 };
        let mut mb_nnode = if s_reg {
            h_app_leaf
        } else if s_rel {
            h_nlo_new
        } else {
            ZERO12
        };
        let mut mb_idx = 0u64;
        let mut mb_pow = 1u64;

        let cmp_en = s_reg || s_rel;
        let mut sh_a = if cmp_en { low_key } else { ZERO12 };
        let mut sh_b = if s_reg {
            chain_id
        } else if s_rel {
            h_nkey
        } else {
            ZERO12
        };
        let mut c_dec = false;
        let mut c_res = false;
        let mut c_ballz = false;

        let mut bw_c = 0u32;
        let mut bw_cc = 0u32;
        let cap_limbs = u64_to_u16_limbs::<2>(MAX_RELEASE_AMOUNT);

        let inverse_limb = chain_id.iter().position(|limb| *limb != F::zero())
            .map(|i| (i, chain_id[i].inverse()));
        for r in 0..SEG_ROWS {
            let row_idx = seg * SEG_ROWS + r;
            let base = row_idx * WIDTH;
            let row = &mut values[base..base + WIDTH];

            row[RSEL + r] = F::one();

            row[S_LOCK] = F::from_bool(s_lock);
            row[S_REL] = F::from_bool(s_rel);
            row[S_REG] = F::from_bool(s_reg);
            row[S_NOP] = F::from_bool(s_nop);
            for m in 0..MAX_BATCHES {
                row[BSEL + m] = F::from_bool(bsel[m]);
            }
            row[CNT_INV..CNT_INV + MAX_BATCHES].copy_from_slice(&cnt_inv);
            if r == SEG_ROWS - 1 && s_rel {
                row[BDIFF0] = F::from_bool(bd_val & 1 == 1);
                row[BDIFF1] = F::from_bool((bd_val >> 1) & 1 == 1);
            }

            row[REG_IN..REG_IN + N2].copy_from_slice(&cur_reg);
            row[REG_OUT..REG_OUT + N2].copy_from_slice(&next_reg);
            row[NULL_IN..NULL_IN + N2].copy_from_slice(&cur_null);
            row[NULL_OUT..NULL_OUT + N2].copy_from_slice(&next_null);
            row[BD_IN..BD_IN + N2].copy_from_slice(&cur_bd);
            for m in 0..MAX_BATCHES {
                row[BACC + m * N2..BACC + (m + 1) * N2].copy_from_slice(&cur_bacc[m]);
                row[BCNT + m] = F::new(cur_bcnt[m]);
            }

            row[TXI] = F::new(txi);
            row[SLOT_LO] = F::new(slot_lo);
            row[SLOT_HI] = F::new(slot_hi);
            row[AMT_LO] = F::new(amt_lo);
            row[AMT_HI] = F::new(amt_hi);
            row[MINT_SEL] = F::new(mint_sel);
            row[NET_LO] = F::new(net_lo);
            row[NET_HI] = F::new(net_hi);
            row[ALLOC_IDX] = F::new(alloc_idx);
            row[REG_NEXT_IDX] = F::new(reg_next_idx);
            row[NULL_NEXT_IDX] = F::new(null_next_idx);
            row[MONO_LO] = F::new(mono_lo);
            row[MONO_HI] = F::new(mono_hi);
            for i in 0..4 {
                row[BAL_OLD + i] = F::new(bal_old[i]);
                row[BAL_NEW + i] = F::new(bal_new[i]);
            }

            row[CHAIN_ID..CHAIN_ID + N2].copy_from_slice(&chain_id);
            if let Some((i, inverse)) = inverse_limb {
                row[CHAIN_ID_INV + i] = inverse;
            }
            row[ANCHOR..ANCHOR + N2].copy_from_slice(&anchor);
            row[REG_NEXT_VAL..REG_NEXT_VAL + N2].copy_from_slice(&reg_next_val);
            row[LOW_KEY..LOW_KEY + N2].copy_from_slice(&low_key);
            row[NULL_NEXT_VAL..NULL_NEXT_VAL + N2].copy_from_slice(&null_next_val);
            row[DEST..DEST + N2].copy_from_slice(&dest);
            row[AUX_WORD..AUX_WORD + N2].copy_from_slice(&aux_word);
            for k in 0..CID_NW {
                row[W_PARAM + k * N2..W_PARAM + (k + 1) * N2].copy_from_slice(&w_param[k]);
            }
            row[MID_ROOT..MID_ROOT + N2].copy_from_slice(&mid_root);
            row[PREV_LEAF..PREV_LEAF + N2].copy_from_slice(&prev_leaf);

            row[H_REG_OLD..H_REG_OLD + N2].copy_from_slice(&h_reg_old);
            row[H_REG_NEW..H_REG_NEW + N2].copy_from_slice(&h_reg_new);
            row[H_APP_LEAF..H_APP_LEAF + N2].copy_from_slice(&h_app_leaf);
            row[H_NLO_OLD..H_NLO_OLD + N2].copy_from_slice(&h_nlo_old);
            row[H_NLO_NEW..H_NLO_NEW + N2].copy_from_slice(&h_nlo_new);
            row[H_NKEY..H_NKEY + N2].copy_from_slice(&h_nkey);

            row[P_TMP1..P_TMP1 + N2].copy_from_slice(&p1);
            row[P_TMP2..P_TMP2 + N2].copy_from_slice(&p2);
            row[P_TMP3..P_TMP3 + N2].copy_from_slice(&p3);

            let mut hp_in = [F::zero(); W2];
            let set_pair = |dst: &mut [F; W2], a: &Word12, b: &Word12| {
                dst[..N2].copy_from_slice(a);
                dst[N2..].copy_from_slice(b);
            };
            match r {
                0 => {
                    let mut dom = ZERO12;
                    dom[0] = F::new(DOM_CHAIN_ID);
                    set_pair(&mut hp_in, &dom, &w_param[0]);
                }
                1 => set_pair(&mut hp_in, &p1, &w_param[1]),
                2 => set_pair(&mut hp_in, &p1, &w_param[2]),
                3 => set_pair(&mut hp_in, &p1, &w_param[3]),
                4 => set_pair(&mut hp_in, &p1, &w_param[4]),
                5 => {
                    let mut aux = ZERO12;
                    aux[0] = F::new(DOM_REGISTRY);
                    aux[1] = F::new(mono_lo);
                    aux[2] = F::new(mono_hi);
                    for i in 0..4 {
                        aux[3 + i] = F::new(bal_old[i]);
                    }
                    set_pair(&mut hp_in, &anchor, &aux);
                }
                6 => {
                    let key = if s_reg { &low_key } else { &chain_id };
                    set_pair(&mut hp_in, key, &p1);
                }
                7 => {
                    let mut idx_w = ZERO12;
                    idx_w[0] = F::new(reg_next_idx);
                    set_pair(&mut hp_in, &reg_next_val, &idx_w);
                }
                8 => set_pair(&mut hp_in, &p1, &p2),
                9 => {
                    let mut idx_w = ZERO12;
                    idx_w[0] = F::new(alloc_idx);
                    set_pair(&mut hp_in, &chain_id, &idx_w);
                }
                10 => set_pair(&mut hp_in, &p1, &p3),
                11 => {
                    let mut aux = ZERO12;
                    aux[0] = F::new(DOM_REGISTRY);
                    set_pair(&mut hp_in, &w_param[1], &aux);
                }
                12 => set_pair(&mut hp_in, &chain_id, &p1),
                13 => set_pair(&mut hp_in, &p1, &p2),
                14 => {
                    let mut aux = ZERO12;
                    aux[0] = F::new(DOM_REGISTRY);
                    aux[1] = F::new(mono_lo);
                    aux[2] = F::new(mono_hi);
                    for i in 0..4 {
                        aux[3 + i] = F::new(bal_new[i]);
                    }
                    set_pair(&mut hp_in, &anchor, &aux);
                }
                15 => set_pair(&mut hp_in, &chain_id, &p1),
                16 => set_pair(&mut hp_in, &p1, &p2),
                17 => {
                    let mut dom = ZERO12;
                    dom[0] = F::new(DOM_NULLIFIER);
                    set_pair(&mut hp_in, &aux_word, &dom);
                }
                18 => set_pair(&mut hp_in, &chain_id, &p1),
                19 => {
                    let mut idx_w = ZERO12;
                    idx_w[0] = F::new(null_next_idx);
                    set_pair(&mut hp_in, &null_next_val, &idx_w);
                }
                20 => set_pair(&mut hp_in, &low_key, &p2),
                21 => {
                    let mut idx_w = ZERO12;
                    idx_w[0] = F::new(alloc_idx);
                    set_pair(&mut hp_in, &h_nkey, &idx_w);
                }
                22 => set_pair(&mut hp_in, &low_key, &p1),
                23 => set_pair(&mut hp_in, &h_nkey, &p2),
                24 => {
                    let mut ts = ZERO12;
                    ts[0] = F::new(DOM_BRIDGE_MINT);
                    ts[1] = F::new(mint_sel);
                    set_pair(&mut hp_in, &ts, &chain_id);
                }
                25 => set_pair(&mut hp_in, &p1, &dest),
                26 => set_pair(&mut hp_in, &p1, &aux_word),
                27 => {
                    let mut aw = ZERO12;
                    aw[0] = F::new(amt_lo);
                    aw[1] = F::new(amt_hi);
                    set_pair(&mut hp_in, &aw, &p1);
                }
                28 => {
                    let mut dom = ZERO12;
                    dom[0] = F::new(DOM_BRIDGE_SALT);
                    set_pair(&mut hp_in, &aux_word, &dom);
                }
                29 => {
                    let mut nw = ZERO12;
                    nw[0] = F::new(net_lo);
                    nw[1] = F::new(net_hi);
                    set_pair(&mut hp_in, &nw, &dest);
                }
                30 => set_pair(&mut hp_in, &p1, &p2),
                31 => set_pair(&mut hp_in, &p1, &aux_word),
                32 => set_pair(&mut hp_in, &chain_id, &chain_id),
                33 => {
                    let mut ow = ZERO12;
                    let op_tag = if s_lock { 3 } else if s_rel { 4 } else if s_reg { 5 } else { 0 };
                    ow[0] = F::new(op_tag);
                    ow[1] = F::new(txi);
                    ow[2] = F::new(slot_lo);
                    ow[3] = F::new(slot_hi);
                    if s_rel {
                        ow[4] = F::new(amt_lo);
                        ow[5] = F::new(amt_hi);
                    }
                    set_pair(&mut hp_in, &ow, &p3);
                }
                34 => set_pair(&mut hp_in, &cur_bd, &p1),
                35 => {
                    let mut sel_bacc = ZERO12;
                    for m in 0..MAX_BATCHES {
                        if bsel[m] {
                            sel_bacc = cur_bacc[m];
                        }
                    }
                    let mut gw = ZERO12;
                    gw[0] = F::new(amt_lo);
                    gw[1] = F::new(amt_hi);
                    set_pair(&mut hp_in, &sel_bacc, &gw);
                }
                36 => set_pair(&mut hp_in, &p1, &dest),
                37 => set_pair(&mut hp_in, &p1, &aux_word),
                _ => {}
            }
            row[HP_IN..HP_IN + W2].copy_from_slice(&hp_in);
            let (hp_blk, hp_out) = perm_block(c, &hp_in);
            row[HP_PERM..HP_PERM + PB2].copy_from_slice(&hp_blk);

            let next_p1 = match r {
                0 | 1 | 2 | 3 | 5 | 6 | 11 | 12 | 14 | 15 | 17 | 21 | 24 | 25 | 26 | 29 | 30 | 33 | 35 | 36 => hp_out,
                7 | 8 | 9 => p1,
                _ => ZERO12,
            };
            let next_p2 = match r {
                7 | 19 | 28 => hp_out,
                8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 20 | 21 | 22 | 29 | 35..=62 => p2,
                34 => if !s_nop { hp_out } else { cur_bd },
                _ => ZERO12,
            };
            let next_p3 = match r {
                9 => hp_out,
                27 => if s_lock { hp_out } else { ZERO12 },
                28..=30 => p3,
                31 => if s_rel { hp_out } else { p3 },
                32 => if s_reg { hp_out } else { p3 },
                37 => if s_rel { hp_out } else { ZERO12 },
                38..=62 => p3,
                _ => ZERO12,
            };
            p1 = next_p1;
            p2 = next_p2;
            p3 = next_p3;

            if r == 32 {
                ma_onode = ZERO12;
                ma_nnode = if s_rel { h_app_leaf } else { ZERO12 };
                ma_idx = 0;
                ma_pow = 1;
            }
            let (ma_active, ma_sib, ma_bit) = if r < DEPTH {
                (true, ma_h1_sibs[r], ma_h1_bits[r])
            } else if (32..32 + DEPTH).contains(&r) {
                (true, ma_h2_sibs[r - 32], ma_h2_bits[r - 32])
            } else {
                (false, ZERO12, false)
            };
            row[MA_BIT] = F::from_bool(ma_bit);
            row[MA_ONODE..MA_ONODE + N2].copy_from_slice(&ma_onode);
            row[MA_NNODE..MA_NNODE + N2].copy_from_slice(&ma_nnode);
            row[MA_SIB..MA_SIB + N2].copy_from_slice(&ma_sib);
            let ma_oin = order_w2(&ma_onode, &ma_sib, ma_bit);
            let ma_nin = order_w2(&ma_nnode, &ma_sib, ma_bit);
            row[MA_OIN..MA_OIN + W2].copy_from_slice(&ma_oin);
            row[MA_NIN..MA_NIN + W2].copy_from_slice(&ma_nin);
            let (ma_ob, ma_oo) = perm_block(c, &ma_oin);
            let (ma_nb, ma_no) = perm_block(c, &ma_nin);
            row[MA_OPERM..MA_OPERM + PB2].copy_from_slice(&ma_ob);
            row[MA_NPERM..MA_NPERM + PB2].copy_from_slice(&ma_nb);
            row[MA_IDX] = F::from_canonical_u64(ma_idx);
            row[MA_POW] = F::from_canonical_u64(ma_pow);
            if ma_active {
                ma_onode = ma_oo;
                ma_nnode = ma_no;
                ma_idx += (ma_bit as u64) * ma_pow;
                ma_pow *= 2;
            }

            if r == 32 {
                mb_onode = if cmp_en { prev_leaf } else { ZERO12 };
                mb_nnode = ZERO12;
                mb_idx = 0;
                mb_pow = 1;
            }
            let (mb_active, mb_sib, mb_bit) = if r < DEPTH {
                (true, mb_h1_sibs[r], mb_h1_bits[r])
            } else if (32..32 + DEPTH).contains(&r) {
                (true, mb_h2_sibs[r - 32], mb_h2_bits[r - 32])
            } else {
                (false, ZERO12, false)
            };
            row[MB_BIT] = F::from_bool(mb_bit);
            row[MB_ONODE..MB_ONODE + N2].copy_from_slice(&mb_onode);
            row[MB_NNODE..MB_NNODE + N2].copy_from_slice(&mb_nnode);
            row[MB_SIB..MB_SIB + N2].copy_from_slice(&mb_sib);
            let mb_oin = order_w2(&mb_onode, &mb_sib, mb_bit);
            let mb_nin = order_w2(&mb_nnode, &mb_sib, mb_bit);
            row[MB_OIN..MB_OIN + W2].copy_from_slice(&mb_oin);
            row[MB_NIN..MB_NIN + W2].copy_from_slice(&mb_nin);
            let (mb_ob, mb_oo) = perm_block(c, &mb_oin);
            let (mb_nb, mb_no) = perm_block(c, &mb_nin);
            row[MB_OPERM..MB_OPERM + PB2].copy_from_slice(&mb_ob);
            row[MB_NPERM..MB_NPERM + PB2].copy_from_slice(&mb_nb);
            row[MB_IDX] = F::from_canonical_u64(mb_idx);
            row[MB_POW] = F::from_canonical_u64(mb_pow);
            if mb_active {
                mb_onode = mb_oo;
                mb_nnode = mb_no;
                mb_idx += (mb_bit as u64) * mb_pow;
                mb_pow *= 2;
            }

            if r == 12 {
                sh_a = if s_reg {
                    chain_id
                } else if s_rel {
                    h_nkey
                } else {
                    ZERO12
                };
                sh_b = if s_reg {
                    reg_next_val
                } else if s_rel {
                    null_next_val
                } else {
                    ZERO12
                };
                c_dec = false;
                c_res = false;
                c_ballz = true;
            } else if r == 24 {
                sh_a = ZERO12;
                sh_b = if cmp_en { prev_leaf } else { ZERO12 };
                c_dec = false;
                c_res = false;
                c_ballz = false;
            } else if r == 36 {
                sh_a = ZERO12;
                sh_b = ZERO12;
                c_dec = false;
                c_res = false;
                c_ballz = false;
            }

            row[SH_A..SH_A + N2].copy_from_slice(&sh_a);
            row[SH_B..SH_B + N2].copy_from_slice(&sh_b);
            if r < 36 {
                let av = sh_a[N2 - 1].as_canonical_u32();
                let bv = sh_b[N2 - 1].as_canonical_u32();
                fill_bits(row, CA_BITS, av, LB);
                fill_bits(row, CB_BITS, bv, LB);
                let fill_canon = |val: u32, maxc: usize, invc: usize, row: &mut [F]| {
                    let high = val >> 24;
                    if high == HIGH_MAX {
                        row[maxc] = F::one();
                        row[invc] = F::zero();
                    } else {
                        row[maxc] = F::zero();
                        row[invc] = (F::new(high) - F::new(HIGH_MAX)).inverse();
                    }
                };
                fill_canon(av, C_MAXA, C_INVA, row);
                fill_canon(bv, C_MAXB, C_INVB, row);

                let lt = av < bv;
                let eq = av == bv;
                let diff = if lt { bv - av - 1 } else { av - bv };
                fill_bits(row, CD_BITS, diff, LB);
                let (x_lo, y_lo) = if lt { (av & 0xFFFF, bv & 0xFFFF) } else { (bv & 0xFFFF, av & 0xFFFF) };
                let d_lo = diff & 0xFFFF;
                let borrow = (x_lo + (lt as u32) + d_lo) >> 16;
                debug_assert_eq!((x_lo + (lt as u32) + d_lo) & 0xFFFF, y_lo);

                row[C_LT] = F::from_bool(lt);
                row[C_BORROW] = F::new(borrow);
                row[C_EQ] = F::from_bool(eq);
                row[C_INVAB] = if eq { F::zero() } else { (sh_a[N2 - 1] - sh_b[N2 - 1]).inverse() };
                row[C_DEC] = F::from_bool(c_dec);
                row[C_RES] = F::from_bool(c_res);
                let next_dec = c_dec || !eq;
                let next_res = c_res || (!c_dec && lt);
                row[C_DEC_NEXT] = F::from_bool(next_dec);
                row[C_RES_NEXT] = F::from_bool(next_res);

                let bz = bv == 0;
                row[C_BZ] = F::from_bool(bz);
                row[C_BINV] = if bz { F::zero() } else { sh_b[N2 - 1].inverse() };
                row[C_BALLZ] = F::from_bool(c_ballz);
                let next_ballz = c_ballz && bz;
                row[C_BALLZ_NEXT] = F::from_bool(next_ballz);
                row[C_WIN2_OK] = F::from_bool(next_ballz || next_res);

                if r < 11 || (12..23).contains(&r) || (24..35).contains(&r) {
                    for i in (1..N2).rev() {
                        sh_a[i] = sh_a[i - 1];
                        sh_b[i] = sh_b[i - 1];
                    }
                    sh_a[0] = F::zero();
                    sh_b[0] = F::zero();
                    c_dec = next_dec;
                    c_res = next_res;
                    c_ballz = next_ballz;
                }
            } else if (36..40).contains(&r) {
                let k = r - 36;
                let ol_v = bal_old[k];
                let nl_v = bal_new[k];
                let ml_v = if k == 0 { amt_lo } else if k == 1 { amt_hi } else { 0 };
                let net_v = if k == 0 { net_lo } else if k == 1 { net_hi } else { 0 };
                let sl_v = if s_rel && k < 2 {
                    let cap_g = MAX_RELEASE_AMOUNT;
                    let gross = (amt_lo as u64) | ((amt_hi as u64) << 16);
                    let slack = cap_g.wrapping_sub(gross) & 0xFFFF_FFFF;
                    ((slack >> (16 * k)) & 0xFFFF) as u32
                } else {
                    0
                };
                fill_bits(row, CA_BITS, ol_v, 16);
                fill_bits(row, CB_BITS, nl_v, 16);
                fill_bits(row, CD_BITS, ml_v, 16);
                fill_bits(row, CA_BITS + 16, sl_v & 0x7FFF, 15);
                row[CD_BITS + 30] = F::from_bool(((sl_v >> 15) & 1) == 1);
                fill_bits(row, CB_BITS + 16, net_v & 0x7FFF, 15);
                row[CD_BITS + 29] = F::from_bool(((net_v >> 15) & 1) == 1);

                row[C_DEC_NEXT] = F::one();

                let c_in = if s_lock || s_rel { bw_c } else { 0 };
                let c_out = if s_lock || s_rel {
                    let (x, y) = if s_lock { (ol_v, nl_v) } else { (nl_v, ol_v) };
                    let sum = x + ml_v + c_in;
                    debug_assert_eq!(sum & 0xFFFF, y, "seg {seg} limb {k} balance mismatch");
                    sum >> 16
                } else {
                    0
                };
                let cc_in = if k < 2 && s_rel { bw_cc } else { 0 };
                let cc_out = if k < 2 && s_rel {
                    let sum = ml_v + sl_v + cc_in;
                    sum.wrapping_sub(cap_limbs[k]) >> 16
                } else {
                    0
                };
                row[BW_C_IN] = F::new(c_in);
                row[BW_C_OUT] = F::new(c_out);
                row[BW_CC_IN] = F::new(cc_in);
                row[BW_CC_OUT] = F::new(cc_out);
                bw_c = c_out;
                bw_cc = cc_out;
            } else {
                row[C_DEC_NEXT] = F::one();
            }
        }

        cur_reg = next_reg;
        cur_null = next_null;
        cur_bd = next_bd;
        for m in 0..MAX_BATCHES {
            if bsel[m] {
                cur_bacc[m] = h_bacc_next;
                cur_bcnt[m] += 1;
            }
        }
    }

    for m in 0..MAX_BATCHES {
        batches[m].digest = cur_bacc[m];
        debug_assert_eq!(batches[m].count, cur_bcnt[m]);
    }

    fill_fork_domain(&mut values, w.height);

    let domain = crate::signing_domain::trace_signing_domain();
    let pis = BridgeBlockPIs {
        reg_in: w.reg_in,
        null_in: w.null_in,
        bd_in: w.bd_in,
        reg_out: cur_reg,
        null_out: cur_null,
        bd_out: cur_bd,
        batches,
        network: [F::new(domain[0]), F::new(domain[1])],
        height: [
            F::new((w.height & 0xFFFF) as u32),
            F::new(((w.height >> 16) & 0xFFFF) as u32),
        ],
    };

    (RowMajorMatrix::new(values, WIDTH), pis)
}

fn fill_fork_domain(v: &mut [F], block_height: u64) {
    use crate::air::fork_domain_model::SCHEDULE_HEIGHT_MAX;
    let dom = crate::signing_domain::trace_signing_domain();
    let net = dom[0] | (dom[1] << 16);
    let table = fork_pair_table();
    debug_assert_eq!(table.len(), FD_PAIRS, "the column count and the pair table disagree");
    assert!(
        block_height < SCHEDULE_HEIGHT_MAX,
        "block height {block_height} is outside this fragment's declared domain (2^{FD_SLACK_BITS})"
    );
    let sel = table
        .iter()
        .enumerate()
        .filter(|(_, p)| p.0 == net && p.1 <= block_height)
        .max_by_key(|(_, p)| p.1)
        .map(|(i, _)| i)
        .unwrap_or_else(|| panic!("no schedule entry for network {net} at height {block_height}"));
    let (_, h_sel, f_sel, next) = table[sel];
    let e = block_height - h_sel;
    let g = next.map(|nh| nh - 1 - block_height).unwrap_or(0);
    let d = [f_sel & 0xFFFF, f_sel >> 16];

    for row in 0..TOTAL_ROWS {
        let b = row * WIDTH;
        for i in 0..FD_PAIRS {
            v[b + FD_SEL + i] = F::from_bool(i == sel);
        }
        v[b + FD_E] = F::new(e as u32);
        for k in 0..FD_SLACK_BITS {
            v[b + FD_EB + k] = F::from_bool((e >> k) & 1 == 1);
        }
        v[b + FD_G] = F::new(g as u32);
        for k in 0..FD_SLACK_BITS {
            v[b + FD_GB + k] = F::from_bool((g >> k) & 1 == 1);
        }
        for lane in 0..2 {
            v[b + FD_D + lane] = F::new(d[lane]);
            for k in 0..16 {
                v[b + FD_DB + 16 * lane + k] = F::from_bool((d[lane] >> k) & 1 == 1);
            }
        }
        for k in 0..FD_SLACK_BITS {
            v[b + FD_HB + k] = F::from_bool((block_height >> k) & 1 == 1);
        }
    }
}


pub struct BridgeBlock24Air {
    pub c: Consts24,
}

impl<F2: p3_field::Field> BaseAir<F2> for BridgeBlock24Air {
    fn width(&self) -> usize {
        WIDTH
    }
}

impl<AB: AirBuilderWithPublicValues<F = F>> Air<AB> for BridgeBlock24Air {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let n = |i: usize| -> AB::Expr { next[i].into() };
        let one = AB::Expr::one();
        let zero = AB::Expr::zero();

        let pi: Vec<AB::Expr> = {
            let pis = builder.public_values();
            (0..NUM_PIS).map(|i| pis[i].into()).collect()
        };

        builder.when_first_row().assert_eq(l(RSEL), one.clone());
        for j in 1..SEG_ROWS {
            builder.when_first_row().assert_zero(l(RSEL + j));
        }
        for j in 0..SEG_ROWS {
            builder
                .when_transition()
                .assert_eq(n(RSEL + ((j + 1) % SEG_ROWS)), l(RSEL + j));
        }
        let r0 = l(RSEL);
        let r30 = l(RSEL + DEPTH);
        let r32 = l(RSEL + 32);
        let r62 = l(RSEL + 32 + DEPTH);
        let r63 = l(RSEL + SEG_ROWS - 1);
        let in_seg = one.clone() - r63.clone();

        let sum_rsel = |lo: usize, hi: usize| -> AB::Expr {
            let mut s = AB::Expr::zero();
            for j in lo..hi {
                s += l(RSEL + j);
            }
            s
        };
        let half1_merkle = sum_rsel(0, DEPTH);
        let half2_merkle = sum_rsel(32, 32 + DEPTH);
        let merkle_active = half1_merkle.clone() + half2_merkle.clone();

        let s_lock = l(S_LOCK);
        let s_rel = l(S_REL);
        let s_reg = l(S_REG);
        let s_nop = l(S_NOP);
        for s in [&s_lock, &s_rel, &s_reg, &s_nop] {
            builder.assert_zero(s.clone() * (s.clone() - one.clone()));
        }
        builder.assert_eq(
            s_lock.clone() + s_rel.clone() + s_reg.clone() + s_nop.clone(),
            one.clone(),
        );
        builder
            .when_transition()
            .assert_zero(r63.clone() * s_nop.clone() * (one.clone() - n(S_NOP)));

        let s_active = one.clone() - s_nop.clone();
        // Every active chain has a nonzero limb. NOP padding has a zero chain word.
        let mut chain_dot = AB::Expr::zero();
        for i in 0..N2 {
            chain_dot += l(CHAIN_ID + i) * l(CHAIN_ID_INV + i);
        }
        builder.assert_eq(chain_dot, s_active.clone());
        let cmp_en = s_reg.clone() + s_rel.clone();
        let bal_en = s_lock.clone() + s_rel.clone();

        let mut bsel_sum = AB::Expr::zero();
        for m in 0..MAX_BATCHES {
            let bm = l(BSEL + m);
            let active_pi = pi[pi_batch_off(m) + BATCH_OFF_ACTIVE].clone();
            let count_pi = pi[pi_batch_off(m) + BATCH_OFF_COUNT].clone();
            builder.assert_zero(bm.clone() * (bm.clone() - one.clone()));
            builder.assert_zero(active_pi.clone() * (active_pi.clone() - one.clone()));
            builder.assert_zero((one.clone() - active_pi.clone()) * count_pi);
            builder.assert_zero(bm.clone() * (one.clone() - active_pi));
            bsel_sum += bm;
        }
        builder.assert_eq(bsel_sum, s_rel.clone());

        // Batch slots partition the release section contiguously and in order: a
        // release's slot is never lower than the previous release's. On the last row
        // of each release segment BDIFF0/BDIFF1 encode the slot step to the next
        // release segment as bd0 + 2*bd1, so a decrease leaves a negative field
        // element no boolean pair can sum to (degree 3).
        builder.assert_zero(l(BDIFF0) * (l(BDIFF0) - one.clone()));
        builder.assert_zero(l(BDIFF1) * (l(BDIFF1) - one.clone()));
        let mut slot_l = AB::Expr::zero();
        let mut slot_n = AB::Expr::zero();
        for m in 0..MAX_BATCHES {
            let tag = AB::Expr::from(F::new((m + 1) as u32));
            slot_l += tag.clone() * l(BSEL + m);
            slot_n += tag * n(BSEL + m);
        }
        builder.when_transition().assert_zero(
            s_rel.clone()
                * n(S_REL)
                * (slot_n - slot_l - l(BDIFF0) - AB::Expr::from(F::new(2)) * l(BDIFF1)),
        );

        for col in S_LOCK..P_TMP1 {
            builder.when_transition().assert_zero(in_seg.clone() * (n(col) - l(col)));
        }

        for i in 0..N2 {
            builder.when_first_row().assert_eq(l(REG_IN + i), pi[PI_REG_IN + i].clone());
            builder.when_first_row().assert_eq(l(NULL_IN + i), pi[PI_NULL_IN + i].clone());
            builder.when_first_row().assert_eq(l(BD_IN + i), pi[PI_BD_IN + i].clone());

            builder.when_last_row().assert_eq(l(REG_OUT + i), pi[PI_REG_OUT + i].clone());
            builder.when_last_row().assert_eq(l(NULL_OUT + i), pi[PI_NULL_OUT + i].clone());
            builder.when_last_row().assert_eq(l(P_TMP2 + i), pi[PI_BD_OUT + i].clone());

            builder.when_transition().assert_zero(r63.clone() * (n(REG_IN + i) - l(REG_OUT + i)));
            builder.when_transition().assert_zero(r63.clone() * (n(NULL_IN + i) - l(NULL_OUT + i)));
            builder.when_transition().assert_zero(r63.clone() * (n(BD_IN + i) - l(P_TMP2 + i)));

            builder.assert_zero(s_nop.clone() * (l(REG_OUT + i) - l(REG_IN + i)));
            builder.assert_zero((one.clone() - s_rel.clone()) * (l(NULL_OUT + i) - l(NULL_IN + i)));
        }

        for m in 0..MAX_BATCHES {
            let off = pi_batch_off(m);
            let bm = l(BSEL + m);
            let active_pi = pi[off + BATCH_OFF_ACTIVE].clone();
            let cnt_pi = pi[off + BATCH_OFF_COUNT].clone();

            builder.when_first_row().assert_zero(l(BCNT + m));
            builder
                .when_transition()
                .assert_zero(r63.clone() * (n(BCNT + m) - l(BCNT + m) - bm.clone()));
            builder.when_last_row().assert_eq(l(BCNT + m) + bm.clone(), cnt_pi.clone());
            // An occupied slot carries at least one release: active * (1 - count * inv)
            // vanishes only when count >= 1 against the inverse column (degree 3).
            builder
                .when_last_row()
                .assert_zero(active_pi * (one.clone() - cnt_pi.clone() * l(CNT_INV + m)));

            for i in 0..N2 {
                let init_i = match i {
                    0 => AB::Expr::from(F::new(DOM_BURN_BATCH)),
                    1 => cnt_pi.clone(),
                    2 => pi[PI_NETWORK].clone(),
                    3 => pi[PI_NETWORK + 1].clone(),
                    4 => l(FD_D),
                    5 => l(FD_D + 1),
                    _ => zero.clone(),
                };
                builder.when_first_row().assert_eq(l(BACC + m * N2 + i), init_i);
                let bacc_i = l(BACC + m * N2 + i);
                let next_val = bacc_i.clone() + bm.clone() * (l(P_TMP3 + i) - bacc_i);
                builder
                    .when_transition()
                    .assert_zero(r63.clone() * (n(BACC + m * N2 + i) - next_val.clone()));
                builder
                    .when_last_row()
                    .assert_eq(next_val, pi[off + BATCH_OFF_DIGEST + i].clone());
            }
        }

        for i in 0..N2 {
            let mut sel_cid = AB::Expr::zero();
            let mut sel_anc = AB::Expr::zero();
            let mut sel_burn = AB::Expr::zero();
            let mut sel_vkc = AB::Expr::zero();
            for m in 0..MAX_BATCHES {
                let bm = l(BSEL + m);
                let off = pi_batch_off(m);
                sel_cid += bm.clone() * pi[off + BATCH_OFF_CHAIN_ID + i].clone();
                sel_anc += bm.clone() * pi[off + BATCH_OFF_ANCHOR + i].clone();
                sel_burn += bm.clone() * pi[off + BATCH_OFF_BURN_CONTRACT + i].clone();
                sel_vkc += bm * pi[off + BATCH_OFF_VK_COMMIT + i].clone();
            }
            builder.assert_zero(s_rel.clone() * (l(CHAIN_ID + i) - sel_cid));
            builder.assert_zero(s_rel.clone() * (l(ANCHOR + i) - sel_anc));
            builder.assert_zero(
                s_rel.clone() * (l(W_PARAM + crate::tx_wire::pw::BURN_CONTRACT * N2 + i) - sel_burn),
            );
            builder.assert_zero(
                s_rel.clone() * (l(W_PARAM + crate::tx_wire::pw::RELEASE_VK_COMMIT * N2 + i) - sel_vkc),
            );
        }

        let cfg_base = W_PARAM + crate::tx_wire::pw::CFG * N2;
        builder.assert_zero(
            cmp_en.clone() * (l(cfg_base) - AB::Expr::from(F::new(ENVELOPE_VERSION_V1))),
        );
        for i in 2..N2 {
            builder.assert_zero(cmp_en.clone() * l(cfg_base + i));
        }

        let not_rel = one.clone() - s_rel.clone();
        let not_lock = one.clone() - s_lock.clone();
        let not_bal = one.clone() - bal_en.clone();
        let not_cmp = one.clone() - cmp_en.clone();

        builder.assert_zero(s_nop.clone() * l(TXI));
        builder.assert_zero(not_rel.clone() * l(SLOT_LO));
        builder.assert_zero(not_rel.clone() * l(SLOT_HI));
        builder.assert_zero(not_bal.clone() * l(AMT_LO));
        builder.assert_zero(not_bal.clone() * l(AMT_HI));
        builder.assert_zero(not_lock.clone() * l(MINT_SEL));
        builder.assert_zero(not_rel.clone() * l(NET_LO));
        builder.assert_zero(not_rel.clone() * l(NET_HI));
        builder.assert_zero(not_cmp.clone() * l(ALLOC_IDX));
        builder.assert_zero(s_nop.clone() * l(REG_NEXT_IDX));
        builder.assert_zero(not_rel.clone() * l(NULL_NEXT_IDX));
        builder.assert_zero(s_nop.clone() * l(MONO_LO));
        builder.assert_zero(s_nop.clone() * l(MONO_HI));
        for i in 0..4 {
            builder.assert_zero(s_nop.clone() * l(BAL_OLD + i));
            builder.assert_zero(not_bal.clone() * l(BAL_NEW + i));
        }
        for i in 0..N2 {
            builder.assert_zero(s_nop.clone() * l(CHAIN_ID + i));
            builder.assert_zero(s_nop.clone() * l(ANCHOR + i));
            builder.assert_zero(s_nop.clone() * l(REG_NEXT_VAL + i));
            builder.assert_zero(not_cmp.clone() * l(LOW_KEY + i));
            builder.assert_zero(not_rel.clone() * l(NULL_NEXT_VAL + i));
            builder.assert_zero(not_bal.clone() * l(DEST + i));
            builder.assert_zero(not_bal.clone() * l(AUX_WORD + i));
            for k in 0..CID_NW {
                builder.assert_zero(not_cmp.clone() * l(W_PARAM + k * N2 + i));
            }
            builder.assert_zero(not_cmp.clone() * l(MID_ROOT + i));
            builder.assert_zero(not_cmp.clone() * l(PREV_LEAF + i));
            builder.assert_zero(s_nop.clone() * l(H_REG_OLD + i));
            builder.assert_zero(s_nop.clone() * l(H_REG_NEW + i));
            builder.assert_zero(not_cmp.clone() * l(H_APP_LEAF + i));
            builder.assert_zero(not_rel.clone() * l(H_NLO_OLD + i));
            builder.assert_zero(not_rel.clone() * l(H_NLO_NEW + i));
            builder.assert_zero(not_rel.clone() * l(H_NKEY + i));
        }

        let hp_in: [AB::Expr; W2] = core::array::from_fn(|i| l(HP_IN + i));
        let hp_out = emit_perm(builder, &self.c, hp_in, HP_PERM, &l);

        let pin_hp = |b: &mut AB, step: usize, left: &[AB::Expr; N2], right: &[AB::Expr; N2]| {
            let sel = l(RSEL + step);
            for i in 0..N2 {
                b.assert_zero(sel.clone() * (l(HP_IN + i) - left[i].clone()));
                b.assert_zero(sel.clone() * (l(HP_IN + N2 + i) - right[i].clone()));
            }
        };
        let w_col = |base: usize| -> [AB::Expr; N2] { core::array::from_fn(|i| l(base + i)) };
        let dom_w = |tag: u32| -> [AB::Expr; N2] {
            core::array::from_fn(|i| if i == 0 { AB::Expr::from(F::new(tag)) } else { zero.clone() })
        };
        let idx_w = |col: usize| -> [AB::Expr; N2] {
            core::array::from_fn(|i| if i == 0 { l(col) } else { zero.clone() })
        };
        let p1_w = w_col(P_TMP1);
        let p2_w = w_col(P_TMP2);
        let p3_w = w_col(P_TMP3);
        let cid_w = w_col(CHAIN_ID);
        let anc_w = w_col(ANCHOR);
        let lowk_w = w_col(LOW_KEY);
        let dest_w = w_col(DEST);
        let aux_w = w_col(AUX_WORD);
        let nkey_w = w_col(H_NKEY);

        pin_hp(builder, 0, &dom_w(DOM_CHAIN_ID), &w_col(W_PARAM));
        for k in 1..CID_NW {
            pin_hp(builder, k, &p1_w, &w_col(W_PARAM + k * N2));
        }
        let aux_old_w: [AB::Expr; N2] = core::array::from_fn(|i| match i {
            0 => AB::Expr::from(F::new(DOM_REGISTRY)),
            1 => l(MONO_LO),
            2 => l(MONO_HI),
            3..=6 => l(BAL_OLD + (i - 3)),
            _ => zero.clone(),
        });
        pin_hp(builder, 5, &anc_w, &aux_old_w);
        let reg_old_key_w: [AB::Expr; N2] = core::array::from_fn(|i| {
            s_reg.clone() * l(LOW_KEY + i) + (one.clone() - s_reg.clone()) * l(CHAIN_ID + i)
        });
        pin_hp(builder, 6, &reg_old_key_w, &p1_w);
        pin_hp(builder, 7, &w_col(REG_NEXT_VAL), &idx_w(REG_NEXT_IDX));
        pin_hp(builder, 8, &p1_w, &p2_w);

        pin_hp(builder, 9, &cid_w, &idx_w(ALLOC_IDX));
        pin_hp(builder, 10, &p1_w, &p3_w);
        pin_hp(
            builder,
            11,
            &w_col(W_PARAM + crate::tx_wire::pw::ANCHOR_GENESIS * N2),
            &dom_w(DOM_REGISTRY),
        );
        pin_hp(builder, 12, &cid_w, &p1_w);
        pin_hp(builder, 13, &p1_w, &p2_w);

        let aux_new_w: [AB::Expr; N2] = core::array::from_fn(|i| match i {
            0 => AB::Expr::from(F::new(DOM_REGISTRY)),
            1 => l(MONO_LO),
            2 => l(MONO_HI),
            3..=6 => l(BAL_NEW + (i - 3)),
            _ => zero.clone(),
        });
        pin_hp(builder, 14, &anc_w, &aux_new_w);
        pin_hp(builder, 15, &cid_w, &p1_w);
        pin_hp(builder, 16, &p1_w, &p2_w);

        pin_hp(builder, 17, &aux_w, &dom_w(DOM_NULLIFIER));
        pin_hp(builder, 18, &cid_w, &p1_w);
        pin_hp(builder, 19, &w_col(NULL_NEXT_VAL), &idx_w(NULL_NEXT_IDX));
        pin_hp(builder, 20, &lowk_w, &p2_w);
        pin_hp(builder, 21, &nkey_w, &idx_w(ALLOC_IDX));
        pin_hp(builder, 22, &lowk_w, &p1_w);
        pin_hp(builder, 23, &nkey_w, &p2_w);

        let ts_w: [AB::Expr; N2] = core::array::from_fn(|i| match i {
            0 => AB::Expr::from(F::new(DOM_BRIDGE_MINT)),
            1 => l(MINT_SEL),
            _ => zero.clone(),
        });
        pin_hp(builder, 24, &ts_w, &cid_w);
        pin_hp(builder, 25, &p1_w, &dest_w);
        pin_hp(builder, 26, &p1_w, &aux_w);
        let amt_w: [AB::Expr; N2] = core::array::from_fn(|i| match i {
            0 => l(AMT_LO),
            1 => l(AMT_HI),
            _ => zero.clone(),
        });
        pin_hp(builder, 27, &amt_w, &p1_w);

        pin_hp(builder, 28, &aux_w, &dom_w(DOM_BRIDGE_SALT));
        let net_w: [AB::Expr; N2] = core::array::from_fn(|i| match i {
            0 => l(NET_LO),
            1 => l(NET_HI),
            _ => zero.clone(),
        });
        pin_hp(builder, 29, &net_w, &dest_w);
        pin_hp(builder, 30, &p1_w, &p2_w);
        pin_hp(builder, 31, &p1_w, &aux_w);

        pin_hp(builder, 32, &cid_w, &cid_w);

        let op_tag = s_lock.clone() * AB::Expr::from(F::new(3))
            + s_rel.clone() * AB::Expr::from(F::new(4))
            + s_reg.clone() * AB::Expr::from(F::new(5));
        let op_w: [AB::Expr; N2] = core::array::from_fn(|i| match i {
            0 => op_tag.clone(),
            1 => l(TXI),
            2 => l(SLOT_LO),
            3 => l(SLOT_HI),
            4 => s_rel.clone() * l(AMT_LO),
            5 => s_rel.clone() * l(AMT_HI),
            _ => zero.clone(),
        });
        pin_hp(builder, 33, &op_w, &p3_w);
        pin_hp(builder, 34, &w_col(BD_IN), &p1_w);

        let sel_bacc_w: [AB::Expr; N2] = core::array::from_fn(|i| {
            let mut acc = AB::Expr::zero();
            for m in 0..MAX_BATCHES {
                acc += l(BSEL + m) * l(BACC + m * N2 + i);
            }
            acc
        });
        pin_hp(builder, 35, &sel_bacc_w, &amt_w);
        pin_hp(builder, 36, &p1_w, &dest_w);
        pin_hp(builder, 37, &p1_w, &aux_w);

        let pipe_idle = sum_rsel(38, SEG_ROWS);
        for i in 0..W2 {
            builder.assert_zero(pipe_idle.clone() * l(HP_IN + i));
        }

        let bind_hp_out = |b: &mut AB, step: usize, gate: AB::Expr, target_col: usize| {
            let sel = l(RSEL + step);
            for i in 0..N2 {
                b.assert_zero(sel.clone() * gate.clone() * (hp_out[i].clone() - l(target_col + i)));
            }
        };
        bind_hp_out(builder, 4, cmp_en.clone(), CHAIN_ID);
        bind_hp_out(builder, 8, s_active.clone(), H_REG_OLD);
        bind_hp_out(builder, 10, s_reg.clone(), H_REG_NEW);
        bind_hp_out(builder, 13, s_reg.clone(), H_APP_LEAF);
        bind_hp_out(builder, 16, bal_en.clone(), H_REG_NEW);
        bind_hp_out(builder, 18, s_rel.clone(), H_NKEY);
        bind_hp_out(builder, 20, s_rel.clone(), H_NLO_OLD);
        bind_hp_out(builder, 22, s_rel.clone(), H_NLO_NEW);
        bind_hp_out(builder, 23, s_rel.clone(), H_APP_LEAF);

        let cap_p1 = l(RSEL)
            + l(RSEL + 1)
            + l(RSEL + 2)
            + l(RSEL + 3)
            + l(RSEL + 5)
            + l(RSEL + 6)
            + l(RSEL + 11)
            + l(RSEL + 12)
            + l(RSEL + 14)
            + l(RSEL + 15)
            + l(RSEL + 17)
            + l(RSEL + 21)
            + l(RSEL + 24)
            + l(RSEL + 25)
            + l(RSEL + 26)
            + l(RSEL + 29)
            + l(RSEL + 30)
            + l(RSEL + 33)
            + l(RSEL + 35)
            + l(RSEL + 36);
        let hold_p1 = l(RSEL + 7) + l(RSEL + 8) + l(RSEL + 9);
        let cap_p2 = l(RSEL + 7) + l(RSEL + 19) + l(RSEL + 28) + l(RSEL + 34) * s_active.clone();
        let hold_p2 = sum_rsel(8, 16) + sum_rsel(20, 23) + l(RSEL + 29) + sum_rsel(35, SEG_ROWS - 1);
        let r34_nop = l(RSEL + 34) * s_nop.clone();
        let cap_p3 = l(RSEL + 9)
            + l(RSEL + 27) * s_lock.clone()
            + l(RSEL + 31) * s_rel.clone()
            + l(RSEL + 32) * s_reg.clone()
            + l(RSEL + 37) * s_rel.clone();
        let hold_p3 = sum_rsel(28, 33) + sum_rsel(38, SEG_ROWS - 1);
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(P_TMP1 + i));
            builder.when_first_row().assert_zero(l(P_TMP2 + i));
            builder.when_first_row().assert_zero(l(P_TMP3 + i));
            builder.when_transition().assert_eq(
                n(P_TMP1 + i),
                cap_p1.clone() * hp_out[i].clone() + hold_p1.clone() * l(P_TMP1 + i),
            );
            builder.when_transition().assert_eq(
                n(P_TMP2 + i),
                cap_p2.clone() * hp_out[i].clone()
                    + r34_nop.clone() * l(BD_IN + i)
                    + hold_p2.clone() * l(P_TMP2 + i),
            );
            builder.when_transition().assert_eq(
                n(P_TMP3 + i),
                cap_p3.clone() * hp_out[i].clone() + hold_p3.clone() * l(P_TMP3 + i),
            );
        }

        let eval_merkle_rail = |b: &mut AB,
                                bit_c: usize,
                                onode_c: usize,
                                nnode_c: usize,
                                sib_c: usize,
                                oin_c: usize,
                                nin_c: usize,
                                operm_c: usize,
                                nperm_c: usize,
                                idx_c: usize,
                                pow_c: usize| {
            let bit = l(bit_c);
            b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
            for i in 0..N2 {
                let sib = l(sib_c + i);
                let onode = l(onode_c + i);
                let nnode = l(nnode_c + i);
                b.assert_eq(l(oin_c + i), (one.clone() - bit.clone()) * onode.clone() + bit.clone() * sib.clone());
                b.assert_eq(l(oin_c + N2 + i), (one.clone() - bit.clone()) * sib.clone() + bit.clone() * onode);
                b.assert_eq(l(nin_c + i), (one.clone() - bit.clone()) * nnode.clone() + bit.clone() * sib.clone());
                b.assert_eq(l(nin_c + N2 + i), (one.clone() - bit.clone()) * sib + bit.clone() * nnode);
            }
            let oin: [AB::Expr; W2] = core::array::from_fn(|i| l(oin_c + i));
            let nin: [AB::Expr; W2] = core::array::from_fn(|i| l(nin_c + i));
            let _ = emit_perm(b, &self.c, oin, operm_c, &l);
            let _ = emit_perm(b, &self.c, nin, nperm_c, &l);

            let hold_gap = r30.clone() + r62.clone();
            for i in 0..N2 {
                let o_out = l(operm_c + pend_out(i));
                let n_out = l(nperm_c + pend_out(i));
                b.when_transition()
                    .assert_zero(merkle_active.clone() * (n(onode_c + i) - o_out));
                b.when_transition()
                    .assert_zero(merkle_active.clone() * (n(nnode_c + i) - n_out));
                b.when_transition()
                    .assert_zero(hold_gap.clone() * (n(onode_c + i) - l(onode_c + i)));
                b.when_transition()
                    .assert_zero(hold_gap.clone() * (n(nnode_c + i) - l(nnode_c + i)));
            }
            b.when_transition()
                .assert_zero(merkle_active.clone() * (n(idx_c) - l(idx_c) - bit.clone() * l(pow_c)));
            b.when_transition()
                .assert_zero(merkle_active.clone() * (n(pow_c) - l(pow_c) * AB::Expr::from(F::new(2))));
            b.when_transition().assert_zero(hold_gap.clone() * (n(idx_c) - l(idx_c)));
            b.when_transition().assert_zero(hold_gap * (n(pow_c) - l(pow_c)));

            let non_merkle = one.clone() - merkle_active.clone();
            b.assert_zero(non_merkle.clone() * bit);
            for i in 0..N2 {
                b.assert_zero(non_merkle.clone() * l(sib_c + i));
            }
        };

        eval_merkle_rail(
            builder, MA_BIT, MA_ONODE, MA_NNODE, MA_SIB, MA_OIN, MA_NIN, MA_OPERM, MA_NPERM, MA_IDX, MA_POW,
        );
        eval_merkle_rail(
            builder, MB_BIT, MB_ONODE, MB_NNODE, MB_SIB, MB_OIN, MB_NIN, MB_OPERM, MB_NPERM, MB_IDX, MB_POW,
        );

        builder.assert_zero((r0.clone() + r32.clone()) * l(MA_IDX));
        builder.assert_zero((r0.clone() + r32.clone()) * (l(MA_POW) - one.clone()));
        builder.assert_zero(half1_merkle.clone() * s_nop.clone() * l(MA_BIT));
        builder.assert_zero(half2_merkle.clone() * not_rel.clone() * l(MA_BIT));
        for i in 0..N2 {
            builder.assert_zero(half1_merkle.clone() * s_nop.clone() * l(MA_SIB + i));
            builder.assert_zero(half2_merkle.clone() * not_rel.clone() * l(MA_SIB + i));
            builder.assert_zero(r0.clone() * (l(MA_ONODE + i) - l(H_REG_OLD + i)));
            builder.assert_zero(r0.clone() * (l(MA_NNODE + i) - l(H_REG_NEW + i)));
            builder.assert_zero(r30.clone() * s_active.clone() * (l(MA_ONODE + i) - l(REG_IN + i)));
            builder.assert_zero(r30.clone() * bal_en.clone() * (l(MA_NNODE + i) - l(REG_OUT + i)));
            builder.assert_zero(r30.clone() * s_reg.clone() * (l(MA_NNODE + i) - l(MID_ROOT + i)));
            builder.assert_zero(r32.clone() * l(MA_ONODE + i));
            builder.assert_zero(r32.clone() * (l(MA_NNODE + i) - s_rel.clone() * l(H_APP_LEAF + i)));
            builder.assert_zero(r62.clone() * s_rel.clone() * (l(MA_ONODE + i) - l(MID_ROOT + i)));
            builder.assert_zero(r62.clone() * s_rel.clone() * (l(MA_NNODE + i) - l(NULL_OUT + i)));
        }
        builder.assert_zero(r62.clone() * s_rel.clone() * (l(MA_IDX) - l(ALLOC_IDX)));

        builder.assert_zero((r0.clone() + r32.clone()) * l(MB_IDX));
        builder.assert_zero((r0.clone() + r32.clone()) * (l(MB_POW) - one.clone()));
        builder.assert_zero(half1_merkle.clone() * not_cmp.clone() * l(MB_BIT));
        builder.assert_zero(half2_merkle.clone() * not_cmp.clone() * l(MB_BIT));
        for i in 0..N2 {
            builder.assert_zero(half1_merkle.clone() * not_cmp.clone() * l(MB_SIB + i));
            builder.assert_zero(half2_merkle.clone() * not_cmp.clone() * l(MB_SIB + i));
            builder.assert_zero(r0.clone() * (l(MB_ONODE + i) - s_rel.clone() * l(H_NLO_OLD + i)));
            builder.assert_zero(
                r0.clone()
                    * (l(MB_NNODE + i)
                        - s_reg.clone() * l(H_APP_LEAF + i)
                        - s_rel.clone() * l(H_NLO_NEW + i)),
            );
            builder.assert_zero(r30.clone() * s_reg.clone() * (l(MB_ONODE + i) - l(MID_ROOT + i)));
            builder.assert_zero(r30.clone() * s_reg.clone() * (l(MB_NNODE + i) - l(REG_OUT + i)));
            builder.assert_zero(r30.clone() * s_rel.clone() * (l(MB_ONODE + i) - l(NULL_IN + i)));
            builder.assert_zero(r30.clone() * s_rel.clone() * (l(MB_NNODE + i) - l(MID_ROOT + i)));
            builder.assert_zero(r32.clone() * (l(MB_ONODE + i) - cmp_en.clone() * l(PREV_LEAF + i)));
            builder.assert_zero(r32.clone() * l(MB_NNODE + i));
            builder.assert_zero(r62.clone() * cmp_en.clone() * (l(MB_ONODE + i) - l(MID_ROOT + i)));
        }
        builder.assert_zero(r30.clone() * s_reg.clone() * (l(MB_IDX) - l(ALLOC_IDX)));
        builder.assert_zero(r62.clone() * cmp_en.clone() * (l(MB_IDX) + one.clone() - l(ALLOC_IDX)));

        let r12 = l(RSEL + 12);
        let r24 = l(RSEL + 24);
        let cmp_shift = sum_rsel(0, 11) + sum_rsel(12, 23) + sum_rsel(24, 35);
        let cmp_idle = sum_rsel(36, SEG_ROWS);

        for i in 0..N2 {
            builder.assert_zero(r0.clone() * (l(SH_A + i) - cmp_en.clone() * l(LOW_KEY + i)));
            builder.assert_zero(
                r0.clone()
                    * (l(SH_B + i)
                        - s_reg.clone() * l(CHAIN_ID + i)
                        - s_rel.clone() * l(H_NKEY + i)),
            );
            builder.assert_zero(
                r12.clone()
                    * (l(SH_A + i)
                        - s_reg.clone() * l(CHAIN_ID + i)
                        - s_rel.clone() * l(H_NKEY + i)),
            );
            builder.assert_zero(
                r12.clone()
                    * (l(SH_B + i)
                        - s_reg.clone() * l(REG_NEXT_VAL + i)
                        - s_rel.clone() * l(NULL_NEXT_VAL + i)),
            );
            builder.assert_zero(r24.clone() * l(SH_A + i));
            builder.assert_zero(r24.clone() * (l(SH_B + i) - cmp_en.clone() * l(PREV_LEAF + i)));
            builder.assert_zero(cmp_idle.clone() * l(SH_A + i));
            builder.assert_zero(cmp_idle.clone() * l(SH_B + i));
            if i == 0 {
                builder.when_transition().assert_zero(cmp_shift.clone() * n(SH_A));
                builder.when_transition().assert_zero(cmp_shift.clone() * n(SH_B));
            } else {
                builder
                    .when_transition()
                    .assert_zero(cmp_shift.clone() * (n(SH_A + i) - l(SH_A + i - 1)));
                builder
                    .when_transition()
                    .assert_zero(cmp_shift.clone() * (n(SH_B + i) - l(SH_B + i - 1)));
            }
        }

        let cmp_rows = sum_rsel(0, 36);
        let in_bw = sum_rsel(36, 40);
        let not_bw = one.clone() - in_bw.clone();
        let bit_idle = sum_rsel(40, SEG_ROWS);

        let a_limb = l(SH_A + N2 - 1);
        let b_limb = l(SH_B + N2 - 1);
        let mut a_lo = AB::Expr::zero();
        let mut a_hi = AB::Expr::zero();
        let mut a_low24 = AB::Expr::zero();
        let mut a_top7 = AB::Expr::zero();
        let mut b_lo = AB::Expr::zero();
        let mut b_hi = AB::Expr::zero();
        let mut b_low24 = AB::Expr::zero();
        let mut b_top7 = AB::Expr::zero();
        let mut d_lo = AB::Expr::zero();
        let mut d_hi = AB::Expr::zero();

        for j in 0..LB {
            let aj = l(CA_BITS + j);
            let bj = l(CB_BITS + j);
            let dj = l(CD_BITS + j);
            builder.assert_zero(aj.clone() * (aj.clone() - one.clone()));
            builder.assert_zero(bj.clone() * (bj.clone() - one.clone()));
            builder.assert_zero(dj.clone() * (dj.clone() - one.clone()));
            builder.assert_zero(bit_idle.clone() * aj.clone());
            builder.assert_zero(bit_idle.clone() * bj.clone());
            builder.assert_zero(bit_idle.clone() * dj.clone());
            if j < 16 {
                let w = AB::Expr::from(F::new(1u32 << j));
                a_lo += aj.clone() * w.clone();
                b_lo += bj.clone() * w.clone();
                d_lo += dj * w;
            } else {
                let w = AB::Expr::from(F::new(1u32 << (j - 16)));
                a_hi += aj.clone() * w.clone();
                b_hi += bj.clone() * w.clone();
                d_hi += dj * w;
            }
            if j < 24 {
                a_low24 += aj;
                b_low24 += bj;
            } else {
                let hw = AB::Expr::from(F::new(1u32 << (j - 24)));
                a_top7 += aj * hw.clone();
                b_top7 += bj * hw;
            }
        }
        for j in 16..29 {
            builder.assert_zero(in_bw.clone() * l(CD_BITS + j));
        }

        let p16 = AB::Expr::from(F::new(1u32 << 16));
        builder.assert_zero(cmp_rows.clone() * (a_lo.clone() + a_hi.clone() * p16.clone() - a_limb.clone()));
        builder.assert_zero(cmp_rows.clone() * (b_lo.clone() + b_hi.clone() * p16.clone() - b_limb.clone()));

        let high_max = AB::Expr::from(F::new(HIGH_MAX));
        let check_canon = |b: &mut AB, maxc: usize, invc: usize, top7: AB::Expr, low24: AB::Expr| {
            let is_max = l(maxc);
            let inv = l(invc);
            b.assert_zero(is_max.clone() * (is_max.clone() - one.clone()));
            b.assert_zero(cmp_idle.clone() * is_max.clone());
            b.assert_zero(cmp_idle.clone() * inv.clone());
            let d = top7 - high_max.clone();
            b.assert_zero(cmp_rows.clone() * is_max.clone() * d.clone());
            b.assert_zero(cmp_rows.clone() * (d * inv - (one.clone() - is_max.clone())));
            b.assert_zero(cmp_rows.clone() * is_max * low24);
        };
        check_canon(builder, C_MAXA, C_INVA, a_top7, a_low24);
        check_canon(builder, C_MAXB, C_INVB, b_top7, b_low24);

        let c_lt = l(C_LT);
        let c_bor = l(C_BORROW);
        let c_eq = l(C_EQ);
        let c_invab = l(C_INVAB);
        builder.assert_zero(c_lt.clone() * (c_lt.clone() - one.clone()));
        builder.assert_zero(c_bor.clone() * (c_bor.clone() - one.clone()));
        builder.assert_zero(c_eq.clone() * (c_eq.clone() - one.clone()));
        builder.assert_zero(cmp_idle.clone() * c_lt.clone());
        builder.assert_zero(cmp_idle.clone() * c_bor.clone());
        builder.assert_zero(cmp_idle.clone() * c_eq.clone());
        builder.assert_zero(cmp_idle.clone() * c_invab.clone());

        let x_lo = c_lt.clone() * a_lo.clone() + (one.clone() - c_lt.clone()) * b_lo.clone();
        let y_lo = c_lt.clone() * b_lo.clone() + (one.clone() - c_lt.clone()) * a_lo.clone();
        let x_hi = c_lt.clone() * a_hi.clone() + (one.clone() - c_lt.clone()) * b_hi.clone();
        let y_hi = c_lt.clone() * b_hi.clone() + (one.clone() - c_lt.clone()) * a_hi.clone();
        builder.assert_zero(cmp_rows.clone() * (x_lo + c_lt.clone() + d_lo.clone() - y_lo - c_bor.clone() * p16.clone()));
        builder.assert_zero(cmp_rows.clone() * (x_hi + c_bor + d_hi - y_hi));

        let ab_diff = a_limb - b_limb.clone();
        builder.assert_zero(cmp_rows.clone() * c_eq.clone() * ab_diff.clone());
        builder.assert_zero(cmp_rows.clone() * (ab_diff * c_invab - (one.clone() - c_eq.clone())));

        let c_dec = l(C_DEC);
        let c_res = l(C_RES);
        let c_dec_next = l(C_DEC_NEXT);
        let c_res_next = l(C_RES_NEXT);
        builder.assert_eq(
            c_dec_next.clone(),
            c_dec.clone() + (one.clone() - c_dec.clone()) * (one.clone() - c_eq),
        );
        builder.assert_eq(
            c_res_next.clone(),
            c_res.clone() + (one.clone() - c_dec.clone()) * c_lt,
        );

        let c_bz = l(C_BZ);
        let c_binv = l(C_BINV);
        let c_ballz = l(C_BALLZ);
        let c_ballz_next = l(C_BALLZ_NEXT);
        let c_win2_ok = l(C_WIN2_OK);
        builder.assert_zero(c_bz.clone() * (c_bz.clone() - one.clone()));
        builder.assert_zero(cmp_idle.clone() * c_bz.clone());
        builder.assert_zero(cmp_idle.clone() * c_binv.clone());
        builder.assert_zero(cmp_rows.clone() * c_bz.clone() * b_limb.clone());
        builder.assert_zero(cmp_rows * (b_limb * c_binv - (one.clone() - c_bz.clone())));
        builder.assert_eq(c_ballz_next.clone(), c_ballz.clone() * c_bz);
        builder.assert_eq(
            c_win2_ok.clone(),
            c_ballz_next.clone() + (one.clone() - c_ballz_next.clone()) * c_res_next.clone(),
        );

        let win_starts = r0.clone() + r12.clone() + r24.clone() + cmp_idle.clone();
        builder.assert_zero(win_starts.clone() * c_dec);
        builder.assert_zero(win_starts * c_res);
        builder.assert_zero((r0 + r24 + cmp_idle) * c_ballz.clone());
        builder.assert_zero(r12 * (c_ballz - one.clone()));

        builder
            .when_transition()
            .assert_zero(cmp_shift.clone() * (n(C_DEC) - c_dec_next));
        builder
            .when_transition()
            .assert_zero(cmp_shift.clone() * (n(C_RES) - c_res_next.clone()));
        builder
            .when_transition()
            .assert_zero(cmp_shift * (n(C_BALLZ) - c_ballz_next));

        builder.assert_zero(l(RSEL + 11) * cmp_en.clone() * (one.clone() - c_res_next.clone()));
        builder.assert_zero(l(RSEL + 23) * cmp_en.clone() * (one.clone() - c_win2_ok));
        builder.assert_zero(l(RSEL + 35) * cmp_en * (one.clone() - c_res_next));

        let ol_v = a_lo;
        let nl_v = b_lo;
        let ml_v = d_lo;
        let sl_v = a_hi + l(CD_BITS + 30) * AB::Expr::from(F::new(1u32 << 15));
        let net_v = b_hi + l(CD_BITS + 29) * AB::Expr::from(F::new(1u32 << 15));

        for k in 0..4 {
            let rk = l(RSEL + 36 + k);
            builder.assert_zero(rk.clone() * (ol_v.clone() - l(BAL_OLD + k)));
            builder.assert_zero(rk.clone() * (nl_v.clone() - l(BAL_NEW + k)));
            if k == 0 {
                builder.assert_zero(rk.clone() * (ml_v.clone() - l(AMT_LO)));
                builder.assert_zero(rk * (net_v.clone() - l(NET_LO)));
            } else if k == 1 {
                builder.assert_zero(rk.clone() * (ml_v.clone() - l(AMT_HI)));
                builder.assert_zero(rk * (net_v.clone() - l(NET_HI)));
            } else {
                builder.assert_zero(rk.clone() * ml_v.clone());
                builder.assert_zero(rk * net_v.clone());
            }
        }

        let bw_c_in = l(BW_C_IN);
        let bw_c_out = l(BW_C_OUT);
        let bw_cc_in = l(BW_CC_IN);
        let bw_cc_out = l(BW_CC_OUT);
        builder.assert_zero(bw_c_in.clone() * (bw_c_in.clone() - one.clone()));
        builder.assert_zero(bw_c_out.clone() * (bw_c_out.clone() - one.clone()));
        builder.assert_zero(bw_cc_in.clone() * (bw_cc_in.clone() - one.clone()));
        builder.assert_zero(bw_cc_out.clone() * (bw_cc_out.clone() - one.clone()));

        let r36 = l(RSEL + 36);
        let r37 = l(RSEL + 37);
        let r39 = l(RSEL + 39);

        builder.assert_zero(r36.clone() * bw_c_in.clone());
        builder.assert_zero(r39 * bw_c_out.clone());
        builder.assert_zero(not_bw.clone() * bw_c_in.clone());
        builder.assert_zero(not_bw * bw_c_out.clone());
        builder
            .when_transition()
            .assert_zero(sum_rsel(36, 39) * (n(BW_C_IN) - bw_c_out.clone()));

        builder.assert_zero(not_bal.clone() * bw_c_in.clone());
        builder.assert_zero(not_bal * bw_c_out.clone());
        let bx = s_lock.clone() * ol_v.clone() + s_rel.clone() * nl_v.clone();
        let by = s_lock * nl_v + s_rel.clone() * ol_v;
        builder.assert_zero(
            in_bw.clone()
                * (bx + bal_en * ml_v.clone() + bw_c_in - by - bw_c_out * p16.clone()),
        );

        let cap_limbs = u64_to_u16_limbs::<2>(MAX_RELEASE_AMOUNT);
        let cap_l = r36.clone() * AB::Expr::from(F::new(cap_limbs[0]))
            + r37.clone() * AB::Expr::from(F::new(cap_limbs[1]));
        let not_cap_rows = one.clone() - r36.clone() - r37.clone();
        builder.assert_zero(r36.clone() * bw_cc_in.clone());
        builder.assert_zero(r37 * bw_cc_out.clone());
        builder.assert_zero(not_cap_rows.clone() * bw_cc_in.clone());
        builder.assert_zero(not_cap_rows * bw_cc_out.clone());
        builder
            .when_transition()
            .assert_zero(r36 * (n(BW_CC_IN) - bw_cc_out.clone()));
        builder.assert_zero(
            in_bw * (s_rel.clone() * ml_v + sl_v + bw_cc_in - bw_cc_out * p16) - s_rel * cap_l,
        );

        {
            let table = fork_pair_table();
            let recon = |b: &mut AB, base: usize, nbits: usize| -> AB::Expr {
                let mut acc = AB::Expr::zero();
                for k in 0..nbits {
                    let bit = l(base + k);
                    b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
                    acc += bit * AB::Expr::from_canonical_u32(1 << k);
                }
                acc
            };
            let mut onehot = AB::Expr::zero();
            for i in 0..FD_PAIRS {
                let sel = l(FD_SEL + i);
                builder.assert_zero(sel.clone() * (sel.clone() - one.clone()));
                onehot += sel;
            }
            builder.assert_zero(onehot - one.clone());

            let e = recon(builder, FD_EB, FD_SLACK_BITS);
            builder.assert_zero(e - l(FD_E));
            let g = recon(builder, FD_GB, FD_SLACK_BITS);
            builder.assert_zero(g - l(FD_G));
            for lane in 0..2 {
                let d = recon(builder, FD_DB + 16 * lane, 16);
                builder.assert_zero(d - l(FD_D + lane));
            }
            let hb = recon(builder, FD_HB, FD_SLACK_BITS);
            builder.assert_zero(
                hb.clone()
                    - pi[PI_HEIGHT].clone()
                    - pi[PI_HEIGHT + 1].clone() * AB::Expr::from_canonical_u32(1 << 16),
            );

            for (i, &(net, h_i, f_i, next)) in table.iter().enumerate() {
                let sel = l(FD_SEL + i);
                builder.assert_zero(
                    sel.clone() * (hb.clone() - AB::Expr::from_canonical_u64(h_i) - l(FD_E)),
                );
                if let Some(nh) = next {
                    builder.assert_zero(
                        sel.clone()
                            * (AB::Expr::from_canonical_u64(nh) - one.clone() - hb.clone() - l(FD_G)),
                    );
                }
                let _ = (net, f_i);
            }
            for lane in 0..2 {
                let shift = 16 * lane;
                let mut d_sum = AB::Expr::zero();
                let mut n_sum = AB::Expr::zero();
                for (i, &(net, _, f_i, _)) in table.iter().enumerate() {
                    let sel = l(FD_SEL + i);
                    d_sum += sel.clone() * AB::Expr::from_canonical_u32((f_i >> shift) & 0xFFFF);
                    n_sum += sel * AB::Expr::from_canonical_u32((net >> shift) & 0xFFFF);
                }
                builder.assert_zero(l(FD_D + lane) - d_sum);
                builder.assert_zero(pi[PI_NETWORK + lane].clone() - n_sum);
            }
        }
    }
}
