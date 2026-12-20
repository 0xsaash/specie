//! Generates the versioned conformance export (`conformance/*.json`), the machine-readable
//! face of the spec that the node vendors at a pinned commit.
//! One source feeds two consumers: this crate's tests and the node's tests. CI regenerates the
//! export and runs `git diff --exit-code`, so drift between the reference implementation and the
//! export is caught.
//!
//! Usage: cargo run --release --bin gen_conformance [-- <out_dir>]   (default ../../conformance)

use std::fs;
use std::path::PathBuf;

use p3_field::PrimeField32;
use p3_uni_stark::{prove, verify};
use sha2::{Digest, Sha256};

use specie_prover::difficulty;
use specie_prover::header::{self, off, payload_root, Header};
use specie_prover::mmr::{add_work, work_from_target};
use specie_prover::hash::A_MAX;
use specie_prover::state_machine::{
    base_fee_next, sec_fee, EMISSION_INITIAL, F_FEE, FLOOR, HALVING_INTERVAL, MAX_INPUTS,
    MAX_OUTPUTS, MAX_RELEASE_AMOUNT,
    TARGET_LOAD, TARGET_PAYLOAD,
};
use specie_prover::poseidon2::{Consts, Word, F};
use specie_prover::poseidon2_w24::{Consts24, Word12, hash_two_n12, ZERO12, HF2, PR2, W2};
use specie_prover::ring_w24::{RING_DEPTH, RING_SLOTS};
use specie_prover::indexed_tree_w24 as indexed_tree;
use specie_prover::tx_wire::{self, WireInput, WireOutput, WireTx};

const _: () = assert!(
    specie_prover::poseidon2_w24::W2 == 24
        && specie_prover::poseidon2_w24::N2 == 12
        && specie_prover::xmss_w24::DOM_TREE == 0x584d5353,
    "digest_width/digest_limbs/dom_tree JSON literals in gen_conformance drifted from their consts",
);

const UNITS_PER_COIN: u64 = 1_000_000;

// EXPORT_VERSION 120 (circuit-rebake 2026-12-16):
//   mainnet fold VK e1582045e24bfd72a414ce0948d380df28c267569a03d452fb0df5c2c771830f
//     (supersedes 9582f9fbbe396463…)
//   regtest fold VK 060db0266c21b2bc11541edb35824ac6e33112934b27bb5d7140ac9e4d7eb67e
//   NODE IMPACT: C-ABI accept takes network_id; verifier snapshot rotated;
//     consensus_constants.h unchanged.
//   BLOCK AIR: block_tx24 fingerprint content=528c43630a51e1b4 unchanged vs parent.
//   Bridge-block AIR and burn-attest fold circuit moved (A6 domain-bound burns;
//     nonzero chain id).
//
// EXPORT_VERSION 121 (bake line 2026-12-19):
//   mainnet fold VK 88b1534cc8c88aece467a6ebe4acd9c1f55216bd8b6db10364ce7795ede7e5ad
//     (supersedes e1582045e24bfd72…)
//   regtest fold VK 4277a3ecc342f4ca672dbd9a9a5d82ac20900cc7ce3cec56f1f3ae11d0e679b3
//     (supersedes 060db0266c21b2bc…)
//   NODE IMPACT: rung-1 recursion profile (23 challenges, 59 outer and 62 inner
//     queries); embedded fold VKs and release profile pin rotated; release
//     envelope width and public-input count in consensus_constants.h re-derived
//     (936 / 57).
//   BLOCK AIR: block_tx24 fingerprint content=5e25b0cb7bc5e24e moved vs parent
//     528c43630a51e1b4 (last-row lock and register tx-end gates, +2 constraints).
//   Bridge AIR moved (in-order batch-slot partition).
const EXPORT_VERSION: u32 = 121;
// spec: def:nbits, def:releaseleaf
const SPEC_VERSION: &str = "1.7";
const RULES_VERSION: u32 = specie_prover::header::RULES_VERSION;

use specie_prover::poseidon2_w24::hexw as word_hex12;
use specie_prover::tx_wire::word_to_bytes_12 as word_bytes12;
fn sha256(b: &[u8]) -> [u8; 32] { let mut h = Sha256::new(); h.update(b); h.finalize().into() }
// spec: def:powdigest
fn r48(h: [u8; 32]) -> [u8; 48] {
    let mut x = [0u8; 48];
    x[..32].copy_from_slice(&h);
    x[32..].copy_from_slice(&h[..16]);
    for i in 0..12 {
        let v = u32::from_le_bytes(x[i * 4..i * 4 + 4].try_into().unwrap()) & 0x7EFF_FFFF;
        x[i * 4..i * 4 + 4].copy_from_slice(&v.to_le_bytes());
    }
    x
}

fn parameter_digest24(c: &Consts24) -> String {
    let mut bytes = Vec::new();
    for k in 0..HF2 { for i in 0..W2 { bytes.extend_from_slice(&c.beg[k][i].as_canonical_u32().to_le_bytes()); } }
    for k in 0..PR2 { bytes.extend_from_slice(&c.part[k].as_canonical_u32().to_le_bytes()); }
    for k in 0..HF2 { for i in 0..W2 { bytes.extend_from_slice(&c.end[k][i].as_canonical_u32().to_le_bytes()); } }
    header::hex(&sha256(&bytes))
}

/// A minimum-sized lock against a registry with one registered chain and its sentinel.
fn bridge_lock_kats(c: &Consts24) -> String {
    use specie_prover::registry_w24::{word_of, Registry, RegistryError};
    use specie_prover::state_machine::MIN_LOCK_AMOUNT;

    let mut registry = Registry::seeded();
    let mut chain = ZERO12;
    chain[11] = F::new(73);
    let anchor = word_of(42);
    let index = registry.register(&chain, &anchor).unwrap();
    let before = registry.root(c);
    assert_eq!(registry.credit(&ZERO12, MIN_LOCK_AMOUNT), Err(RegistryError::NotRegistered));
    let after_rejection = registry.root(c);
    assert_eq!(after_rejection, before);
    registry.credit(&chain, MIN_LOCK_AMOUNT).unwrap();

    let limbs = |word: Word12| word.map(|x| x.as_canonical_u32());
    let kat = serde_json::json!({
        "spec_version": SPEC_VERSION,
        "amount": MIN_LOCK_AMOUNT,
        "anchor_genesis": limbs(anchor),
        "pre_root": word_hex12(&before),
        "reserved": { "chain_id": limbs(ZERO12), "reject": "BridgeLockUnregisteredChain",
                      "post_root": word_hex12(&after_rejection) },
        "registered": { "chain_id": limbs(chain), "slot": index,
                        "post_root": word_hex12(&registry.root(c)) },
    });
    serde_json::to_string_pretty(&kat).unwrap() + "\n"
}

fn main() {
    let out = PathBuf::from(std::env::args().nth(1).unwrap_or_else(|| "../../conformance".into()));
    fs::create_dir_all(&out).unwrap();
    let c24 = Consts24::frozen();
    fs::write(out.join("bridge_lock_kats.json"), bridge_lock_kats(&c24)).unwrap();
    let rg24 = specie_prover::indexed_tree_w24::IndexedTree::new(c24.clone()).root();
    let qg24 = specie_prover::ring_w24::q_genesis(&c24);
    let brg24 = specie_prover::hash::bridge_root_12(
        &c24,
        &specie_prover::registry_w24::Registry::seeded().root(&c24),
        &specie_prover::nullifier_w24::Nullifier::seeded().root(&c24),
        &ZERO12,
    );

    let reject_reasons_json = specie_prover::state_machine::REJECT_REASONS
        .iter()
        .enumerate()
        .map(|(i, r)| format!("{{ \"ordinal\": {i}, \"name\": \"{}\" }}", specie_prover::state_machine::reject_reason_name(r)))
        .collect::<Vec<_>>()
        .join(",\n    ");
    let block_rejects_json = specie_prover::state_machine::BLOCK_REJECTS
        .iter()
        .enumerate()
        .map(|(i, b)| format!("{{ \"ordinal\": {i}, \"name\": \"{}\" }}", specie_prover::state_machine::block_reject_name(b)))
        .collect::<Vec<_>>()
        .join(",\n    ");
    let consts = format!(
        r#"{{
  "spec_version": "{spec}",
  "rules_version": {rules},
  "max_inputs": {maxin},
  "max_outputs": {maxout},
  "units_per_coin": {upc},
  "a_max": {amax},
  "field_prime": {fp},
  "field_prime_hex": "0x{fp:08x}",
  "f_fee_units": {ffee},
  "floor_units": {floor},
  "max_release_amount_units": {maxrel},
  "emission_initial_units": {emi},
  "halving_interval_blocks": {halv},
  "block_interval_seconds": {bint},
  "asert_halflife_seconds": {ahl},
  "tree_depth": {depth},
  "capacity": {cap},
  "reject_taxonomy": [ "Ok", "CommitmentIsEmpty", "InputNotInState", "CapacityExhausted", "IndexOutOfRange", "InputSlotMismatch", "InputSlotConsumed", "OutputSlotOccupied" ],
  "reject_reasons": [
    {rr}
  ],
  "block_rejects": [
    {br}
  ],
  "ring_slots": {rslots},
  "ring_depth": {rdepth},
  "coinbase_maturity_blocks": {rslots},
  "header_bytes": {hlen},
  "prefix_bytes": {plen},
  "pow_dom": {dompow},
  "pow_dom_outer": {domouter},
  "pow_words": {poww},
  "pow_limbs": {powl},
  "pow_digest_bytes": {powdb},
  "aggregate_consensus": {{
    "agg_lag": {agglag},
    "max_agg_size": {maxagg},
    "sig_classes": {sigcls},
    "seg_per_sig_equiv": {spse},
    "top_sig_class": {topx}
  }},
  "header_offsets": {{ "n_version": {o_v}, "hash_prev_block": {o_p}, "payload_root": {o_pr}, "n_time": {o_t}, "n_bits": {o_b}, "n_nonce": {o_n}, "state_root": {o_s}, "rules_version": {o_rv}, "extra_nonce": {o_en}, "ring_root": {o_rr}, "execution_root": {o_er}, "bridge_root": {o_br}, "base_fee": {o_bf} }},
  "fee_model": {{
    "target_payload_bytes": {tpay},
    "base_fee_max_change_denom": {bden},
    "base_fee_genesis": {bgen},
    "base_fee_max": {bmax},
    "hist_peaks": {hpk},
    "hist_max_height": {hmx},
    "dom_hist_leaf": "0x{dhl:08x}", "dom_hist_node": "0x{dhn:08x}", "dom_hist_bag": "0x{dhb:08x}",
    "vsize_ref": {vref},
    "wire_sig_len": {wsig},
    "sec_fee_bps_by_epoch": [{sbeps}],
    "sec_fee_bps_terminal": {sbmax}
  }},
  "signature": {{
    "scheme": "XMSS-over-onetime-WOTS-Poseidon2-w24",
    "tree_height": {xh},
    "signatures_per_address": {xcap},
    "wots_w": {xw},
    "wots_chain_len": {xl},
    "wots_chains": {xch},
    "kp_seed_elems": {xkps},
    "kp_tree_elems": {xkpt},
    "auth_path_nodes": {xauth},
    "wots_prefix_bytes": {xpre},
    "sig_bytes": {xsig},
    "dom_tree": "0x584d5353"
  }},
  "digest_width": 24,
  "digest_limbs": 12,
  "dom_last_output": "0x{dlo:08x}",
  "r_genesis": "{rg}",
  "q_genesis": "{qg}",
  "bridge_root_genesis": "{brg}",
  "parameter_digest_sha256": "{pd}",
  "bridge": {{
    "tx_version_bridge_lock": {txv2},
    "tx_version_bridge_register": {txvreg},
    "op_input_delete": {opdel},
    "op_output_insert": {opout},
    "op_coinbase_insert": {opcb},
    "op_bridge_lock_reserve": {opbb},
    "op_bridge_release": {oprel},
    "op_bridge_register": {opreg},
    "dom_bridge_mint": "0x{dbm:08x}",
    "bridge_tag_ascii": "SpecieBridge",
    "bridge_tag_hex": "{btag}",
    "bridge_maturity_headers": 128
  }},
  "registration": {{
    "registration_fee_units": {regfee},
    "max_bridge_proofs": {mbp},
    "max_release_batches": {mrb},
    "min_lock_amount_units": {mla},
    "dom_burn_batch": "0x{dbb:08x}",
    "anchor_window": {aw},
    "dom_vk_commit": "0x564b434d",
    "envelope_conformance": {{
      "supported_envelope_versions": [{esev}],
      "release_trace_width": {erw},
      "release_num_pis": {ern},
      "min_log_blowup": {emlb},
      "min_num_queries": {emnq},
      "min_pow_bits": {empb}
    }}
  }},
  "max_payload_bytes": {mpay},
  "body_framing_bytes": {bfb},
  "coinbase_output_vbytes": {cov},
  "release_vbytes": {rvb},
  "genesis_constants": {{
    "max_target_compact": "~2^232, exact value set at genesis",
    "t_genesis": "set at genesis"
  }}
}}
"#,
        spec = SPEC_VERSION, rules = RULES_VERSION, maxin = MAX_INPUTS, maxout = MAX_OUTPUTS,
        depth = indexed_tree::DEPTH, cap = indexed_tree::CAPACITY,
        amax = A_MAX, fp = tx_wire::P, ffee = F_FEE, floor = FLOOR, maxrel = MAX_RELEASE_AMOUNT, emi = EMISSION_INITIAL, halv = HALVING_INTERVAL,
        bint = difficulty::INTERVAL_SECONDS, ahl = difficulty::HALFLIFE_SECONDS,
        upc = UNITS_PER_COIN,
        rslots = RING_SLOTS, rdepth = RING_DEPTH, hlen = header::HEADER_LEN, plen = header::PREFIX_LEN,
        dompow = header::DOM_POW, domouter = header::DOM_POW_OUTER,
        poww = header::POW_WORDS, powl = header::POW_LIMBS,
        powdb = header::POW_DIGEST_LEN,
        agglag = specie_prover::state_machine::AGG_LAG, maxagg = 524_288u32,
        topx = specie_prover::state_machine::TOP_SIG_CLASS,
        sigcls = format!("{:?}", specie_prover::state_machine::SIG_CLASSES),
        spse = specie_prover::state_machine::SEG_PER_SIG_EQUIV,
        o_v = off::N_VERSION, o_p = off::HASH_PREV, o_pr = off::PAYLOAD_ROOT, o_t = off::N_TIME,
        o_b = off::N_BITS, o_n = off::N_NONCE, o_s = off::STATE_ROOT,
        o_rv = off::RULES_VERSION, o_en = off::EXTRA_NONCE, o_rr = off::RING_ROOT,
        o_er = off::EXECUTION_ROOT, o_br = off::BRIDGE_ROOT, o_bf = off::BASE_FEE,
        tpay = specie_prover::state_machine::TARGET_PAYLOAD,
        mpay = specie_prover::state_machine::MAX_PAYLOAD,
        bfb = specie_prover::state_machine::BODY_FRAMING_BYTES,
        cov = specie_prover::state_machine::COINBASE_OUTPUT_VBYTES,
        rvb = specie_prover::state_machine::RELEASE_VBYTES,
        bden = specie_prover::state_machine::BASE_FEE_MAX_CHANGE_DENOM,
        bgen = specie_prover::state_machine::BASE_FEE_GENESIS,
        bmax = specie_prover::state_machine::BASE_FEE_MAX,
        hpk = specie_prover::history_w24::HIST_PEAKS,
        hmx = specie_prover::history_w24::HIST_MAX_HEIGHT,
        dhl = specie_prover::hash::DOM_HIST_LEAF, dhn = specie_prover::hash::DOM_HIST_NODE, dhb = specie_prover::hash::DOM_HIST_BAG,
        vref = specie_prover::state_machine::VSIZE_REF,
        xh = specie_prover::xmss_w24::H,
        xcap = 1u64 << specie_prover::xmss_w24::H,
        xw = specie_prover::wots_w24::WW,
        xl = specie_prover::wots_w24::L,
        xch = specie_prover::wots_w24::CHAINS,
        xkps = specie_prover::wots_w24::KP,
        xkpt = specie_prover::xmss_w24::KP,
        xauth = specie_prover::xmss_w24::H,
        xpre = specie_prover::xmss_sig::WOTS_PREFIX_BYTES,
        xsig = specie_prover::xmss_sig::XMSS_SIG_BYTES,
        wsig = specie_prover::state_machine::WIRE_SIG_LEN,
        sbmax = specie_prover::state_machine::SEC_FEE_BPS_MAX,
        sbeps = specie_prover::state_machine::SEC_FEE_BPS.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(", "),
        rg = word_hex12(&rg24), qg = word_hex12(&qg24), brg = word_hex12(&brg24), pd = parameter_digest24(&c24),
        txv2 = tx_wire::TX_VERSION_V2, opbb = specie_prover::exec_root::OP_BRIDGE_LOCK_RESERVE,
        opdel = specie_prover::exec_root::OP_INPUT_DELETE,
        opout = specie_prover::exec_root::OP_OUTPUT_INSERT,
        opcb = specie_prover::exec_root::OP_COINBASE_INSERT,
        txvreg = tx_wire::TX_VERSION_V3,
        oprel = specie_prover::exec_root::OP_BRIDGE_RELEASE_INSERT,
        opreg = specie_prover::exec_root::OP_BRIDGE_REGISTER_INSERT,
        dbm = specie_prover::hash::DOM_BRIDGE_MINT, btag = header::hex(b"SpecieBridge"),
        dlo = specie_prover::digest_w24::DOM_LAST_OUTPUT,
        regfee = specie_prover::bridge_register::REGISTRATION_FEE,
        esev = specie_prover::bridge_register::SUPPORTED_ENVELOPE_VERSIONS
            .iter().map(|v| v.to_string()).collect::<Vec<_>>().join(","),
        erw = specie_prover::bridge_verify::BATCH_WIDTH as u32,
        ern = specie_prover::bridge_verify::BATCH_WRAP_NUM_PIS as u32,
        emlb = specie_prover::config::PROD_LOG_BLOWUP as u32,
        emnq = specie_prover::config::PROD_NUM_QUERIES as u32,
        empb = specie_prover::config::PROD_POW_BITS as u32,
        mbp = specie_prover::registry_w24::MAX_BRIDGE_PROOFS,
        mrb = specie_prover::registry_w24::MAX_RELEASE_BATCHES,
        mla = specie_prover::state_machine::MIN_LOCK_AMOUNT,
        dbb = specie_prover::bridge_verify::DOM_BURN_BATCH,
        aw = specie_prover::registry_w24::ANCHOR_WINDOW_LAUNCH,
        rr = reject_reasons_json, br = block_rejects_json,
    );
    fs::write(out.join("consensus_constants.json"), consts).unwrap();
    if std::env::args().nth(2).as_deref() == Some("--constants-only") {
        return;
    }

    let mk = |name: &str, expect: &str, h: &Header| -> String {
        let bytes = h.serialize();
        let target = header::target_from_nbits(h.n_bits).map(|t| header::hex(&t)).unwrap_or_else(|| "INVALID".into());
        let (identifier, powd) = match h.pow_digest(&c24) {
            Some(d) => (header::hex(&h.id()), header::hex(&header::pow_digest_bytes(&d))),
            None => ("NONE".to_string(), "NONE".to_string()),
        };
        format!(
            "    {{ \"name\": \"{}\", \"expect\": \"{}\", \"n_bits\": \"0x{:08x}\", \"header_hex\": \"{}\", \"identifier\": \"{}\", \"pow_digest\": \"{}\", \"prefix_sha256\": \"{}\", \"decoded_target\": \"{}\" }}",
            name, expect, h.n_bits, header::hex(&bytes), identifier, powd,
            header::hex(&sha256(&h.prefix())), target,
        )
    };
    let base = |n_bits: u32, prev: [u8; 32], state: [u8; 48], nonce: u32, extra: u64| {
        Header {
            n_version: header::FORMAT_VERSION, hash_prev: prev, payload_root: sha256(b"Specie/payloadRoot/poc"),
            n_time: 1_700_000_000, n_bits, n_nonce: nonce, state_root: state,
            rules_version: RULES_VERSION, extra_nonce: extra,
            ring_root: r48(sha256(b"Specie/ringRoot/poc")), execution_root: r48(sha256(b"Specie/executionRoot/poc")),
            bridge_root: r48(sha256(b"Specie/bridgeRoot/poc")), base_fee: F_FEE,
        }
    };
    let rg_bytes = word_bytes12(&rg24);
    // spec: def:execroot
    let mut genesis = base(0x1e01_0000, [0u8; 32], rg_bytes, 0, 0);
    genesis.ring_root = word_bytes12(&qg24);
    genesis.execution_root = [0u8; 48];
    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    genesis.bridge_root = word_bytes12(&specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12));
    let midchain = base(0x1d00_ffff, genesis.id(), rg_bytes, 31337, 42);
    let maxtarget = base(0x1e01_0000, genesis.id(), rg_bytes, 1, 0);
    let smalltarget = base(0x1b04_04cb, genesis.id(), rg_bytes, 7, 1);
    let mut bad_root = base(0x1e01_0000, genesis.id(), rg_bytes, 31337, 43);
    bad_root.state_root[0..4].copy_from_slice(&(0x7F00_0001u32).to_le_bytes());
    let kats = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"header_bytes\": {hlen},\n  \"vectors\": [\n{}\n  ]\n}}\n",
        [mk("genesis", "ok", &genesis), mk("midchain", "ok", &midchain), mk("max_target_nbits", "ok", &maxtarget), mk("small_target_nbits", "ok", &smalltarget), mk("noncanonical_stateroot_limb", "reject_noncanonical", &bad_root)].join(",\n"),
        spec = SPEC_VERSION, hlen = header::HEADER_LEN,
    );
    fs::write(out.join("header_kats.json"), kats).unwrap();

    use specie_prover::indexed_tree_w24::{
        self as it24, Block as LedgerBlock24, State as LedgerState24, Tx as LedgerTx24,
    };
    use specie_prover::hash::commitment_of_12;
    let w12 = |x: u32| -> Word12 { let mut w = ZERO12; w[0] = F::new(x); w };
    let mut st = LedgerState24::new(c24.clone());
    let r0 = word_hex12(&st.root());
    let cm = commitment_of_12(&c24, 1_000_000, &w12(7), &ZERO12);
    st.create(cm).expect("create");
    let r1 = word_hex12(&st.root());
    st.spend(cm).expect("spend");
    let r2 = word_hex12(&st.root());

    let cb = commitment_of_12(&c24, EMISSION_INITIAL, &w12(11), &ZERO12);
    let cbout = commitment_of_12(&c24, 5, &w12(13), &ZERO12);
    let mut sb = LedgerState24::new(c24.clone());
    it24::apply_block(&mut sb, &LedgerBlock24 { coinbase_matured: vec![cb], txs: vec![LedgerTx24 { inputs: vec![], outputs: vec![cbout] }] }).expect("apply_block");
    let r_block = word_hex12(&sb.root());

    let mut effects: Vec<u8> = 1u32.to_le_bytes().to_vec();
    effects.push(0u8);
    effects.extend_from_slice(&word_bytes12(&cm));
    let effects_hex = header::hex(&effects);
    let persisted_field_hex = header::hex(&word_bytes12(&{ let mut tt = LedgerState24::new(c24.clone()); tt.create(cm).unwrap(); tt.root() }));
    let state = format!(
        r#"{{
  "spec_version": "{spec}",
  "digest_width": 24,
  "tree_depth": {depth},
  "r_genesis": "{rg}",
  "q_genesis": "{qg}",
  "root_trip": {{ "r0": "{r0}", "create_commitment": "{cm}", "r1": "{r1}", "spend_commitment": "{cm}", "r2": "{r2}", "r2_equals_r0": {trip} }},
  "coinbase_maturity": {{
    "matured_coinbase_commitment": "{cb}",
    "tx_output_commitment": "{cbout}",
    "apply_root": "{rblock}"
  }},
  "engine_trip": {{
    "r0": "{r0}",
    "effects_hex": "{effects_hex}",
    "apply_root": "{r1}",
    "journal_hex": "{effects_hex}",
    "revert_root": "{r2}",
    "revert_restores_r0": {trip},
    "checkpoint_persisted_root": "{r1}",
    "persisted_root_field": "{pfield}"
  }}
}}
"#,
        spec = SPEC_VERSION, depth = it24::DEPTH, rg = word_hex12(&rg24), qg = word_hex12(&qg24),
        r0 = r0, cm = word_hex12(&cm), r1 = r1, r2 = r2, trip = (r0 == r2),
        cb = word_hex12(&cb), cbout = word_hex12(&cbout), rblock = r_block,
        effects_hex = effects_hex, pfield = persisted_field_hex,
    );
    fs::write(out.join("state_kats.json"), state).unwrap();

    {
        use specie_prover::indexed_tree_w24::{apply_block_placed, assign_placement, PlacedBlock, PlacedTx, Reject as PR};
        let cmx = |x: u32| commitment_of_12(&c24, 1_000 + x as u64, &w12(100 + x), &ZERO12);
        let (a, b, d) = (cmx(1), cmx(2), cmx(3));
        let mut seed = LedgerState24::new(c24.clone());
        it24::apply_block(&mut seed, &LedgerBlock24 { coinbase_matured: vec![], txs: vec![LedgerTx24 { inputs: vec![], outputs: vec![a, b, d] }] }).unwrap();
        let seed_root = word_hex12(&seed.root());
        let ops_of = |pb: &PlacedBlock| -> String {
            let mut s = String::new();
            for (c, i) in &pb.coinbase_matured { s.push_str(&format!("M{}={},", i, word_hex12(c))); }
            for (k, tx) in pb.txs.iter().enumerate() {
                if k > 0 { s.push(';'); }
                for (c, i) in &tx.inputs { s.push_str(&format!("D{}={},", i, word_hex12(c))); }
                for (c, i) in &tx.outputs { s.push_str(&format!("C{}={},", i, word_hex12(c))); }
            }
            s
        };
        let (e, f, g, m) = (cmx(10), cmx(11), cmx(12), cmx(20));
        let block = LedgerBlock24 { coinbase_matured: vec![m], txs: vec![LedgerTx24 { inputs: vec![a], outputs: vec![e, f] }] };
        let placed = assign_placement(&seed, &block).unwrap();
        let mut sp = seed.clone(); apply_block_placed(&mut sp, &placed).unwrap();
        let mut sl = seed.clone(); it24::apply_block(&mut sl, &block).unwrap();
        assert_eq!(sp.root(), sl.root(), "policy placement == legacy root");
        let policy_root = word_hex12(&sp.root());
        let alt = PlacedBlock { coinbase_matured: vec![(m, 40)], txs: vec![PlacedTx { inputs: vec![(a, 0)], outputs: vec![(e, 7), (f, 9)] }] };
        let mut sa = seed.clone(); apply_block_placed(&mut sa, &alt).unwrap();
        let alt_root = word_hex12(&sa.root());
        assert_ne!(alt_root, policy_root);
        let mut s52 = seed.clone();
        apply_block_placed(&mut s52, &PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![], outputs: vec![(g, 3), (g, 4)] }] }).unwrap();
        let a52_mid = word_hex12(&s52.root());
        let a52_block = PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(g, 3), (g, 4)], outputs: vec![(e, 5)] }] };
        apply_block_placed(&mut s52, &a52_block).unwrap();
        let a52_root = word_hex12(&s52.root());
        let cap = it24::CAPACITY;
        let negs: Vec<(&str, PlacedBlock, PR)> = vec![
            ("range_output", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 0)], outputs: vec![(e, cap)] }] }, PR::IndexOutOfRange),
            ("range_input", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, cap)], outputs: vec![(e, 3)] }] }, PR::IndexOutOfRange),
            ("input_wrong_slot", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 1)], outputs: vec![(e, 3)] }] }, PR::InputSlotMismatch),
            ("input_empty_slot", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 5)], outputs: vec![(e, 3)] }] }, PR::InputSlotMismatch),
            ("input_same_slot_twice_in_tx", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 0), (a, 0)], outputs: vec![(e, 3)] }] }, PR::InputSlotConsumed),
            ("input_same_slot_twice_across_txs", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 0)], outputs: vec![(e, 3)] }, PlacedTx { inputs: vec![(a, 0)], outputs: vec![(f, 4)] }] }, PR::InputSlotConsumed),
            ("input_created_this_block", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 0)], outputs: vec![(e, 3)] }, PlacedTx { inputs: vec![(e, 3)], outputs: vec![(f, 4)] }] }, PR::InputSlotMismatch),
            ("output_occupied_in_parent", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 0)], outputs: vec![(e, 1)] }] }, PR::OutputSlotOccupied),
            ("output_freed_this_block", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 0)], outputs: vec![(e, 0)] }] }, PR::OutputSlotOccupied),
            ("output_written_twice", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 0)], outputs: vec![(e, 3), (f, 3)] }] }, PR::OutputSlotOccupied),
            ("output_empty_commitment", PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![(a, 0)], outputs: vec![(ZERO12, 3)] }] }, PR::CommitmentIsEmpty),
        ];
        let rname = |r: &PR| match r { PR::IndexOutOfRange => "IndexOutOfRange", PR::InputSlotMismatch => "InputSlotMismatch", PR::InputSlotConsumed => "InputSlotConsumed", PR::OutputSlotOccupied => "OutputSlotOccupied", PR::CommitmentIsEmpty => "CommitmentIsEmpty", _ => unreachable!() };
        let mut negs_j = String::new();
        for (k, (name, blk, r)) in negs.iter().enumerate() {
            let mut s = seed.clone();
            assert_eq!(apply_block_placed(&mut s, blk), Err(*r), "negative {name}");
            assert_eq!(word_hex12(&s.root()), seed_root, "negative {name} leaves the state untouched");
            negs_j.push_str(&format!("    {{ \"name\": \"{}\", \"ops\": \"{}\", \"reject\": \"{}\" }}{}\n", name, ops_of(blk), rname(r), if k + 1 == negs.len() { "" } else { "," }));
        }
        let _ = b;
        let pk = format!(
r#"{{
  "spec_version": "{spec}",
  "tree_depth": {depth},
  "capacity": {cap},
  "seed_ops": "{seed_ops}",
  "seed_root": "{seed_root}",
  "policy": {{ "ops": "{policy_ops}", "root": "{policy_root}" }},
  "alternate": {{ "ops": "{alt_ops}", "root": "{alt_root}" }},
  "a52": {{ "setup_ops": "{a52_setup}", "setup_root": "{a52_mid}", "ops": "{a52_ops}", "root": "{a52_root}" }},
  "negatives": [
{negs}  ]
}}
"#,
            spec = SPEC_VERSION, depth = it24::DEPTH, cap = cap,
            seed_ops = ops_of(&PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![], outputs: vec![(a, 0), (b, 1), (d, 2)] }] }),
            seed_root = seed_root, policy_ops = ops_of(&placed), policy_root = policy_root, alt_ops = ops_of(&alt), alt_root = alt_root,
            a52_setup = ops_of(&PlacedBlock { coinbase_matured: vec![], txs: vec![PlacedTx { inputs: vec![], outputs: vec![(g, 3), (g, 4)] }] }),
            a52_mid = a52_mid, a52_ops = ops_of(&a52_block), a52_root = a52_root, negs = negs_j,
        );
        fs::write(out.join("placement_kats.json"), pk).unwrap();
    }

    let mk_tx = |name: &str, tx: &WireTx| -> String {
        let bytes = tx.serialize();
        let txid = tx_wire::dig(&c24, tx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap();
        let eff = tx_wire::effects(&c24, tx);
        format!(
            "    {{ \"name\": \"{}\", \"n_in\": {}, \"n_out\": {}, \"fee_max_units\": {}, \"expiry_height\": {}, \"surplus_units\": {}, \"vsize\": {}, \"serialized_hex\": \"{}\", \"txid\": \"{}\", \"txid_wire_hex\": \"{}\", \"effects_hex\": \"{}\" }}",
            name, tx.inputs.len(), tx.outputs.len(), tx.fee_max, tx.expiry_height, tx_wire::fee_of(tx).unwrap(),
            bytes.len(),
            tx_wire::hex(&bytes), word_hex12(&txid), header::hex(&word_bytes12(&txid)), tx_wire::hex(&eff),
        )
    };
    let tx_simple = WireTx::v1(
        100,
        tx_wire::WORKED_EXAMPLE_EXPIRY,
        vec![WireInput { amount: 30_000, owner: tx_wire::wd(0x11), salt: tx_wire::wd(0x22), idx: 0, sig: vec![0x09; specie_prover::state_machine::WIRE_SIG_LEN as usize] }],
        vec![WireOutput { amount: 29_999, owner: tx_wire::wd(0x33), salt: tx_wire::wd(0x44), idx: 0 }],
    );
    let fc = |change_amt: u64| WireTx::v1(
        100,
        tx_wire::WORKED_EXAMPLE_EXPIRY,
        vec![WireInput { amount: 30_000, owner: tx_wire::wd(0x11), salt: tx_wire::wd(0x22), idx: 0, sig: vec![0x09; specie_prover::state_machine::WIRE_SIG_LEN as usize] }],
        vec![
            WireOutput { amount: 20_000, owner: tx_wire::wd(0x33), salt: tx_wire::wd(0x44), idx: 0 },
            WireOutput { amount: change_amt, owner: tx_wire::wd(0x55), salt: tx_wire::wd(0x66), idx: 0 },
        ],
    );
    let fb = |sweep_amt: u64| WireTx::v1(
        100,
        tx_wire::WORKED_EXAMPLE_EXPIRY,
        vec![WireInput { amount: 60_000, owner: tx_wire::wd(0x10), salt: tx_wire::wd(0x20), idx: 0, sig: vec![0x07; specie_prover::state_machine::WIRE_SIG_LEN as usize] }],
        vec![WireOutput { amount: sweep_amt, owner: tx_wire::wd(0x99), salt: tx_wire::wd(0x61), idx: 0 }],
    );
    let (fb_a, fb_b) = (fb(59_997), fb(59_900));
    assert_eq!(tx_wire::dig(&c24, &fb_a, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap(), tx_wire::dig(&c24, &fb_b, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap(),
        "floating sweep: the swept amount must not change the txid (unconditional last-output float)");
    let (fc_hi, fc_lo) = (fc(9_950), fc(9_900));
    let fc_txid = tx_wire::dig(&c24, &fc_hi, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap();
    assert_eq!(fc_txid, tx_wire::dig(&c24, &fc_lo, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap(), "floating change must not change txid");
    assert_ne!(fc_hi.serialize(), fc_lo.serialize(), "the two re-floats must differ on the wire");
    let tx_kats = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"rules_version\": {rules},\n  \"tx_version\": {txv},\n  \"tx_version_bridge_lock\": {txv2},\n  \"tx_version_bridge_register\": {txv3},\n  \"field_prime\": {fp},\n  \"field_prime_hex\": \"0x{fp:08x}\",\n  \"vectors\": [\n{}\n  ],\n  \"floating_change_stability\": {{  \"fee_max_units\": 100, \"serialized_change_9950_hex\": \"{fchi}\", \"serialized_change_9900_hex\": \"{fclo}\", \"txid\": \"{fctxid}\" }}\n}}\n",
        [
            mk_tx("worked_example_2in2out", &tx_wire::worked_example()),
            mk_tx("simple_1in1out", &tx_simple),
            mk_tx("multi_5in3out_v1", &tx_wire::worked_example_5in3out()),
            mk_tx("max_32in32out_v1", &tx_wire::worked_example_32in32out()),
            mk_tx("bridge_lock_1in1out", &tx_wire::worked_example_bridge_lock()),
            mk_tx("floating_sweep_1in1out_v1", &fb_a),
            mk_tx("bridge_register_1in1out", &tx_wire::worked_example_bridge_register()),
        ].join(",\n"),
        spec = SPEC_VERSION, rules = RULES_VERSION, txv = tx_wire::TX_VERSION, txv2 = tx_wire::TX_VERSION_V2, txv3 = tx_wire::TX_VERSION_V3, fp = tx_wire::P,
        fchi = tx_wire::hex(&fc_hi.serialize()), fclo = tx_wire::hex(&fc_lo.serialize()), fctxid = word_hex12(&fc_txid),
    );
    fs::write(out.join("tx_kats.json"), tx_kats).unwrap();

    let pb_coinbase = [(EMISSION_INITIAL, tx_wire::wd(0x99))];
    let pb_txs = [tx_wire::worked_example(), tx_wire::worked_example_5in3out()];
    let pb_emission: u64 = pb_coinbase.iter().map(|(a, _)| *a).sum();
    // spec: def:relayedextra
    let pb_rel = tx_wire::WireReleaseGross { chain_id: tx_wire::wd(0x10), gross: 1_000, dest: tx_wire::wd(0x11), nf: tx_wire::wd(0x12), idx: 0 };
    let pb_wit = tx_wire::WireBatchWitness { b_cnt: 1, proof_bytes: vec![0u8; 8], vk_bytes: vec![0u8; 8], param_words: core::array::from_fn(|_| tx_wire::wd(0x77)) };
    let pb_full_body = tx_wire::serialize_producer_body_batch_v2(&pb_coinbase, &[], core::slice::from_ref(&pb_txs[0]), core::slice::from_ref(&pb_rel), core::slice::from_ref(&pb_wit));
    let producer_body = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"vectors\": [\n    {{ \"name\": \"cb1_wex_5in3out\", \"emission\": {emis}, \"n_coinbase\": 1, \"n_tx\": 2, \"coinbase_leaf_hex\": \"{cbhex}\", \"tx_hex\": [\"{t0}\", \"{t1}\"], \"serialized_hex\": \"{body}\" }},\n    {{ \"name\": \"cb1_1tx_1release\", \"emission\": {emis}, \"n_coinbase\": 1, \"n_tx\": 1, \"n_releases\": 1, \"n_witnesses\": 1, \"coinbase_leaf_hex\": \"{cbhex}\", \"tx_hex\": [\"{t0}\"], \"release_hex\": \"{relhex}\", \"witness_hex\": \"{withex}\", \"serialized_hex\": \"{fullbody}\"  }}\n  ]\n}}\n",
        spec = SPEC_VERSION,
        emis = pb_emission,
        cbhex = tx_wire::hex(&tx_wire::coinbase_leaf(&pb_coinbase)),
        t0 = tx_wire::hex(&pb_txs[0].serialize()),
        t1 = tx_wire::hex(&pb_txs[1].serialize()),
        body = tx_wire::hex(&tx_wire::serialize_producer_body(&pb_coinbase, &pb_txs)),
        fullbody = tx_wire::hex(&pb_full_body),
        relhex = tx_wire::hex(&tx_wire::serialize_releases_gross(core::slice::from_ref(&pb_rel))),
        withex = tx_wire::hex(&tx_wire::serialize_batch_witnesses(core::slice::from_ref(&pb_wit))),
    );
    fs::write(out.join("producer_body_kats.json"), producer_body).unwrap();

    {
        use specie_prover::tx_wire::{deserialize_producer_body_batch_v2 as parse_body, serialize_producer_body_batch_v2, RegParams, WireInput, WireOutput, WireReleaseGross, WireBatchWitness, WireTx};
        let sig = || vec![0x09u8; specie_prover::state_machine::WIRE_SIG_LEN as usize];
        let mk_tx = |a_in: u64, a_out: u64| WireTx::v1(100, tx_wire::WORKED_EXAMPLE_EXPIRY,
            vec![WireInput { amount: a_in, owner: tx_wire::wd(0x11), salt: tx_wire::wd(0x22), idx: 0, sig: sig() }],
            vec![WireOutput { amount: a_out, owner: tx_wire::wd(0x33), salt: tx_wire::wd(0x44), idx: 0 }]);
        let cb = (50u64, tx_wire::wd(0xC0));
        let body_1tx = serialize_producer_body_batch_v2(&[cb], &[], &[mk_tx(30_000, 29_999)], &[], &[]);
        let body_2tx = serialize_producer_body_batch_v2(&[cb], &[], &[mk_tx(30_000, 29_999), mk_tx(40_000, 39_998)], &[], &[]);
        let base0 = serialize_producer_body_batch_v2(&[cb], &[], &[], &[], &[]);
        let n_tx_off = base0.len() - 4;
        let mut emission_mismatch = body_1tx.clone(); emission_mismatch[0..8].copy_from_slice(&999u64.to_le_bytes());
        let mut huge_n_tx = base0.clone(); huge_n_tx[n_tx_off..n_tx_off + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        let truncated = body_1tx[..body_1tx.len() - 1].to_vec();
        let mut trailing = body_1tx.clone(); trailing.push(0u8);
        let mut spurious_empty_section = base0.clone(); spurious_empty_section.extend_from_slice(&0u32.to_le_bytes());
        // spec: def:relayedextra
        let rel = |s: u8| WireReleaseGross { chain_id: tx_wire::wd(s), gross: 1_000, dest: tx_wire::wd(s.wrapping_add(1)), nf: tx_wire::wd(s.wrapping_add(2)), idx: 0 };
        let wit = || WireBatchWitness { b_cnt: 1, proof_bytes: vec![0u8; 8], vk_bytes: vec![0u8; 8], param_words: core::array::from_fn(|_| tx_wire::wd(0x77)) };
        let k = specie_prover::registry_w24::MAX_BRIDGE_PROOFS;
        let releases: Vec<_> = (0..=k).map(|i| rel((0x10 + i) as u8)).collect();
        let witnesses = [WireBatchWitness { b_cnt: k, ..wit() }, wit()];
        let at_k_releases = serialize_producer_body_batch_v2(&[cb], &[], &[mk_tx(30_000, 29_999)], &releases[..k as usize], &witnesses[..1]);
        let over_k_releases = serialize_producer_body_batch_v2(&[cb], &[], &[mk_tx(30_000, 29_999)], &releases, &witnesses);
        // spec: def:relayedextra
        let with_sections = serialize_producer_body_batch_v2(&[cb], &[], &[mk_tx(30_000, 29_999)], &[rel(0x10)], &[wit()]);
        let mut trailing_after_sections = with_sections.clone(); trailing_after_sections.push(0u8);
        let body_with_gross = |gross| serialize_producer_body_batch_v2(
            &[cb], &[], &[mk_tx(30_000, 29_999)], &[WireReleaseGross { gross, ..rel(0x10) }], &[wit()],
        );
        let bad_ev_v3 = WireTx::bridge_register(100, tx_wire::WORKED_EXAMPLE_EXPIRY,
            vec![WireInput { amount: 1_200_000, owner: tx_wire::wd(0x11), salt: tx_wire::wd(0x22), idx: 0, sig: sig() }],
            vec![WireOutput { amount: 100_000, owner: tx_wire::wd(0x33), salt: tx_wire::wd(0x44), idx: 0 }],
            RegParams { burn_contract: tx_wire::wd(0x53), anchor_genesis: tx_wire::wd(0x54),
                        recovery_rule: tx_wire::wd(0x55), release_vk_commit: tx_wire::wd(0x56),
                        envelope_version: 1 + 0x7f00_0001u32, staleness_window: 100 });
        let body_bad_ev = serialize_producer_body_batch_v2(&[cb], &[], &[bad_ev_v3], &[], &[]);
        let cases = [
            ("valid_1tx", "accept", body_1tx.clone()),
            ("valid_2tx", "accept", body_2tx),
            ("emission_mismatch", "reject: emission != sum(coinbase)", emission_mismatch),
            ("huge_n_tx", "reject: n_tx = 2^32 on a short body", huge_n_tx),
            ("spurious_empty_section", "reject: an explicit n_releases=0 where 'none' must be ABSENT", spurious_empty_section),
            ("truncated", "reject: short (1 byte cut inside the body)", truncated),
            ("trailing", "reject: exact-length, one trailing byte", trailing),
            ("at_k_releases", "accept: one batch witness covers all 32 releases", at_k_releases),
            ("over_k_releases", "reject: n_releases = 33 > MAX_BRIDGE_PROOFS (K=32) — parse-time K cap (def:relayedextra)", over_k_releases),
            ("valid_with_release", "accept: a body carrying 1 release + its 1:1 witness (def:relayedextra sections PRESENT) — the positive digest-parity case on the new sections", with_sections.clone()),
            ("trailing_after_sections", "reject: one trailing byte AFTER the release+witness sections fully parse — exact-length (vs the section reader that catches a pre-section trailing byte)", trailing_after_sections),
            ("v3_noncanonical_envelope_version", "reject: v3 RegParams envelope_version >= p — aliases mod p into chain_id/txid (a wire<->field split, like mint_selector)", body_bad_ev),
            ("release_net_at_gross_cap", "reject: the legacy A_MAX - F_FEE amount exceeds MAX_RELEASE_AMOUNT in the gross release field", body_with_gross(A_MAX - F_FEE)),
            ("release_gross_at_cap", "accept: gross equals MAX_RELEASE_AMOUNT", body_with_gross(MAX_RELEASE_AMOUNT)),
            ("release_gross_over_cap", "reject: gross exceeds MAX_RELEASE_AMOUNT by one unit", body_with_gross(MAX_RELEASE_AMOUNT + 1)),
        ];
        let rows: Vec<String> = cases.iter().map(|(name, why, body)| {
            let (accept, digest) = match parse_body(body) {
                Some((_e, cbv, matured, txs, rel, wit)) => (true, format!("\"{}\"", header::hex(&sha256(&serialize_producer_body_batch_v2(&cbv, &matured, &txs, &rel, &wit))))),
                None => (false, "null".to_string()),
            };
            assert_eq!(accept, why.starts_with("accept"), "parse verdict differs from the declared boundary: {name}");
            format!("    {{ \"name\": \"{name}\", \"expect\": \"{why}\", \"accept\": {accept}, \"parse_digest\": {digest}, \"body_hex\": \"{}\" }}", header::hex(body))
        }).collect();
        let parse_kats = format!(
            "{{\n  \"spec_version\": \"{spec}\",\n  \"vectors\": [\n{}\n  ]\n}}\n",
            rows.join(",\n"), spec = SPEC_VERSION);
        fs::write(out.join("parse_boundary_kats.json"), parse_kats).unwrap();
    }

    let kat_leaf = |i: usize| -> Vec<u8> { vec![(i + 1) as u8; 32] };
    let pv = |n: usize| -> String {
        let leaves: Vec<Vec<u8>> = (0..n).map(kat_leaf).collect();
        format!("    {{ \"n_leaves\": {}, \"root\": \"{}\" }}", n, header::hex(&payload_root(&leaves)))
    };
    let cb_owner = tx_wire::wd(0x99);
    let cb_leaf = tx_wire::coinbase_leaf(&[(EMISSION_INITIAL, cb_owner)]);
    let body_tx = tx_wire::worked_example();
    let tx_leaf = body_tx.serialize();
    let mat_leaf = tx_wire::matured_leaf(&[]);
    let body_root = payload_root(&[cb_leaf.clone(), mat_leaf.clone(), tx_leaf.clone()]);
    let body = format!(
        "  \"body_vector\": {{\n    \"coinbase\": {{ \"n_out\": 1, \"outputs\": [ {{ \"amount\": {amt}, \"owner\": \"{ow}\" }} ], \"salt\": \"omitted (derived h2([height,0^11],[index,0^11]))\" }},\n    \"matured_slots\": [],\n    \"tx\": \"worked_example_2in2out (see tx_kats.json)\",\n    \"leaves_hex\": [ \"{d0}\", \"{dm}\", \"{d1}\" ],\n    \"root\": \"{root}\"\n  }}",
        amt = EMISSION_INITIAL, ow = word_hex12(&cb_owner),
        d0 = tx_wire::hex(&cb_leaf), dm = tx_wire::hex(&mat_leaf), d1 = tx_wire::hex(&tx_leaf), root = header::hex(&body_root),
    );
    let mat_slots: [u32; 2] = [7, 0x29A];
    let mat_leaf_full = tx_wire::matured_leaf(&mat_slots);
    let body_root_mat = payload_root(&[cb_leaf.clone(), mat_leaf_full.clone(), tx_leaf.clone()]);
    let body_matured = format!(
        "  \"body_vector_matured\": {{\n    \"coinbase\": {{ \"n_out\": 1, \"outputs\": [ {{ \"amount\": {amt}, \"owner\": \"{ow}\" }} ] }},\n    \"matured_slots\": [ {ms0}, {ms1} ],\n    \"tx\": \"worked_example_2in2out (see tx_kats.json)\",\n    \"matured_leaf_bytes\": {mlen},\n    \"leaves_hex\": [ \"{d0}\", \"{dm}\", \"{d1}\" ],\n    \"root\": \"{root}\"\n  }}",
        amt = EMISSION_INITIAL, ow = word_hex12(&cb_owner), ms0 = mat_slots[0], ms1 = mat_slots[1],
        mlen = mat_leaf_full.len(),
        d0 = tx_wire::hex(&cb_leaf), dm = tx_wire::hex(&mat_leaf_full), d1 = tx_wire::hex(&tx_leaf),
        root = header::hex(&body_root_mat),
    );
    let pl_rel = tx_wire::WireRelease { chain_id: tx_wire::wd(0x10), net: 1_000, dest: tx_wire::wd(0x11), nf: tx_wire::wd(0x12), idx: 0 };
    let pl_wit = tx_wire::WireReleaseWitness { proof_bytes: vec![0u8; 8], vk_bytes: vec![0u8; 8], param_words: core::array::from_fn(|_| tx_wire::wd(0x77)) };
    let rel_leaf = tx_wire::release_leaf(&pl_rel, &pl_wit);
    let body_root_rel = payload_root(&[cb_leaf.clone(), mat_leaf.clone(), tx_leaf.clone(), rel_leaf.clone()]);
    let body_release = format!(
        "  \"body_vector_release\": {{\n    \"release\": {{ \"chain_id\": \"{rcid}\", \"net\": {rnet}, \"dest\": \"{rdest}\", \"nf\": \"{rnf}\", \"idx\": {ridx} }},\n    \"witness\": {{ \"proof_len\": {rpl}, \"vk_len\": {rvl}, \"param_word\": \"{rpw}\", \"param_words\": {rpwn}, \"sha256\": \"{rwh}\" }},\n    \"matured_slots\": [],\n    \"release_leaf_bytes\": {rlen},\n    \"leaves_hex\": [ \"{d0}\", \"{dm}\", \"{d1}\", \"{d2}\" ],\n    \"root\": \"{root}\"\n  }}",
        rcid = word_hex12(&pl_rel.chain_id), rnet = pl_rel.net, rdest = word_hex12(&pl_rel.dest), rnf = word_hex12(&pl_rel.nf),
        ridx = pl_rel.idx, rpl = pl_wit.proof_bytes.len(), rvl = pl_wit.vk_bytes.len(),
        rpw = word_hex12(&pl_wit.param_words[tx_wire::pw::BURN_CONTRACT]), rpwn = pl_wit.param_words.len(),
        rwh = header::hex(&rel_leaf[rel_leaf.len() - 32..]),
        rlen = rel_leaf.len(),
        d0 = tx_wire::hex(&cb_leaf), dm = tx_wire::hex(&mat_leaf), d1 = tx_wire::hex(&tx_leaf), d2 = tx_wire::hex(&rel_leaf), root = header::hex(&body_root_rel),
    );
    let payload_kats = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"leaf_encoding\": \"vectors: leaf i (0-indexed) = 32 bytes, every byte = (i+1)\",\n  \"vectors\": [\n{}\n  ],\n{},\n{},\n{}\n}}\n",
        [pv(0), pv(1), pv(2), pv(3), pv(4), pv(7)].join(",\n"),
        body,
        body_matured,
        body_release,
        spec = SPEC_VERSION,
    );
    fs::write(out.join("payload_kats.json"), payload_kats).unwrap();

    let coinbase_salt_12 = |h: u64, idx: u64| -> Word12 {
        let mut hw = ZERO12; hw[0] = F::new(h as u32);
        let mut iw = ZERO12; iw[0] = F::new(idx as u32);
        hash_two_n12(&c24, &hw, &iw)
    };
    let csk = |h: u64, idx: u64| -> String {
        format!("    {{ \"height\": {}, \"index\": {}, \"salt\": \"{}\" }}", h, idx, word_hex12(&coinbase_salt_12(h, idx)))
    };
    let coinbase_kats = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"digest_width\": 24,\n  \"coinbase_salt\": [\n{}\n  ]\n}}\n",
        [csk(1, 0), csk(2, 0), csk(2, 1), csk(100, 0), csk(HALVING_INTERVAL, 0)].join(",\n"),
        spec = SPEC_VERSION,
    );
    fs::write(out.join("coinbase_kats.json"), coinbase_kats).unwrap();

    // spec: def:asert
    let max_target = header::target_from_nbits(0x1e01_0000).unwrap();
    let dkat = |name: &str, h: u64, pt: i64| -> String {
        let nb = difficulty::asert_nbits(1, 0, &max_target, h, pt, &max_target);
        let tgt = difficulty::asert_target(1, 0, &max_target, h, pt, &max_target);
        format!(
            "    {{ \"name\": \"{}\", \"height\": {}, \"parent_time\": {}, \"nbits\": \"0x{:08x}\", \"target\": \"{}\" }}",
            name, h, pt, nb, header::hex(&tgt)
        )
    };
    // spec: def:nbits
    let dkdec = |name: &str, nb: u32| -> String {
        match header::target_from_nbits(nb) {
            Some(t) => format!(
                "    {{ \"name\": \"{}\", \"nbits\": \"0x{:08x}\", \"target\": \"{}\" }}",
                name, nb, header::hex(&t)
            ),
            None => format!(
                "    {{ \"name\": \"{}\", \"nbits\": \"0x{:08x}\", \"target\": null, \"rejected\": true }}",
                name, nb
            ),
        }
    };
    let nbits_decode = [
        dkdec("exp0_decodes_zero_target", 0x007f_ffff),
        dkdec("exp1_target_one", 0x0101_0000),
        dkdec("exp1_mantissa_max", 0x017f_ffff),
        dkdec("exp2_shift_eight", 0x0201_0000),
        dkdec("exp3_mantissa_identity", 0x0301_0000),
        dkdec("exp4_first_multiply", 0x0401_0000),
        dkdec("exp32_cut_inclusive_top", 0x2001_0000),
        dkdec("exp33_above_core_band", 0x2101_0000),
        dkdec("exp33_mant_min_core_accepts", 0x2100_0001),
        dkdec("exp33_mant_max_core_accepts", 0x2100_ffff),
        dkdec("exp34_mant_min_core_accepts", 0x2200_0001),
        dkdec("sign_bit_rejected", 0x1e81_0000),
    ]
    .join(",\n");
    let i = difficulty::INTERVAL_SECONDS;
    let hl = difficulty::HALFLIFE_SECONDS;
    let difficulty_kats = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"interval_seconds\": {i},\n  \"halflife_seconds\": {hl},\n  \"anchor\": {{ \"height\": 1, \"time\": 0, \"target_nbits\": \"0x1e010000\"  }},\n  \"on_schedule\": {{  \"on_schedule_nbits\": \"0x1e010000\", \"anchor_nbits\": \"0x1e010000\" }},\n  \"vectors\": [\n{}\n  ],\n  \"nbits_decode\": {{  \"vectors\": [\n{}\n  ] }}\n}}\n",
        [
            dkat("on_schedule_h2", 2, 0),
            dkat("on_schedule_h3", 3, i),
            dkat("on_schedule_h1000", 1000, i * 998),
            dkat("dt_zero_equals_max", 100, i * 98),
            dkat("fast_half_interval", 3, i / 2),
            dkat("very_fast_anchor_time", 3, 0),
            dkat("slow_clamped_to_max", 3, 100_000),
            dkat("shifts7_last_non_overflowing", 3, 7 * hl + i),
            dkat("shifts7_frac_max", 3, 7 * hl + hl - 1 + i),
            dkat("shifts8_first_overflow", 3, 8 * hl + i),
            dkat("shifts8_frac_max", 3, 8 * hl + hl - 1 + i),
            dkat("shifts9_overflow", 3, 9 * hl + i),
            dkat("shifts16_overflow", 3, 16 * hl + i),
            dkat("shifts20_overflow", 3, 20 * hl + i),
            dkat("neg_shifts1_exact", 3, -1 * hl + i),
            dkat("neg_shifts4_exact", 3, -4 * hl + i),
            dkat("neg_shifts4_frac", 3, -4 * hl + hl / 3 + i),
            dkat("neg_shifts20_deep", 3, -20 * hl + i),
        ].join(",\n"),
        nbits_decode,
        spec = SPEC_VERSION, i = i, hl = hl,
    );
    fs::write(out.join("difficulty_kats.json"), difficulty_kats).unwrap();

    // spec: def:nullifierset
    fs::write(
        out.join("nullifier_kats.json"),
        specie_prover::nullifier_w24::kat_json(&c24, SPEC_VERSION),
    )
    .unwrap();

    // spec: def:registry, rule:bridgeregister
    fs::write(
        out.join("registry_kats.json"),
        specie_prover::registry_w24::kat_json(
            &c24,
            SPEC_VERSION,
            &specie_prover::bridge_register::chain_id_kat_json_12(&c24),
        ),
    )
    .unwrap();

    // spec: def:registry

    // spec: rule:bridgein, rule:transition
    fs::write(
        out.join("bridge_release_kats.json"),
        specie_prover::bridge_release::kat_json_12(&c24, SPEC_VERSION),
    )
    .unwrap();

    fs::write(
        out.join("bridge_mint_kats.json"),
        specie_prover::bridge_verify::kat_json(&c24, SPEC_VERSION),
    )
    .unwrap();

    // spec: rule:bridgeregister
    fs::write(
        out.join("registration_kats.json"),
        specie_prover::bridge_register::kat_json_12(&c24, SPEC_VERSION),
    )
    .unwrap();


    // spec: def:digest, def:sig, def:word, def:wots
    use specie_prover::wots_w24 as wots;
    let wots_sk: [Word12; wots::CHAINS] =
        core::array::from_fn(|i| core::array::from_fn(|j| F::new((i as u32) * 131 + (j as u32) * 17 + 1)));
    let wots_kp: wots::KpSeed = core::array::from_fn(|i| F::new((i as u32) * 7 + 3));
    let wots_kpr = wots::keygen(&c24, wots_sk, wots_kp);
    let wots_owner_w = wots_kpr.owner;
    let wots_msg_w: Word12 = core::array::from_fn(|i| F::new((i as u32) * 13 + 7));
    let wots_digits = specie_prover::digest_w24::message_digits(&c24, &wots_msg_w);
    let wots_sig = wots::sign(&c24, &wots_kpr, &wots_digits);
    assert!(
        wots::verify(&c24, &wots_owner_w, &wots_sig, &wots_digits),
        "signature_kats vector must verify"
    );
    let mut wots_sig_bytes: Vec<u8> = Vec::with_capacity(wots::CHAINS * 48 + wots::KP * 4);
    for s in &wots_sig.sigma { wots_sig_bytes.extend_from_slice(&word_bytes12(s)); }
    for k in &wots_sig.kp { wots_sig_bytes.extend_from_slice(&k.as_canonical_u32().to_le_bytes()); }
    let kp_off = wots::CHAINS * 48;
    let kp_hex = wots_kp.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect::<String>();
    let signature_kats = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"rules_version\": {rules},\n  \"digest_width\": 24,\n  \"params\": {{ \"scheme\": \"WOTS-onetime-over-Poseidon2-w24\", \"w\": {w}, \"logw\": {lw}, \"chain_len\": {cl}, \"chains\": {ch}, \"chains_message\": {chm}, \"chains_checksum\": {chk}, \"kp_seed_elems\": {kp}, \"sig_words\": {sw}, \"sig_bytes\": {sb}, \"dom_chain\": \"0x574f4348\", \"dom_pk\": \"0x574f504b\", \"dom_digest\": \"0x53505458\" }},\n  \"vector\": {{\n    \"owner\": \"{owner}\",\n    \"owner_wire_hex\": \"{owner_w}\",\n    \"kp_seed\": \"{kp_hex}\",\n    \"message\": \"{msg}\",\n    \"message_wire_hex\": \"{msg_w}\",\n    \"sig_words\": {sw},\n    \"sig_wire_hex\": \"{sig}\",\n    \"verify\": true\n  }},\n  \"negatives\": [\n    {{ \"name\": \"flip_sig_byte_500\", \"mutate\": \"sig_wire_hex byte 500 ^= 1 (a sigma chain value changes)\", \"expected_verify\": false }},\n    {{ \"name\": \"wrong_owner\", \"mutate\": \"owner_wire_hex byte 0 ^= 1 (compression binding fails)\", \"expected_verify\": false }},\n    {{ \"name\": \"wrong_message\", \"mutate\": \"message_wire_hex byte 0 ^= 1 (digits change)\", \"expected_verify\": false }},\n    {{ \"name\": \"tamper_kp_seed\", \"mutate\": \"sig_wire_hex byte {kpoff} (kp_seed[0] limb0) ^= 1\", \"expected_verify\": false }},\n    {{ \"name\": \"truncated_sig\", \"mutate\": \"drop the last wire byte (length != {sb})\", \"expected_verify\": false }}\n  ]\n}}\n",
        spec = SPEC_VERSION, rules = RULES_VERSION,
        w = wots::WW, lw = 2, cl = wots::L, ch = wots::CHAINS, chm = wots::CHAINS - 5, chk = 5,
        kp = wots::KP, sw = wots::CHAINS, sb = wots_sig_bytes.len(), kpoff = kp_off,
        owner = word_hex12(&wots_owner_w), owner_w = header::hex(&word_bytes12(&wots_owner_w)),
        kp_hex = kp_hex,
        msg = word_hex12(&wots_msg_w), msg_w = header::hex(&word_bytes12(&wots_msg_w)),
        sig = header::hex(&wots_sig_bytes),
    );

    let xmss_owner_kats: String;
    {
        use specie_prover::air::block_wots24::xmss_root_from_leaf;
        use specie_prover::xmss_w24 as xm;
        let xleaf = wots_owner_w;
        let xleaf_index: u32 = 0xA5A5 % (1u32 << xm::H);
        let xkp: xm::KpSeed = core::array::from_fn(|i| F::new((i as u32) * 11 + 5));
        let xauth: Vec<Word12> = (0..xm::H)
            .map(|j| core::array::from_fn(|k| F::new((j as u32) * 97 + (k as u32) * 31 + 5)))
            .collect();
        let xroot = xmss_root_from_leaf(&c24, &xleaf, xleaf_index, &xkp, &xauth);
        {
            let mut node = xleaf;
            let mut idx = xleaf_index as usize;
            for ht in 0..xm::H {
                let (l, r) = if idx & 1 == 1 { (xauth[ht], node) } else { (node, xauth[ht]) };
                node = xm::tree_node(&c24, &l, &r, &xkp, ht as u32, (idx >> 1) as u32);
                idx >>= 1;
            }
            assert_eq!(node, xroot, "xmss_kats: AIR-side fold and native tree_node must agree");
        }
        let xkp_hex = xkp.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect::<String>();
        let xauth_json = xauth
            .iter()
            .map(|w| format!("      \"{}\"", word_hex12(w)))
            .collect::<Vec<_>>()
            .join(",\n");
        xmss_owner_kats = format!(
            "{{\n  \"spec_version\": \"{spec}\",\n  \"rules_version\": {rules},\n  \"digest_width\": 24,\n  \"params\": {{ \"scheme\": \"XMSS-over-onetime-WOTS-Poseidon2-w24\", \"h\": {h}, \"signatures_per_address\": {n}, \"kp_tree_elems\": {xkp_elems}, \"dom_tree\": \"0x584d5353\", \"perms_per_node\": 2, \"leaf_scheme\": \"bare production WOTS (see xmss_signature_kats.json#wots_leaf)\" }},\n  \"vector\": {{\n    \"leaf_pk\": \"{leaf}\",\n    \"leaf_pk_wire_hex\": \"{leaf_w}\",\n    \"leaf_index\": {li},\n    \"kp_tree\": \"{xkp_hex}\",\n    \"auth\": [\n{auth}\n    ],\n    \"owner_root\": \"{root}\",\n    \"owner_root_wire_hex\": \"{root_w}\",\n    \"is_the_on_chain_owner\": true\n  }},\n  \"negatives\": [\n    {{ \"name\": \"owner_is_leaf_pk\", \"mutate\": \"record leaf_pk as the coin owner\", \"expected_accept\": false  }},\n    {{ \"name\": \"wrong_leaf_index\", \"mutate\": \"leaf_index ^= 1 (sibling ordering and the per-level tweak both change)\", \"expected_accept\": false }},\n    {{ \"name\": \"tamper_auth_sibling\", \"mutate\": \"auth[0] limb 0 ^= 1\", \"expected_accept\": false }},\n    {{ \"name\": \"wrong_kp_tree\", \"mutate\": \"kp_tree[0] ^= 1 (per-address tweak binding fails)\", \"expected_accept\": false }},\n    {{ \"name\": \"height_replay\", \"mutate\": \"fold auth[1] at height 0 (tweak carries ht — a node cannot be replayed at another height)\", \"expected_accept\": false }}\n  ]\n}}\n",
            spec = SPEC_VERSION, rules = RULES_VERSION,
            h = xm::H, n = 1u64 << xm::H, xkp_elems = xm::KP,
            leaf = word_hex12(&xleaf), leaf_w = header::hex(&word_bytes12(&xleaf)),
            li = xleaf_index, xkp_hex = xkp_hex, auth = xauth_json,
            root = word_hex12(&xroot), root_w = header::hex(&word_bytes12(&xroot)),
        );
    }

    {
        use specie_prover::xmss_sig;
        use specie_prover::xmss_w24 as xm;
        const KH: usize = xm::H;
        let sk_seed: Word12 = core::array::from_fn(|i| F::new((i as u32) * 3 + 11));
        let kp_tree: xm::KpSeed = core::array::from_fn(|i| F::new((i as u32) * 17 + 23));
        let tree = xm::keygen_parallel(&c24, KH, sk_seed, kp_tree);
        let leaf_index: u32 = 5;
        let auth = tree.auth_path(&c24, leaf_index as usize);
        let msg: Word12 = core::array::from_fn(|i| F::new((i as u32) * 29 + 3));

        let digits = specie_prover::digest_w24::message_digits(&c24, &msg);
        let wkp = xm::wots_kp_for_leaf(&c24, &kp_tree, leaf_index);
        let sk = xm::wots_sk(&c24, &sk_seed, leaf_index);
        let sigma: [Word12; specie_prover::wots_w24::CHAINS] = core::array::from_fn(|i| {
            specie_prover::wots_w24::chain(&c24, &sk[i], &wkp, i as u32, 0, digits[i])
        });
        let sig = xmss_sig::XmssSignature {
            wots: specie_prover::wots_w24::Signature { sigma, kp: wkp },
            auth: auth.clone(),
            leaf_index,
            kp_tree,
        };
        let blob = xmss_sig::serialize(&sig);
        assert!(xmss_sig::verify(&c24, &tree.root, &msg, &sig), "xmss_signature_kats vector must verify");
        assert_eq!(blob.len(), xmss_sig::XMSS_SIG_BYTES);
        let leaf_pk = xmss_sig::leaf_of(&c24, &msg, &sig);
        assert_eq!(leaf_pk, tree.leaves[leaf_index as usize], "leaf must be the tree's leaf");

        let mut bds_ref = xm::Bds::new(&c24, KH, 2, sk_seed, kp_tree);
        for _ in 0..leaf_index { bds_ref.advance(); }
        assert_eq!(bds_ref.leaf_idx, leaf_index as u64);
        let bds_state = bds_ref.save();

        let auth_json = auth.iter().map(|w| format!("      \"{}\"", word_hex12(w))).collect::<Vec<_>>().join(",\n");
        let kpt_hex = kp_tree.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect::<String>();
        let xmss_sig_kats = format!(
            "{{\n  \"spec_version\": \"{spec}\",\n  \"rules_version\": {rules},\n  \"digest_width\": 24,\n  \"params\": {{ \"h\": {kh}, \"consensus_h\": {ch}, \"wots_prefix_bytes\": {pre}, \"auth_bytes\": {ab}, \"leaf_index_bytes\": 4, \"kp_tree_bytes\": {kb}, \"sig_bytes\": {sb}, \"sig_bytes_at_consensus_h\": {full}, \"dom_tree\": \"0x584d5353\" }},\n  \"vector\": {{\n    \"owner_root\": \"{root}\",\n    \"leaf_pk\": \"{leaf}\",\n    \"leaf_index\": {li},\n    \"kp_tree\": \"{kpt}\",\n    \"sk_seed\": \"{skseed}\",\n    \"message\": \"{msg}\",\n    \"auth\": [\n{auth}\n    ],\n    \"sig_wire_hex\": \"{blob}\",\n    \"bds_state_hex\": \"{bdshex}\",\n    \"verify\": true\n  }},\n  \"negatives\": [\n    {{ \"name\": \"verify_leaf_only\", \"mutate\": \"check the WOTS prefix against the leaf and stop\", \"expected_accept\": false  }},\n    {{ \"name\": \"wrong_root\", \"mutate\": \"owner_root limb 0 ^= 1\", \"expected_accept\": false }},\n    {{ \"name\": \"wrong_message\", \"mutate\": \"verify the UNMODIFIED signature against message limb 0 ^= 1 (sign M0, verify against M1)\", \"expected_accept\": false  }},\n    {{ \"name\": \"wrong_leaf_index\", \"mutate\": \"leaf_index ^= 1\", \"expected_accept\": false }},\n    {{ \"name\": \"tamper_auth\", \"mutate\": \"auth[0] limb 0 ^= 1\", \"expected_accept\": false }},\n    {{ \"name\": \"wrong_kp_tree\", \"mutate\": \"kp_tree[0] ^= 1\", \"expected_accept\": false }},\n    {{ \"name\": \"tamper_wots_kp\", \"mutate\": \"sig_wire_hex byte {kpoff} (WOTS-prefix kp_seed[0] limb0) ^= 1\", \"expected_accept\": false  }},\n    {{ \"name\": \"truncated\", \"mutate\": \"drop the last wire byte\", \"expected_parse\": false }},\n    {{ \"name\": \"leaf_index_out_of_range\", \"mutate\": \"leaf_index = 2^h\", \"expected_parse\": false }},\n    {{ \"name\": \"non_canonical_wots_kp\", \"mutate\": \"set a WOTS-prefix kp_seed limb (byte {kpoff}) to p = 0x7F000001, which reduces to 0\", \"expected_parse\": false  }},\n    {{ \"name\": \"non_canonical_limb\", \"mutate\": \"set a Word limb to 0xFFFFFFFF (>= p)\", \"expected_parse\": false }}\n  ]\n}}\n",
            spec = SPEC_VERSION, rules = RULES_VERSION,
            kh = KH, ch = xm::H,
            pre = xmss_sig::WOTS_PREFIX_BYTES, ab = KH * 48, kb = xmss_sig::KP_TREE_BYTES,
            kpoff = specie_prover::wots_w24::CHAINS * 48,
            sb = blob.len(), full = xmss_sig::XMSS_SIG_BYTES,
            root = word_hex12(&tree.root), leaf = word_hex12(&leaf_pk),
            li = leaf_index, kpt = kpt_hex, msg = word_hex12(&msg),
            skseed = word_hex12(&sk_seed), bdshex = header::hex(&bds_state),
            auth = auth_json, blob = header::hex(&blob),
        );
        let mut merged = xmss_sig_kats.trim_end().trim_end_matches('}').to_string();
        merged.push_str(",\n  \"owner_root_construction\": ");
        merged.push_str(xmss_owner_kats.trim());
        merged.push_str(",\n  \"wots_leaf\": ");
        merged.push_str(signature_kats.trim());
        merged.push_str("\n}\n");
        fs::write(out.join("xmss_signature_kats.json"), merged).unwrap();
    }

    use specie_prover::sig::{SigScheme as _, WotsScheme};
    use specie_prover::wallet_kdf;
    let w_bip39: [u8; 64] = [0x11u8; 64];
    let (w_acct, w_change, w_index) = (0u32, 0u32, 0u32);
    let w_addr_seed = wallet_kdf::derive_address_seed(&c24, &w_bip39, w_acct, w_change, w_index);
    let mut w_signer = wallet_kdf::xmss_signer_from_seed(&c24, &w_addr_seed);
    let w_owner = w_signer.root;
    let (w_sk_seed, w_kp_tree) = wallet_kdf::expand_seed_xmss(&c24, &w_addr_seed);
    let _ = w_sk_seed;
    let w_msg: Word12 = core::array::from_fn(|i| F::new((i as u32) * 13 + 7));
    let w_leaf_index: u32 = w_signer.leaf_idx as u32;
    let w_auth = w_signer.current_auth().to_vec();
    let w_digits = specie_prover::digest_w24::message_digits(&c24, &w_msg);
    let w_inner = w_signer.sign(&w_digits);
    let w_xsig = specie_prover::xmss_sig::XmssSignature {
        wots: specie_prover::wots_w24::Signature {
            sigma: w_inner.sigma,
            kp: specie_prover::xmss_w24::wots_kp_for_leaf(&c24, &w_kp_tree, w_leaf_index),
        },
        auth: w_auth,
        leaf_index: w_leaf_index,
        kp_tree: w_kp_tree,
    };
    let w_leaf_pk = specie_prover::xmss_sig::leaf_of(&c24, &w_msg, &w_xsig);
    let w_sig = specie_prover::xmss_sig::serialize(&w_xsig);
    assert!(
        specie_prover::xmss_sig::verify(&c24, &w_owner, &w_msg, &w_xsig),
        "wallet_kats vector must verify against the derived ROOT"
    );
    let _ = WotsScheme::to_bytes;
    let w_salt = wallet_kdf::derive_salt(&c24, &w_addr_seed, w_leaf_index);
    let w_nonce = wallet_kdf::derive_bridge_nonce(&c24, &w_addr_seed, w_leaf_index);
    let w_rsalt = wallet_kdf::derive_recipient_salt(&c24, &w_addr_seed, w_leaf_index, 0);
    let w_rsalt1 = wallet_kdf::derive_recipient_salt(&c24, &w_addr_seed, w_leaf_index, 1);
    let w_vault = wallet_kdf::derive_vault_key(&c24, &w_bip39);
    let rb_cin = specie_prover::hash::commitment_of_12(&c24, 60_000, &tx_wire::wd(0x10), &tx_wire::wd(0x20));
    let w_replay = wallet_kdf::encode_replay_blob(
        specie_prover::signing_domain::Network::Mainnet.network_id(),
        specie_prover::signing_domain::Network::Mainnet.fork_id_at(0),
        100,
        tx_wire::WORKED_EXAMPLE_EXPIRY,
        None,
        &[rb_cin],
        &[(tx_wire::wd(0x30), w_rsalt), (w_owner, w_salt)],
        &[9_950],
    );
    let w_lock = tx_wire::LockFields { chain_id: tx_wire::wd(0x77), a_lock: 250_000, mint_selector: 7, dest: tx_wire::wd(0x88), nonce: tx_wire::wd(0x99) };
    let w_replay_v2 = wallet_kdf::encode_replay_blob(
        specie_prover::signing_domain::Network::Mainnet.network_id(),
        specie_prover::signing_domain::Network::Mainnet.fork_id_at(0),
        100,
        tx_wire::WORKED_EXAMPLE_EXPIRY,
        Some(&w_lock),
        &[rb_cin],
        &[(w_owner, w_salt)],
        &[],
    );
    let cov_addr = |acct: u32, change: u32, index: u32| -> String {
        let seed = wallet_kdf::derive_address_seed(&c24, &w_bip39, acct, change, index);
        let owner = wallet_kdf::xmss_root_from_seed(&c24, &seed);
        let (_sk, kp) = wallet_kdf::expand_seed_xmss(&c24, &seed);
        let kp_hex = kp.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect::<String>();
        format!(
            "    {{ \"account\": {acct}, \"change\": {change}, \"index\": {index}, \"address_seed_hex\": \"{}\", \"owner\": \"{}\", \"owner_wire_hex\": \"{}\", \"kp_tree\": \"{}\", \"address\": \"{}\" }}",
            header::hex(&seed), word_hex12(&owner), header::hex(&word_bytes12(&owner)), kp_hex,
            wallet_kdf::encode_address(&owner, wallet_kdf::HRP_MAINNET)
        )
    };
    let cov_addrs = [cov_addr(0, 0, 1), cov_addr(0, 0, 5), cov_addr(0, 1, 0)].join(",\n");
    let cov_leaf: u32 = 5;
    while (w_signer.leaf_idx as u32) < cov_leaf { w_signer.advance(); }
    let cov_auth = w_signer.current_auth().to_vec();
    let cov_inner = w_signer.sign(&w_digits);
    let cov_xsig = specie_prover::xmss_sig::XmssSignature {
        wots: specie_prover::wots_w24::Signature {
            sigma: cov_inner.sigma,
            kp: specie_prover::xmss_w24::wots_kp_for_leaf(&c24, &w_kp_tree, cov_leaf),
        },
        auth: cov_auth, leaf_index: cov_leaf, kp_tree: w_kp_tree,
    };
    let cov_leaf_pk = specie_prover::xmss_sig::leaf_of(&c24, &w_msg, &cov_xsig);
    let cov_sig = specie_prover::xmss_sig::serialize(&cov_xsig);
    assert!(specie_prover::xmss_sig::verify(&c24, &w_owner, &w_msg, &cov_xsig), "leaf-5 sig verifies to the SAME root");
    let cov_leafkp = specie_prover::xmss_w24::wots_kp_for_leaf(&c24, &w_kp_tree, cov_leaf)
        .iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect::<String>();
    let cov_salt5 = wallet_kdf::derive_salt(&c24, &w_addr_seed, cov_leaf);
    let cov_replay5 = wallet_kdf::encode_replay_blob(specie_prover::signing_domain::Network::Mainnet.network_id(), specie_prover::signing_domain::Network::Mainnet.fork_id_at(0), 100, tx_wire::WORKED_EXAMPLE_EXPIRY, None, &[rb_cin], &[(w_owner, cov_salt5)], &[]);
    let coverage = format!(
        "\"addresses\": [\n{cov_addrs}\n    ],\n    \"leaf\": {{ \"account\": 0, \"change\": 0, \"index\": 0, \"leaf_index\": {cov_leaf}, \"leaf_pk\": \"{}\", \"kp_seed_leaf\": \"{}\", \"sig_wire_hex\": \"{}\", \"replay_blob_hex\": \"{}\" }}",
        word_hex12(&cov_leaf_pk), cov_leafkp, header::hex(&cov_sig), header::hex(&cov_replay5),
    );

    let w_addr = wallet_kdf::encode_address(&w_owner, wallet_kdf::HRP_MAINNET);
    let w_addr_test = wallet_kdf::encode_address(&w_owner, wallet_kdf::HRP_TESTNET);
    let w_addr_reg = wallet_kdf::encode_address(&w_owner, wallet_kdf::HRP_REGTEST);
    assert_eq!(wallet_kdf::decode_address(&w_addr).unwrap().1, w_owner, "address round-trips to owner");
    let w_kp_hex = w_kp_tree.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect::<String>();
    let w_leafkp_hex = specie_prover::xmss_w24::wots_kp_for_leaf(&c24, &w_kp_tree, w_leaf_index)
        .iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect::<String>();
    let wallet_kats = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"rules_version\": {rules},\n  \"kdf\": {{ \"dom_drv\": \"0x53445256\", \"dom_wsk\": \"0x57534b30\", \"dom_wkp\": \"0x574b5030\", \"dom_salt\": \"0x57534c30\", \"dom_bnce\": \"0x424e4345\", \"dom_rsalt\": \"0x52534c30\", \"dom_vlt\": \"0x564c5430\", \"gap_limit\": 1, \"change_receive\": 0, \"change_internal\": 1 }},\n  \"vector\": {{\n    \"bip39_seed_hex\": \"{bip}\",\n    \"account\": {acct}, \"change\": {chg}, \"address_index\": {idx},\n    \"address_seed_hex\": \"{aseed}\",\n    \"owner\": \"{owner}\",\n    \"owner_wire_hex\": \"{owner_w}\",\n    \"kp_tree\": \"{kp}\",\n    \"leaf_index\": {lidx},\n    \"leaf_pk\": \"{leafpk}\",\n    \"kp_seed_leaf\": \"{leafkp}\",\n    \"output_salt\": \"{salt}\",\n    \"nonce_word\": \"{nonce}\",\n    \"recipient_salt\": \"{rsalt}\",\n    \"recipient_salt_index\": 0,\n    \"recipient_salt_1\": \"{rsalt1}\",\n    \"vault_key\": \"{vault}\",\n    \"replay_blob_hex\": \"{replay}\",\n    \"replay_blob_bridge_lock_hex\": \"{replayv2}\",\n    \"address\": \"{addr}\",\n    \"address_testnet\": \"{addrt}\",\n    \"address_regtest\": \"{addrr}\",\n    \"message\": \"{msg}\",\n    \"sig_wire_hex\": \"{sig}\",\n    \"verify\": true\n  }},\n  \"coordinate_coverage\": {{\n    {coverage}\n  }}\n}}\n",
        spec = SPEC_VERSION, rules = RULES_VERSION,
        bip = header::hex(&w_bip39), acct = w_acct, chg = w_change, idx = w_index,
        aseed = header::hex(&w_addr_seed),
        owner = word_hex12(&w_owner), owner_w = header::hex(&word_bytes12(&w_owner)),
        kp = w_kp_hex, lidx = w_leaf_index, leafpk = word_hex12(&w_leaf_pk), leafkp = w_leafkp_hex,
        salt = word_hex12(&w_salt), nonce = word_hex12(&w_nonce),
        rsalt = word_hex12(&w_rsalt), rsalt1 = word_hex12(&w_rsalt1),
        vault = word_hex12(&w_vault), replay = header::hex(&w_replay), replayv2 = header::hex(&w_replay_v2),
        coverage = coverage,
        addr = w_addr, addrt = w_addr_test, addrr = w_addr_reg,
        msg = word_hex12(&w_msg), sig = header::hex(&w_sig),
    );

    {
        const GAP: u32 = 1;
        const MAT: u64 = 128;
        struct Out { acct: u32, chg: u32, idx: u32, amt: u64, h: u64, cb: bool, spent: bool }
        fn scan(outs: &[Out], accounts: &[u32], tip: u64)
            -> (Vec<(u32, u32, u32, u64)>, u64, u64, Vec<(u32, u32, i64)>) {
            let (mut spend, mut bal, mut imm, mut hi) = (Vec::new(), 0u64, 0u64, Vec::new());
            for &a in accounts {
                for b in [0u32, 1u32] {
                    let (mut run, mut i, mut top) = (0u32, 0u32, -1i64);
                    loop {
                        let here: Vec<&Out> =
                            outs.iter().filter(|o| o.acct == a && o.chg == b && o.idx == i).collect();
                        if here.is_empty() {
                            run += 1;
                            if run >= GAP { break; }
                        } else {
                            run = 0;
                            top = i as i64;
                            for o in here {
                                if o.spent { continue; }
                                if o.cb && tip.saturating_sub(o.h) < MAT { imm += o.amt; }
                                else { spend.push((a, b, i, o.amt)); bal += o.amt; }
                            }
                        }
                        i += 1;
                    }
                    hi.push((a, b, top));
                }
            }
            (spend, bal, imm, hi)
        }
        let owner_cache: std::cell::RefCell<std::collections::HashMap<(u32, u32, u32), String>> =
            std::cell::RefCell::new(std::collections::HashMap::new());
        let owner_of = |a: u32, b: u32, i: u32| -> String {
            if let Some(s) = owner_cache.borrow().get(&(a, b, i)) { return s.clone(); }
            let s = word_hex12(&wallet_kdf::xmss_root_from_seed(&c24, &wallet_kdf::derive_address_seed(&c24, &w_bip39, a, b, i)));
            owner_cache.borrow_mut().insert((a, b, i), s.clone());
            s
        };
        let scenarios: Vec<(&str, u64, Vec<u32>, Vec<Out>, Vec<(u32, u32, u32)>)> = vec![
            ("combined",
             300, vec![0], vec![
                Out { acct: 0, chg: 0, idx: 0, amt: 10_000_000, h: 50,  cb: false, spent: false },
                Out { acct: 0, chg: 0, idx: 1, amt: 5_000_000,  h: 60,  cb: false, spent: true  },
                Out { acct: 0, chg: 0, idx: 3, amt: EMISSION_INITIAL, h: 50,  cb: true,  spent: false },
                Out { acct: 0, chg: 0, idx: 2, amt: EMISSION_INITIAL, h: 290, cb: true,  spent: false },
                Out { acct: 0, chg: 1, idx: 0, amt: 3_000_000,  h: 70,  cb: false, spent: false },
             ], vec![]),
            ("hole_stops_scan",
             300, vec![0], vec![
                Out { acct: 0, chg: 0, idx: 0,  amt: 1_000_000,  h: 10, cb: false, spent: false },
                Out { acct: 0, chg: 0, idx: 25, amt: 99_000_000, h: 20, cb: false, spent: false },
             ], vec![]),
            ("signed_continues_scan",
             300, vec![0], vec![
                Out { acct: 0, chg: 0, idx: 0, amt: 2_000_000, h: 10, cb: false, spent: false },
                Out { acct: 0, chg: 0, idx: 1, amt: 7_000_000, h: 15, cb: false, spent: true  },
                Out { acct: 0, chg: 0, idx: 2, amt: 4_000_000, h: 20, cb: false, spent: false },
             ], vec![]),
            ("restore_quarantine",
             300, vec![0], vec![
                Out { acct: 0, chg: 0, idx: 0, amt: 8_000_000, h: 50, cb: false, spent: false },
                Out { acct: 0, chg: 0, idx: 1, amt: 4_000_000, h: 60, cb: false, spent: false },
             ], vec![(0, 0, 1)]),
        ];
        let mut vecs = String::new();
        for (vi, (name, tip, accts, outs, mempool)) in scenarios.iter().enumerate() {
            let (spend, bal, imm, hi) = scan(outs, accts, *tip);
            let quar: Vec<(u32, u32, u32)> =
                spend.iter().map(|(a, b, i, _)| (*a, *b, *i)).filter(|k| mempool.contains(k)).collect();
            let outs_j = outs.iter().map(|o| format!(
                "        {{ \"account\": {}, \"change\": {}, \"index\": {}, \"amount\": {}, \"height\": {}, \"coinbase\": {}, \"spent\": {}, \"owner\": \"{}\" }}",
                o.acct, o.chg, o.idx, o.amt, o.h, o.cb, o.spent, owner_of(o.acct, o.chg, o.idx)
            )).collect::<Vec<_>>().join(",\n");
            let spend_j = spend.iter().map(|(a, b, i, amt)| format!(
                "        {{ \"account\": {a}, \"change\": {b}, \"index\": {i}, \"amount\": {amt} }}"
            )).collect::<Vec<_>>().join(",\n");
            let mempool_j = mempool.iter().map(|(a, b, i)| format!(
                "        {{ \"account\": {a}, \"change\": {b}, \"index\": {i}, \"owner\": \"{}\" }}", owner_of(*a, *b, *i)
            )).collect::<Vec<_>>().join(",\n");
            let quar_j = quar.iter().map(|(a, b, i)| format!(
                "          {{ \"account\": {a}, \"change\": {b}, \"index\": {i} }}"
            )).collect::<Vec<_>>().join(",\n");
            let hi_j = hi.iter().filter(|(_, _, t)| *t >= 0).map(|(a, b, t)| format!(
                "\"{a}/{b}\": {t}"
            )).collect::<Vec<_>>().join(", ");
            let accts_j = accts.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(", ");
            vecs.push_str(&format!(
                "    {{\n      \"name\": \"{name}\",\n      \"tip_height\": {tip},\n      \"accounts\": [{accts_j}],\n      \"chain_outputs\": [\n{outs_j}\n      ],\n      \"mempool_spends\": [\n{mempool_j}\n      ],\n      \"expected\": {{\n        \"spendable\": [\n{spend_j}\n        ],\n        \"balance\": {bal},\n        \"immature\": {imm},\n        \"quarantined\": [\n{quar_j}\n        ],\n        \"scanned_highest_index\": {{ {hi_j} }}\n      }}\n    }}{}",
                if vi + 1 < scenarios.len() { ",\n" } else { "\n" }
            ));
        }
        let recovery_kats = format!(
            "{{\n  \"spec_version\": \"{spec}\",\n  \"rules_version\": {rules},\n  \"params\": {{ \"gap_limit\": {gap}, \"coinbase_maturity\": {mat}, \"confirmation_gate_D\": 6, \"branches\": [0, 1] }},\n  \"bip39_seed_hex\": \"{bip}\",\n  \"vectors\": [\n{vecs}  ]\n}}\n",
            spec = SPEC_VERSION, rules = RULES_VERSION, gap = GAP, mat = MAT, bip = header::hex(&w_bip39),
        );
        let mut merged = wallet_kats.trim_end().trim_end_matches('}').to_string();
        merged.push_str(",\n  \"recovery\": ");
        merged.push_str(recovery_kats.trim());
        merged.push_str("\n}\n");
        fs::write(out.join("wallet_kats.json"), merged).unwrap();
    }

    // spec: def:execroot
    use specie_prover::exec_root::exec_root_w24::{exec_digest_12_txbound, exec_leaf_12_txbound};
    use specie_prover::exec_root::{
        OP_BRIDGE_LOCK_RESERVE, OP_BRIDGE_REGISTER_INSERT, OP_BRIDGE_RELEASE_INSERT, OP_COINBASE_INSERT,
        OP_INPUT_DELETE, OP_OUTPUT_INSERT,
    };
    use specie_prover::hash::mint_commitment_12;
    let cw = |t: u32| -> Word12 { core::array::from_fn(|i| F::new(t.wrapping_mul(2654435761).wrapping_add(i as u32))) };
    // spec: def:execroot
    let exec_ops: [(u32, u32, u32, u64, Word12); 3] = [
        (OP_COINBASE_INSERT, 0, 7, 50_000_002, cw(1)),
        (OP_INPUT_DELETE,    1, 3, 1000,       cw(2)),
        (OP_OUTPUT_INSERT,   1, 9, 998,        cw(3)),
    ];
    let ops_tri: Vec<(u32, u32, u32, Word12)> = exec_ops.iter().map(|(t, ti, ix, _, com)| (*t, *ti, *ix, *com)).collect();
    let exec_root_v = exec_digest_12_txbound(&c24, &ops_tri);
    let exec_digest_empty = exec_digest_12_txbound(&c24, &[]);
    let (bb_dest, bb_nonce) = (cw(10), cw(11));
    // spec: def:registry
    let bb_chain = cw(1);
    let bb_mint = mint_commitment_12(&c24, 7, &bb_chain, &bb_dest, &bb_nonce);
    let bb_lockw = specie_prover::digest_w24::lock_word(specie_prover::state_machine::MIN_LOCK_AMOUNT);
    let bb_pair = hash_two_n12(&c24, &bb_lockw, &bb_mint);
    let bb_leaf = exec_leaf_12_txbound(&c24, OP_BRIDGE_LOCK_RESERVE, 1, 0, &bb_pair);
    let (rel_coin, rel_nf) = (cw(20), cw(21));
    let rel_pair = hash_two_n12(&c24, &rel_coin, &rel_nf);
    let rel_gross_a: u64 = 21_249;
    let rel_gross_b: u64 = 21_250;
    let rel_leaf = specie_prover::exec_root::exec_root_w24::exec_leaf_12_release(&c24, 1, 11, rel_gross_a, &rel_pair);
    let rel_leaf_b = specie_prover::exec_root::exec_root_w24::exec_leaf_12_release(&c24, 1, 11, rel_gross_b, &rel_pair);
    assert_ne!(rel_leaf, rel_leaf_b, "gross 21,249 vs 21,250 MUST produce distinct op-4 execution leaves");
    let reg_chain = specie_prover::bridge_register::chain_id_12(&c24, &specie_prover::bridge_register::param_words_of_12(&[0xA1, 0xA2]));
    let reg_pair = hash_two_n12(&c24, &reg_chain, &reg_chain);
    let reg_leaf = exec_leaf_12_txbound(&c24, OP_BRIDGE_REGISTER_INSERT, 1, 0, &reg_pair);
    let mtx_interleaved: Vec<(u32, u32, u32, Word12)> = vec![
        (OP_INPUT_DELETE,        1, 4, cw(30)),
        (OP_OUTPUT_INSERT,       1, 12, cw(31)),
        (OP_BRIDGE_LOCK_RESERVE, 1, 0, bb_pair),
        (OP_INPUT_DELETE,        2, 5, cw(32)),
        (OP_OUTPUT_INSERT,       2, 13, cw(33)),
    ];
    let mtx_trailing: Vec<(u32, u32, u32, Word12)> = vec![
        (OP_INPUT_DELETE,        1, 4, cw(30)),
        (OP_OUTPUT_INSERT,       1, 12, cw(31)),
        (OP_INPUT_DELETE,        2, 5, cw(32)),
        (OP_OUTPUT_INSERT,       2, 13, cw(33)),
        (OP_BRIDGE_LOCK_RESERVE, 2, 0, bb_pair),
    ];
    let mtx_root = exec_digest_12_txbound(&c24, &mtx_interleaved);
    let mtx_wrong = exec_digest_12_txbound(&c24, &mtx_trailing);
    assert_ne!(mtx_root, mtx_wrong, "interleaved and trailing lock orders MUST differ (else the KAT is vacuous)");
    // spec: rule:releaseheight
    let ramp_ops_excluded: Vec<(u32, u32, u32, Word12)> = vec![
        (OP_OUTPUT_INSERT,         1, 6, cw(41)),
    ];
    let ramp_excluded_root = exec_digest_12_txbound(&c24, &ramp_ops_excluded);
    let ramp_included_root = hash_two_n12(&c24, &ramp_excluded_root, &rel_leaf);
    assert_ne!(ramp_included_root, ramp_excluded_root, "ramp-release exclusion must be non-vacuous (op-4 must actually change the root when included)");
    let mtx_rows = mtx_interleaved.iter().map(|(t, ti, ix, com)| format!(
        "      {{ \"op_type\": {}, \"tx_index\": {}, \"index\": {}, \"commitment\": \"{}\", \"leaf\": \"{}\" }}",
        t, ti, ix, word_hex12(com), word_hex12(&exec_leaf_12_txbound(&c24, *t, *ti, *ix, com))
    )).collect::<Vec<_>>().join(",\n");
    let op_rows = exec_ops.iter().map(|(op_type, tx_index, ix, amount, com)| format!(
        "    {{ \"op_type\": {}, \"tx_index\": {}, \"index\": {}, \"amount\": {}, \"commitment\": \"{}\", \"leaf\": \"{}\" }}",
        op_type, tx_index, ix, amount, word_hex12(com), word_hex12(&exec_leaf_12_txbound(&c24, *op_type, *tx_index, *ix, com))
    )).collect::<Vec<_>>().join(",\n");
    let ops_alt: Vec<(u32, u32, u32, Word12)> = ops_tri.iter().map(|(t, ti, ix, com)| (*t, *ti, *ix + 1, *com)).collect();
    let exec_root_alt = exec_digest_12_txbound(&c24, &ops_alt);
    assert_ne!(exec_root_v, exec_root_alt, "placement must be root-visible (else the index limbs are not hashed)");
    let execution_kats = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"digest_width\": 24,\n  \"combiner\": \"md_fold_from_zero12\",\n  \"op_types\": {{ \"input_delete\": 0, \"output_insert\": 1, \"coinbase_insert\": 2, \"bridge_lock_reserve\": 3, \"bridge_release_insert\": 4, \"bridge_register_insert\": 5 }},\n  \"ops\": [\n{}\n  ],\n  \"execution_root\": \"{root}\",\n  \"execution_root_alt_placement\": \"{rootalt}\",\n  \"empty_block_check\": {{ \"executionRoot_empty\": \"{empty}\"  }},\n  \"bridge_lock_sample\": {{ \"op_type\": 3, \"chain_id\": \"{bbcid}\", \"mint_selector\": 7, \"a_lock\": {bblk}, \"dest_word\": \"{bbd}\", \"nonce_word\": \"{bbn}\", \"lock_word\": \"{bbc}\", \"mint_commitment\": \"{bbm}\", \"pair\": \"{bbp}\", \"leaf\": \"{bbl}\"  }},\n  \"bridge_release_sample\": {{ \"op_type\": 4, \"tx_index\": 1, \"index\": 11, \"gross\": {rlga}, \"net_at_terminal_40bps\": 21165, \"released_coin\": \"{rlc}\", \"nf\": \"{rln}\", \"pair\": \"{rlp}\", \"leaf\": \"{rll}\"  }},\n  \"bridge_release_gross_rounding_pair\": {{ \"tx_index\": 1, \"index\": 11, \"shared_net_at_40bps\": 21165, \"pair\": \"{rlp}\", \"gross_a\": {rlga}, \"leaf_a\": \"{rll}\", \"gross_b\": {rlgb}, \"leaf_b\": \"{rllb}\" }},\n  \"bridge_register_sample\": {{ \"op_type\": 5, \"chain_id\": \"{rgc}\", \"pair\": \"{rgp}\", \"leaf\": \"{rgl}\"  }},\n  \"bridge_lock_multitx_block\": {{\n    \"ops\": [\n{mtxrows}\n    ],\n    \"execution_root\": \"{mtxroot}\",\n    \"wrong_trailing_root\": \"{mtxwrong}\"\n  }},\n  \"ramp_release_noop\": {{\n    \"agg_lag\": {agglag},\n    \"ops\": [\n      {{ \"op_type\": 1, \"tx_index\": 1, \"index\": 6, \"commitment\": \"{ramco}\" }},\n      {{ \"op_type\": 4, \"tx_index\": 1, \"index\": 11, \"gross\": {rlga}, \"pair\": \"{rlp}\" }}\n    ],\n    \"included_root\": \"{rampin}\",\n    \"excluded_root\": \"{rampout}\"\n  }}\n}}\n",
        op_rows, spec = SPEC_VERSION, root = word_hex12(&exec_root_v), rootalt = word_hex12(&exec_root_alt), empty = word_hex12(&exec_digest_empty),
        mtxrows = mtx_rows, mtxroot = word_hex12(&mtx_root), mtxwrong = word_hex12(&mtx_wrong),
        agglag = specie_prover::state_machine::AGG_LAG, ramco = word_hex12(&cw(41)),
        rampin = word_hex12(&ramp_included_root), rampout = word_hex12(&ramp_excluded_root),
        bbd = word_hex12(&bb_dest), bbn = word_hex12(&bb_nonce),
        bbcid = word_hex12(&bb_chain), bblk = specie_prover::state_machine::MIN_LOCK_AMOUNT,
        bbc = word_hex12(&bb_lockw), bbm = word_hex12(&bb_mint), bbp = word_hex12(&bb_pair), bbl = word_hex12(&bb_leaf),
        rlga = rel_gross_a, rlgb = rel_gross_b,
        rlc = word_hex12(&rel_coin), rln = word_hex12(&rel_nf), rlp = word_hex12(&rel_pair), rll = word_hex12(&rel_leaf), rllb = word_hex12(&rel_leaf_b),
        rgc = word_hex12(&reg_chain), rgp = word_hex12(&reg_pair), rgl = word_hex12(&reg_leaf),
    );
    fs::write(out.join("execution_kats.json"), execution_kats).unwrap();

    let bfn = |name: &str, b: u64, payload: u64, load: u64| -> String {
        format!(
            "    {{ \"name\": \"{name}\", \"b\": \"{b}\", \"payload_len\": \"{payload}\", \"load\": \"{load}\", \"next\": \"{}\" }}",
            base_fee_next(b, payload, load)
        )
    };
    let scf = |name: &str, height: u64, sum_in: u64| -> String {
        format!(
            "    {{ \"name\": \"{name}\", \"height\": \"{height}\", \"sum_in\": \"{sum_in}\", \"sec\": \"{}\" }}",
            sec_fee(height, sum_in)
        )
    };
    let fee_model_kats = format!(
        "{{\n  \"base_fee_next\": [\n{}\n  ],\n  \"sec_fee\": [\n{}\n  ]\n}}\n",
        [
            bfn("genesis_floor_empty", F_FEE, 0, 0),
            bfn("steady_at_byte_target", 1000, TARGET_PAYLOAD, 0),
            bfn("steady_at_load_target", 1000, 0, TARGET_LOAD),
            bfn("byte_full_raises", 1000, 2 * TARGET_PAYLOAD, 0),
            bfn("load_full_raises", 1000, 0, 2 * TARGET_LOAD),
            bfn("max_metric_load_binds_over_bytes", 1000, TARGET_PAYLOAD, 2 * TARGET_LOAD),
            bfn("empty_decreases", 1000, 0, 0),
            bfn("empty_small_decreases_by_one", 7, 0, 0),
            bfn("empty_small_reaches_floor", 3, 0, 0),
            bfn("empty_at_floor_holds", F_FEE, 0, 0),
            bfn("one_unit_byte_deficit_lowers", 1000, TARGET_PAYLOAD - 1, 0),
            bfn("one_unit_load_deficit_lowers", 1000, 0, TARGET_LOAD - 1),
            bfn("cap_full_at_cap_holds", specie_prover::state_machine::BASE_FEE_MAX, 2 * TARGET_PAYLOAD, 0),
            bfn("cap_crossing_saturates", specie_prover::state_machine::BASE_FEE_MAX - 10, 0, 2 * TARGET_LOAD),
            bfn("cap_u64_parent_clamps_down", u64::MAX, 2 * TARGET_PAYLOAD, 0),
            bfn("cap_decrease_recovers", specie_prover::state_machine::BASE_FEE_MAX, 0, 0),
        ]
        .join(",\n"),
        {
            let mut v: Vec<String> = (0..=12u64)
                .map(|k| scf(&format!("epoch{k}"), k * HALVING_INTERVAL, 1_000_000))
                .collect();
            v.push(scf("epoch6_floor_remainder", 6 * HALVING_INTERVAL, 1_234_567));
            v.push(scf("epoch7_floor_remainder", 7 * HALVING_INTERVAL, 999_999));
            v.push(scf("epoch8_floor_remainder", 8 * HALVING_INTERVAL, 1_234_567));
            v.push(scf("epoch9_floor_remainder", 9 * HALVING_INTERVAL, 999_999));
            v.push(scf("epoch0_floor_remainder", 0, 1_234_567));
            v.push(scf("epoch0_rounds_to_zero", 0, 2_499));
            v.push(scf("epoch0_first_paying_unit", 0, 2_500));
            v.push(scf("terminal_first_paying_unit", 11 * HALVING_INTERVAL, 500));
            v.push(scf("epoch6_last_height", 7 * HALVING_INTERVAL - 1, 1_000_000));
            v.push(scf("terminal_widest_gross", 11 * HALVING_INTERVAL,
                       MAX_INPUTS as u64 * specie_prover::hash::A_MAX));
            v.join(",\n")
        },
    );
    fs::write(out.join("fee_model_kats.json"), fee_model_kats).unwrap();

    // spec: rule:basefee
    use specie_prover::state_machine::{block_load as bld, payload_vbytes};
    let occ = |name: &str, cb: u64, txs: &[(u8, usize, usize)], rel: u64, matured: u64| -> String {
        let (tin, tout) = txs.iter().fold((0u64, 0u64), |(i, o), t| (i + t.1 as u64, o + t.2 as u64));
        let (v2, v3) = txs.iter().fold((0u64, 0u64), |(a, b), t| (a + (t.0 == 2) as u64, b + (t.0 == 3) as u64));
        let txs_s = txs.iter().map(|(v, i, o)| format!("{v}:{i}:{o}")).collect::<Vec<_>>().join(",");
        format!(
            "    {{ \"name\": \"{name}\", \"coinbase_outputs\": \"{cb}\", \"txs\": \"{txs_s}\", \"releases\": \"{rel}\", \"matured\": \"{matured}\", \"payload_vbytes\": \"{}\", \"load\": \"{}\" }}",
            payload_vbytes(cb, txs.iter().copied(), rel), bld(cb, tin, tout, v2, v3, rel)
        )
    };
    let occupancy_kats = format!(
        "{{\n  \"spec_version\": \"{spec}\",\n  \"body_framing_bytes\": {bf}, \"coinbase_output_vbytes\": {cv}, \"release_vbytes\": {rv},\n  \"vectors\": [\n{}\n  ]\n}}\n",
        [
            occ("coinbase_only", 1, &[], 0, 0),
            occ("coinbase_two_outputs_only", 2, &[], 0, 0),
            occ("v1_1in_1out", 1, &[(1, 1, 1)], 0, 0),
            occ("v1_1in_2out_reference", 1, &[(1, 1, 2)], 0, 0),
            occ("v1_32in_1out", 1, &[(1, 32, 1)], 0, 0),
            occ("v1_1in_32out", 1, &[(1, 1, 32)], 0, 0),
            occ("v1_32in_32out", 1, &[(1, 32, 32)], 0, 0),
            occ("v2_lock_1in_1out", 1, &[(2, 1, 1)], 0, 0),
            occ("v3_register_1in_1out", 1, &[(3, 1, 1)], 0, 0),
            occ("v1_with_one_release", 1, &[(1, 1, 1)], 1, 0),
            occ("v1_with_two_releases", 1, &[(1, 1, 1)], 2, 0),
            occ("matured_only_not_priced", 1, &[], 0, 1),
            occ("v1_with_matured_not_priced", 1, &[(1, 1, 1)], 0, 1),
            occ("mixed_all_shapes", 2, &[(1, 3, 2), (2, 1, 1), (3, 1, 1), (1, 1, 1)], 1, 1),
            occ("many_v1_1in_1out_x100", 1, &(0..100).map(|_| (1u8, 1usize, 1usize)).collect::<Vec<_>>(), 0, 0),
            occ("load_binds_32x_32in_1out", 1, &(0..32).map(|_| (1u8, 32usize, 1usize)).collect::<Vec<_>>(), 0, 0),
            occ("segs_bind_31x_1in_32out", 1, &(0..31).map(|_| (1u8, 1usize, 32usize)).collect::<Vec<_>>(), 0, 0),
        ]
        .join(",\n"),
        spec = SPEC_VERSION,
        bf = specie_prover::state_machine::BODY_FRAMING_BYTES,
        cv = specie_prover::state_machine::COINBASE_OUTPUT_VBYTES,
        rv = specie_prover::state_machine::RELEASE_VBYTES,
    );
    fs::write(out.join("occupancy_kats.json"), occupancy_kats).unwrap();

    {
        use specie_prover::history_w24::{leaf, prove, Frontier, MemStore, HIST_MAX_HEIGHT, HIST_PEAKS};
        use specie_prover::hash::{DOM_HIST_BAG, DOM_HIST_LEAF, DOM_HIST_NODE};
        let idn = |i: u64| -> [u8; 32] { let mut b = [0u8; 32]; b[..8].copy_from_slice(&i.to_le_bytes()); b[31] = 0xA5; b };
        let hex32 = |b: &[u8; 32]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
        let peaks_json = |f: &Frontier| f.peaks.iter().map(|p| format!("\"{}\"", word_hex12(p))).collect::<Vec<_>>().join(", ");
        const N: u64 = 40;
        let mut f = Frontier::empty();
        let mut store = MemStore::new();
        let mut steps = Vec::new();
        let mut f7: Option<Frontier> = None;
        let mut store7: Option<MemStore> = None;
        for i in 0..N {
            let l = leaf(&c24, &idn(i));
            f.append(&c24, &l).unwrap();
            store.push(&c24, l);
            steps.push(format!("    {{ \"count\": {}, \"peaks\": [{}], \"root\": \"{}\" }}", f.count, peaks_json(&f), word_hex12(&f.root(&c24))));
            if f.count == 7 { f7 = Some(f.clone()); store7 = Some(store.clone()); }
        }
        let (f7, store7) = (f7.unwrap(), store7.unwrap());
        let receipt = |fr: &Frontier, st: &MemStore, h: u64| -> String {
            let p = prove(st, h).unwrap();
            let (slot, start) = fr.covering_peak(h).unwrap();
            format!("    {{ \"against_count\": {}, \"height\": {h}, \"peak_slot\": {slot}, \"interval_start\": {start}, \"path\": [{}] }}",
                fr.count, p.path.iter().map(|w| format!("\"{}\"", word_hex12(w))).collect::<Vec<_>>().join(", "))
        };
        let mut receipts: Vec<String> = (0..7u64).map(|h| receipt(&f7, &store7, h)).collect();
        receipts.extend([0u64, 1, 2, 7, 8, 31, 39].iter().map(|&h| receipt(&f, &store, h)));
        let synth = |count: u64| Frontier { peaks: core::array::from_fn(|i| if (count >> i) & 1 == 1 { leaf(&c24, &idn(i as u64)) } else { specie_prover::poseidon2_w24::ZERO12 }), count };
        let mut cap = synth(HIST_MAX_HEIGHT);
        let cap_entering_root = word_hex12(&cap.root(&c24));
        cap.append(&c24, &leaf(&c24, &idn(0xCAFE))).unwrap();
        let history_kats = format!(
            "{{\n  \"spec_version\": \"{spec}\",\n  \"hist_peaks\": {hp},\n  \"hist_max_height\": {hmh},\n  \"dom_hist_leaf\": \"0x{dl:08x}\", \"dom_hist_node\": \"0x{dn:08x}\", \"dom_hist_bag\": \"0x{db:08x}\",\n  \"leaf_ids\": [{ids}],\n  \"steps\": [\n{steps}\n  ],\n  \"receipts\": [\n{receipts}\n  ],\n  \"capacity\": {{ \"entering_count\": {hmh}, \"entering_root\": \"{cer}\", \"exit_count\": {ec}, \"exit_root\": \"{cxr}\", \"appended_leaf_id\": \"{cid}\" }}\n}}\n",
            spec = SPEC_VERSION, hp = HIST_PEAKS, hmh = HIST_MAX_HEIGHT, dl = DOM_HIST_LEAF, dn = DOM_HIST_NODE, db = DOM_HIST_BAG,
            ids = (0..N).map(|i| format!("\"{}\"", hex32(&idn(i)))).collect::<Vec<_>>().join(", "),
            steps = steps.join(",\n"), receipts = receipts.join(",\n"),
            cer = cap_entering_root, ec = cap.count, cxr = word_hex12(&cap.root(&c24)), cid = hex32(&idn(0xCAFE)),
        );
        fs::write(out.join("history_accumulator_kats.json"), history_kats).unwrap();
    }

    let version = format!(
        "{{ \"export_version\": {ev}, \"spec_version\": \"{sv}\", \"rules_version\": {rv} }}\n",
        ev = EXPORT_VERSION, sv = SPEC_VERSION, rv = RULES_VERSION,
    );
    fs::write(out.join("VERSION"), version).unwrap();

    println!("wrote conformance export v{EXPORT_VERSION} (spec v{SPEC_VERSION}) to {}", out.display());
}
