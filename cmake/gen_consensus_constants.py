#!/usr/bin/env python3
"""Generate node/src/consensus/consensus_constants.h from conformance/consensus_constants.json.
The JSON file is the single source of consensus parameters; the C++ node reads them through
the generated header. The build checks the generated header against the committed copy.

Usage: gen_consensus_constants.py <consensus_constants.json> <out_header.h>
"""
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Generate node/src/consensus/consensus_constants.h from
# conformance/consensus_constants.json. The build checks the generated header
# against the committed copy.
#
# Usage: gen_consensus_constants.py <consensus_constants.json> <out_header.h>

import json, sys

INT_KEYS = [
    "rules_version", "max_inputs", "max_outputs", "units_per_coin", "a_max",
    "f_fee_units", "floor_units", "emission_initial_units",
    "halving_interval_blocks", "block_interval_seconds", "asert_halflife_seconds",
    "tree_depth", "ring_slots", "ring_depth", "coinbase_maturity_blocks",
    "header_bytes", "prefix_bytes",
    "pow_dom", "pow_dom_outer", "pow_words", "pow_limbs", "pow_digest_bytes",
    "max_release_amount_units",
]
OFFSET_ORDER = ["n_version", "hash_prev_block", "payload_root", "n_time", "n_bits",
                "n_nonce", "state_root", "rules_version", "extra_nonce",
                "ring_root", "execution_root", "bridge_root", "base_fee", "hash_pow"]

def main():
    src, out = sys.argv[1], sys.argv[2]
    c = json.load(open(src))
    L = []
    w = L.append
    w("// AUTO-GENERATED from conformance/consensus_constants.json — DO NOT EDIT.")
    w("// Regenerate: python3 cmake/gen_consensus_constants.py \\")
    w("//   conformance/consensus_constants.json node/src/consensus/consensus_constants.h")
    w("#ifndef SPECIE_CONSENSUS_CONSTANTS_H")
    w("#define SPECIE_CONSENSUS_CONSTANTS_H")
    w("")
    w("#include <cstdint>")
    w("#include <string_view>")
    w("")
    w("namespace specie::consensus {")
    w("")
    w(f'inline constexpr std::string_view SPEC_VERSION = "{c["spec_version"]}";')
    w(f'inline constexpr std::string_view PARAMETER_DIGEST_SHA256 = "{c["parameter_digest_sha256"]}";')
    w("")
    for k in INT_KEYS:
        if k in c:
            w(f"inline constexpr int64_t {k.upper()} = {c[k]};")
    if "dom_last_output" in c:
        w(f"inline constexpr uint32_t DOM_LAST_OUTPUT = 0x{int(str(c['dom_last_output']), 16):08x};")
    w("")
    off = c["header_offsets"]
    for k in OFFSET_ORDER:
        if k in off:
            w(f"inline constexpr std::size_t OFF_{k.upper()} = {off[k]};")
    w("")
    w(f'inline constexpr std::string_view R_GENESIS_HEX = "{c["r_genesis"]}";')
    if "q_genesis" in c:
        w(f'inline constexpr std::string_view Q_GENESIS_HEX = "{c["q_genesis"]}";')
    w("")
    if "bridge" in c:
        b = c["bridge"]
        dom = int(str(b["dom_bridge_mint"]), 16)
        w(f"inline constexpr uint8_t  TX_VERSION_BRIDGE_LOCK = {b['tx_version_bridge_lock']};")
        w(f"inline constexpr uint32_t OP_BRIDGE_LOCK_RESERVE = {b['op_bridge_lock_reserve']};")
        w(f"inline constexpr uint32_t DOM_BRIDGE_MINT = 0x{dom:08x};  // \"BMNT\"")
        for key, name in (("op_input_delete", "OP_INPUT_DELETE"),
                          ("op_output_insert", "OP_OUTPUT_INSERT"),
                          ("op_coinbase_insert", "OP_COINBASE_INSERT")):
            if key in b:
                w(f"inline constexpr uint32_t {name} = {b[key]};")
        if "tx_version_bridge_register" in b:
            w(f"inline constexpr uint8_t  TX_VERSION_BRIDGE_REGISTER = {b['tx_version_bridge_register']};")
        if "op_bridge_release" in b:
            w(f"inline constexpr uint32_t OP_BRIDGE_RELEASE = {b['op_bridge_release']};")
        if "op_bridge_register" in b:
            w(f"inline constexpr uint32_t OP_BRIDGE_REGISTER = {b['op_bridge_register']};")
        if "bridge_maturity_headers" in b:
            w(f"inline constexpr int64_t  BRIDGE_MATURITY_HEADERS = {b['bridge_maturity_headers']};")
        w("")
    if "max_payload_bytes" in c:
        w(f"inline constexpr int64_t MAX_PAYLOAD_BYTES = {c['max_payload_bytes']};")
    if "release_vbytes" in c:
        w(f"inline constexpr int64_t RELEASE_VBYTES = {c['release_vbytes']};")
    if "max_payload_bytes" in c or "release_vbytes" in c:
        w("")
    if "fee_model" in c:
        fm = c["fee_model"]
        w(f"inline constexpr int64_t TARGET_PAYLOAD_BYTES = {fm['target_payload_bytes']};")
        w(f"inline constexpr int64_t BASE_FEE_MAX_CHANGE_DENOM = {fm['base_fee_max_change_denom']};")
        if "base_fee_max" in fm:
            w(f"inline constexpr int64_t BASE_FEE_MAX = {fm['base_fee_max']};")
        w(f"inline constexpr int64_t BASE_FEE_GENESIS = {fm['base_fee_genesis']};")
        w(f"inline constexpr int64_t VSIZE_REF = {fm['vsize_ref']};")
        w(f"inline constexpr int64_t WIRE_SIG_LEN = {fm['wire_sig_len']};")
        if "sec_fee_bps_terminal" in fm:
            w(f"inline constexpr int64_t SEC_FEE_BPS_TERMINAL = {fm['sec_fee_bps_terminal']};")
        if "sec_fee_bps_by_epoch" in fm:
            eps = ", ".join(str(x) for x in fm["sec_fee_bps_by_epoch"])
            w(f"inline constexpr int64_t SEC_FEE_BPS_BY_EPOCH[] = {{{eps}}};")
        for key, name in (("dom_hist_leaf", "DOM_HIST_LEAF"),
                          ("dom_hist_node", "DOM_HIST_NODE"),
                          ("dom_hist_bag", "DOM_HIST_BAG")):
            if key in fm:
                w(f"inline constexpr uint32_t {name} = 0x{int(str(fm[key]), 16):08x};")
        w("")
    if "registration" in c and "registration_fee_units" in c["registration"]:
        w(f"inline constexpr int64_t REGISTRATION_FEE_UNITS = {c['registration']['registration_fee_units']};")
        w("")
    if "registration" in c:
        r = c["registration"]
        if "dom_vk_commit" in r:
            w(f"inline constexpr uint32_t DOM_VK_COMMIT = 0x{int(str(r['dom_vk_commit']), 16):08x};")
        if "max_bridge_proofs" in r:
            w("// Maximum total bridge operations per block (locks, registrations and releases).")
            w(f"inline constexpr int64_t MAX_BRIDGE_PROOFS = {r['max_bridge_proofs']};")
        if "max_release_batches" in r:
            w("// Maximum independent Π_meta release batch proofs per block.")
            w(f"inline constexpr int64_t MAX_RELEASE_BATCHES = {r['max_release_batches']};")
        if "min_lock_amount_units" in r:
            w("// Minimum v2 BRIDGE_LOCK amount.")
            w(f"inline constexpr int64_t MIN_LOCK_AMOUNT_UNITS = {r['min_lock_amount_units']};")
        if "dom_burn_batch" in r:
            w(f"inline constexpr uint32_t DOM_BURN_BATCH = 0x{int(str(r['dom_burn_batch']), 16):08x};")
        if "anchor_window" in r:
            w("// Release anchor window; 1 requires equality with the registry anchor.")
            w(f"inline constexpr int64_t ANCHOR_WINDOW = {r['anchor_window']};")
        if "max_bridge_proofs" in r or "anchor_window" in r:
            w("")
        if "envelope_conformance" in r:
            ec = r["envelope_conformance"]
            for key, typ in (("dom_release_vk", "uint32_t"), ("dom_anchor_vk", "uint32_t")):
                if key in ec:
                    w(f"inline constexpr {typ} {key.upper()} = 0x{int(str(ec[key]), 16):08x};")
            for key in ("curated_release_verifier_id", "curated_anchor_verifier_id", "field_id", "hash_id",
                        "release_pi_schema_id", "anchor_pi_schema_id", "release_trace_width",
                        "release_num_pis", "min_log_blowup", "min_num_queries", "min_pow_bits"):
                if key in ec:
                    w(f"inline constexpr uint32_t ENV_{key.upper()} = {ec[key]};")
            w("")
    if "aggregate_consensus" in c:
        ac = c["aggregate_consensus"]
        w(f"inline constexpr int64_t AGG_LAG = {ac['agg_lag']};")
        w(f"inline constexpr int64_t MAX_AGG_SIZE = {ac['max_agg_size']};")
        if "seg_per_sig_equiv" in ac:
            w(f"inline constexpr int64_t SEG_PER_SIG_EQUIV = {ac['seg_per_sig_equiv']};")
        if "top_sig_class" in ac:
            w(f"inline constexpr int64_t TOP_SIG_CLASS = {ac['top_sig_class']};")
        sig = ", ".join(str(x) for x in ac["sig_classes"])
        w(f"inline constexpr int64_t SIG_CLASSES[] = {{{sig}}};")
        w("")
    w("")
    w("}  // namespace specie::consensus")
    w("")
    w("#endif  // SPECIE_CONSENSUS_CONSTANTS_H")
    open(out, "w").write("\n".join(L) + "\n")
    print(f"generated {out} from {src}")

if __name__ == "__main__":
    main()
