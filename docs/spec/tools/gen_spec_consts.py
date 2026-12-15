#!/usr/bin/env python3
"""Generate docs/spec/generated/consts.tex from conformance/consensus_constants.json.

The conformance JSON is the machine-checked single source of truth for consensus constants
(CI checks native Rust, the in-circuit AIR and the C++ node against it). This script binds the
spec to that source: each numeric constant the spec displays is emitted as a LaTeX macro
(\\val...), so the spec carries the JSON values by construction. ci/spec_lint.sh fails if the
committed consts.tex is stale. Only constants with a machine source are emitted; the rest stay
hand-written in the spec.

Usage:  python3 docs/spec/tools/gen_spec_consts.py           # writes consts.tex
        python3 docs/spec/tools/gen_spec_consts.py --check   # exit 1 if the file would change
"""
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
JSON_PATH = os.path.join(ROOT, "conformance", "consensus_constants.json")
VERSION_PATH = os.path.join(ROOT, "conformance", "VERSION")
OUT_PATH = os.path.join(ROOT, "docs", "spec", "generated", "consts.tex")


def grp(n):
    """Formats an integer with LaTeX thousands separators, e.g. 21000 -> 21{,}000."""
    return "{,}".join(f"{n:,}".split(","))


def sci_approx(n):
    """Formats an integer as a two-decimal mantissa times a power of ten in LaTeX."""
    e = len(str(n)) - 1
    mant = n / (10 ** e)
    return f"{mant:.2f}\\times10^{{{e}}}"


def sec_fee_schedule(bps_by_epoch, terminal):
    """Splits the security-fee array into leading zeros, a rising ramp and the terminal rate."""
    n = len(bps_by_epoch)
    zero_max = -1
    while zero_max + 1 < n and bps_by_epoch[zero_max + 1] == 0:
        zero_max += 1
    ramp = bps_by_epoch[zero_max + 1:]
    return {
        "zero_max": zero_max,
        "ramp": ", ".join(str(x) for x in ramp),
        "ramp_from": zero_max + 1,
        "ramp_to": n - 1,
        "terminal": terminal,
        "terminal_from": n,
    }


def _kat_root(filename, key):
    """Reads a 96-hex genesis root from a conformance KAT file, failing if malformed."""
    path = os.path.join(ROOT, "conformance", filename)
    v = json.load(open(path))[key]
    if not (isinstance(v, str) and len(v) == 96):
        raise SystemExit(f"{filename}:{key} is not a 96-hex root")
    return v


def registry_genesis_root():
    return _kat_root("registry_kats.json", "genesis_root")


def nullifier_genesis_root():
    return _kat_root("nullifier_kats.json", "genesis_root")


def root_short(hexstr):
    """Abbreviates a 96-hex root to its first 8 and last 6 digits for the constants table."""
    return f"{hexstr[:8]}\\ldots{{}}{hexstr[-6:]}"


def main():
    with open(JSON_PATH) as f:
        c = json.load(f)
    with open(VERSION_PATH) as f:
        ver = json.load(f)
    fm = c["fee_model"]
    sig = c["signature"]
    br = c["bridge"]
    reg = c["registration"]
    depth = c["tree_depth"]
    upc = c["units_per_coin"]
    sched = sec_fee_schedule(fm["sec_fee_bps_by_epoch"], fm["sec_fee_bps_terminal"])

    def coins(units):
        s = f"{units / upc:.6f}".rstrip("0").rstrip(".")
        return s if s else "0"

    emi0, halv = c["emission_initial_units"], c["halving_interval_blocks"]
    total_units, k = 0, 0
    while (emi0 >> k) > 0:
        blocks = halv - (1 if k == 0 else 0)
        total_units += blocks * (emi0 >> k)
        k += 1
    total_supply_coins = grp(int(total_units // upc)) + f".{(total_units % upc) // (upc // 100):02d}"
    emission_zero_era = k

    macros = [
        ("valMAXINPUTS", str(c["max_inputs"])),
        ("valMAXOUTPUTS", str(c["max_outputs"])),
        ("valUNITSPERCOIN", grp(c["units_per_coin"])),
        ("valAMAX", grp(c["a_max"])),
        ("valMAXRELEASEAMOUNT", grp(c["max_release_amount_units"])),
        ("valFFEEUNITS", grp(c["f_fee_units"])),
        ("valFLOORUNITS", grp(c["floor_units"])),
        ("valBASEFEEDENOM", str(fm["base_fee_max_change_denom"])),
        ("valBASEFEEGENESIS", str(fm["base_fee_genesis"])),
        ("valBASEFEEMAX", grp(fm["base_fee_max"])),
        ("valHISTPEAKS", str(fm["hist_peaks"])),
        ("valHISTMAXHEIGHT", grp(fm["hist_max_height"])),
        ("valVSIZEREF", grp(fm["vsize_ref"])),
        ("valBODYFRAMINGBYTES", str(c["body_framing_bytes"])),
        ("valCOINBASEOUTVBYTES", str(c["coinbase_output_vbytes"])),
        ("valRELEASEVBYTES", str(c["release_vbytes"])),
        ("valSECBPSZEROMAX", str(sched["zero_max"])),
        ("valSECBPSRAMP", sched["ramp"]),
        ("valSECBPSRAMPFROM", str(sched["ramp_from"])),
        ("valSECBPSRAMPTO", str(sched["ramp_to"])),
        ("valSECBPSTERMINAL", str(sched["terminal"])),
        ("valSECBPSTERMINALFROM", str(sched["terminal_from"])),
        ("valEMISSIONINITIAL", grp(c["emission_initial_units"])),
        ("valHALVING", grp(c["halving_interval_blocks"])),
        ("valTREEDEPTH", str(depth)),
        ("valCAPACITY", f"2^{{{depth}}}"),
        ("valCAPACITYAPPROX", sci_approx(2 ** depth)),
        ("valXMSSHEIGHT", str(sig["tree_height"])),
        ("valXMSSCAPACITY", f"2^{{{sig['tree_height']}}}"),
        ("valXMSSCAPACITYNUM", grp(sig["signatures_per_address"])),
        ("valAUTHNODES", str(sig["auth_path_nodes"])),
        ("valWOTSW", str(sig["wots_w"])),
        ("valWOTSCHAINLEN", str(sig["wots_chain_len"])),
        ("valWOTSCHAINS", str(sig["wots_chains"])),
        ("valKPSEEDELEMS", str(sig["kp_seed_elems"])),
        ("valKPTREEELEMS", str(sig["kp_tree_elems"])),
        ("valWOTSPREFIXBYTES", grp(sig["wots_prefix_bytes"])),
        ("valSIGBYTES", grp(sig["sig_bytes"])),
        ("valDIGESTLIMBS", str(c["digest_limbs"])),
        ("valDIGESTWIDTH", str(c["digest_width"])),
        ("valRINGSLOTS", str(c["ring_slots"])),
        ("valRINGDEPTH", str(c["ring_depth"])),
        ("valCOINBASEMATURITY", str(c["coinbase_maturity_blocks"])),
        ("valBLOCKINTERVAL", grp(c["block_interval_seconds"])),
        ("valASERTHALFLIFE", grp(c["asert_halflife_seconds"])),
        ("valHEADERBYTES", grp(c["header_bytes"])),
        ("valPREFIXBYTES", grp(c["prefix_bytes"])),
        ("valMAXPAYLOAD", grp(c["max_payload_bytes"])),
        ("valAGGLAG", str(c["aggregate_consensus"]["agg_lag"])),
        ("valSIGCLASSES", ", ".join(str(x) for x in c["aggregate_consensus"]["sig_classes"])),
        ("valSIGCLASSTOP", grp(c["aggregate_consensus"]["sig_classes"][-1])),
        ("valSEGPERSIG", str(c["aggregate_consensus"]["seg_per_sig_equiv"])),
        ("valMAXAGGSIZE", grp(c["aggregate_consensus"]["max_agg_size"])),
        ("valPOWDOM", f"0x{c['pow_dom']:08X}"),
        ("valPOWDOMASCII", "".join(chr((c["pow_dom"] >> s) & 0xFF) for s in (24, 16, 8, 0))),
        ("valPOWWORDS", str(c["pow_words"])),
        ("valPOWLIMBS", str(c["pow_limbs"])),
        ("valPOWDIGESTBYTES", str(c["pow_digest_bytes"])),
        ("valRGENESISSHORT", root_short(c["r_genesis"])),
        ("valQGENESISSHORT", root_short(c["q_genesis"])),
        ("valBRIDGEROOTGENESISSHORT", root_short(c["bridge_root_genesis"])),
        ("valRGENESIS", c["r_genesis"]),
        ("valQGENESIS", c["q_genesis"]),
        ("valBRIDGEROOTGENESIS", c["bridge_root_genesis"]),
        ("valREGISTRYROOTGENESIS", registry_genesis_root()),
        ("valNULLIFIERROOTGENESIS", nullifier_genesis_root()),
        ("valBRIDGEMATURITY", str(br["bridge_maturity_headers"])),
        ("valBRIDGETAG", br["bridge_tag_ascii"]),
        ("valBRIDGETAGLEN", str(len(br["bridge_tag_ascii"]))),
        ("valOPBRIDGELOCK", str(br["op_bridge_lock_reserve"])),
        ("valREGISTRATIONFEE", grp(reg["registration_fee_units"])),
        ("valREGFEEFLOORMULT", str(reg["registration_fee_units"] // c["floor_units"])),
        ("valMAXBRIDGEPROOFS", str(reg["max_bridge_proofs"])),
        ("valMAXRELEASEBATCHES", str(reg["max_release_batches"])),
        ("valMINLOCKAMOUNT", grp(reg["min_lock_amount_units"])),
        ("valANCHORWINDOW", str(reg["anchor_window"])),
        ("valFLOORCOINS", coins(c["floor_units"])),
        ("valEMISSIONCOINS", coins(c["emission_initial_units"])),
        ("valTOTALSUPPLYCOINS", total_supply_coins),
        ("valEMISSIONZEROERA", str(emission_zero_era)),
    ]

    def camel(key):
        return "".join(p.capitalize() for p in key.split("_"))
    for key, off in c["header_offsets"].items():
        macros.append((f"valOff{camel(key)}", str(off)))

    macros.append(("valRulesVersion", str(c["rules_version"])))
    for key in ("spec_version", "rules_version"):
        if str(ver[key]) != str(c[key]):
            sys.stderr.write(f"conformance/VERSION {key}={ver[key]!r} != "
                             f"consensus_constants.json {key}={c[key]!r}\n")
            sys.exit(1)
    macros.append(("valExportVersion", str(ver["export_version"])))
    macros.append(("valSpecVersion", str(c["spec_version"])))

    lines = [
        "% GENERATED by docs/spec/tools/gen_spec_consts.py from conformance/consensus_constants.json.",
        "% DO NOT EDIT. Consensus-constant values are single-sourced from the conformance",
        "% export (itself CI-guarded 3 ways). Change a value in the reference implementation,",
        "% regenerate the JSON, then regenerate this file. ci/spec_lint.sh enforces sync.",
        f"% spec_version {c['spec_version']}  rules_version {c['rules_version']}",
        "",
    ]
    for name, val in macros:
        lines.append(f"\\newcommand{{\\{name}}}{{{val}}}")
    lines.append("")
    out = "\n".join(lines)

    if "--check" in sys.argv:
        try:
            with open(OUT_PATH) as f:
                cur = f.read()
        except FileNotFoundError:
            cur = None
        if cur != out:
            sys.stderr.write(
                "consts.tex is stale: run 'python3 docs/spec/tools/gen_spec_consts.py' and commit.\n")
            return 1
        return 0

    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w") as f:
        f.write(out)
    print(f"wrote {OUT_PATH} ({len(macros)} macros)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
