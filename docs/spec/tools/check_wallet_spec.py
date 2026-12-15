#!/usr/bin/env python3
r"""Bind the wallet spec to its machine source (conformance/wallet_kats.json).

The wallet spec's worked example, DOM-tag values and structural constants are hand-typed copies of
values the conformance gate pins byte-for-byte from the reference implementation. This lint diffs
those copies against wallet_kats.json so that drift fails the build.

Checks:
  1. Worked-example table values equal the wallet_kats.json vector fields.
  1b. Worked-example prose hex (\texttt{...} outside table cells) is a prefix of some pinned field.
  2. The mainnet/testnet address examples in the address-encoding paragraph equal the KAT.
  3. DOM_DRV/WSK/WKP/SALT/BNCE/RSALT/VLT hex in the scope section equals the kdf block.
  4. The signature length and gap limit the spec states equal the KAT.

Run from anywhere; paths resolve relative to this file.
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
SPEC = os.path.join(ROOT, "docs", "spec", "specie-wallet-spec.tex")
KATS = os.path.join(ROOT, "conformance", "wallet_kats.json")
CONSTS = os.path.join(ROOT, "conformance", "consensus_constants.json")


def main():
    tex = open(SPEC).read()
    kat = json.load(open(KATS))
    vec, kdf = kat["vector"], kat["kdf"]
    bad = []

    def check(label, got, want):
        if got is None:
            bad.append(f"{label}: not found in the spec")
        elif got != want:
            bad.append(f"{label}: spec has {got!r}, wallet_kats.json has {want!r}")

    rows = {}
    for m in re.finditer(r"\\ttfamily\s+([\w\\]+)\s*&[^&]*&\s*(.+?)\s*\\\\", tex):
        field = m.group(1).replace("\\_", "_").replace("\\", "")
        rows[field] = m.group(2).replace(" ", "").strip()
    for field in ("address_seed_hex", "owner", "owner_wire_hex", "kp_tree", "leaf_pk", "kp_seed_leaf",
                  "output_salt", "recipient_salt", "recipient_salt_1", "vault_key", "nonce_word",
                  "leaf_index", "address"):
        check(f"worked-example {field}", rows.get(field), str(vec[field]))

    ws = re.search(r"\\subsection\{Worked example.*?(?=\\subsection|\\section)", tex, re.S)
    if ws:
        hexvals = [str(v).lower() for v in vec.values()
                   if isinstance(v, str) and re.fullmatch(r"[0-9a-f]+", str(v).lower()) and len(str(v)) >= 8]
        for m in re.finditer(r"\\texttt\{([0-9a-f]{8,})\}", ws.group(0)):
            lit = m.group(1).lower()
            if not any(h.startswith(lit) for h in hexvals):
                bad.append(f"worked-example prose hex \\texttt{{{lit}}} is not a prefix of any pinned "
                           f"field (a stale byte-swap example?)")
    else:
        bad.append("worked-example subsection not found (the prose-hex check could not run)")

    retired = {
        "6404": "the bare-WOTS prefix length — not the wire signature size (7192)",
        "6512": "the pre-XMSS per-input wire size (now 7300)",
        "6731": "the pre-XMSS VSIZE_REF (now 7519)",
        "28806437": "a retired owner's first limb (limb form) from an old KAT generation",
        "37648028": "the same retired limb, ser form — the byte-swap example must track the pinned owner",
    }
    for val, why in retired.items():
        if val in tex:
            bad.append(f"retired value {val!r} still present: {why}")

    main_hrp = vec["address"].split("1", 1)[0]
    test_hrp = vec["address_testnet"].split("1", 1)[0]
    m = re.search(r"\\seqsplit\{(" + re.escape(main_hrp) + r"1[0-9a-z]+)\}", tex)
    check("mainnet address (encoding para)", m.group(1) if m else None, vec["address"])
    m = re.search(r"\\texttt\{" + re.escape(test_hrp) + r"1(?:…|\\ldots|\.\.\.)\s*([0-9a-z]+)\}", tex)
    if m:
        check("testnet address suffix", m.group(1), vec["address_testnet"][-len(m.group(1)):])
    else:
        bad.append("testnet address example: not found in the spec")

    for name, key in (("DRV", "dom_drv"), ("WSK", "dom_wsk"), ("WKP", "dom_wkp"),
                      ("SALT", "dom_salt"), ("BNCE", "dom_bnce"), ("RSALT", "dom_rsalt"),
                      ("VLT", "dom_vlt")):
        m = re.search(rf"\\mathrm\{{DOM\\_{name}\}}\s*=\s*\\texttt\{{(0x[0-9a-fA-F]{{8}})\}}", tex)
        got = m.group(1).lower() if m else None
        check(f"DOM_{name}", got, str(kdf[key]).lower())

    sig_bytes = len(vec["sig_wire_hex"]) // 2
    check("signature length (bytes)",
          str(sig_bytes) if re.search(rf"\b{sig_bytes}\b[- ]?byte", tex) or f"${sig_bytes}$" in tex else None,
          str(sig_bytes))
    m = (re.search(r"gap\s+limit\s+MUST\s+be\s*\$?\\?m?a?t?h?b?f?\{?(\d+)", tex)
         or re.search(r"run\s+of\s+\\textbf\{(\d+)\}\s+consecutive", tex))
    check("gap limit", m.group(1) if m else None, str(kdf["gap_limit"]))

    for label, macro_pat in (
        ("coinbase_maturity", r"coinbase\\_maturity\\_blocks\}\s*=\s*\\valCOINBASEMATURITY"),
        ("A_max", r"A_\{\\max\}\s*=\s*2\^\{32\}-1\s*=\s*\\valAMAX"),
        ("MAX_INPUTS", r"MAX\\_INPUTS\}\s*=\s*\\valMAXINPUTS"),
        ("MAX_OUTPUTS", r"MAX\\_OUTPUTS\}\s*=\s*\\valMAXOUTPUTS"),
        ("F_FEE", r"F\\_FEE\}\s*=\s*\\valFFEEUNITS"),
    ):
        check(f"consensus {label} uses \\val* macro", bool(re.search(macro_pat, tex)) or None, True)
    for label, bare in (("MAX_INPUTS literal", r"MAX\\_INPUTS\}\s*=\s*\d"),
                        ("MAX_OUTPUTS literal", r"MAX\\_OUTPUTS\}\s*=\s*\d"),
                        ("F_FEE literal", r"F\\_FEE\}\s*=\s*\d")):
        check(f"no hand-typed {label}", re.search(bare, tex) is None or None, True)

    if bad:
        sys.stderr.write("wallet-spec drift vs conformance/*.json:\n  "
                         + "\n  ".join(bad) + "\n")
        return 1
    print(f"  worked example + DOM tags + {sig_bytes}-byte sig + gap {kdf['gap_limit']} "
          f"+ consensus caps match the exports")
    return 0


if __name__ == "__main__":
    sys.exit(main())
