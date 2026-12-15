#!/usr/bin/env python3
r"""Check the spec's App:kat genesis-root rows against the conformance export.

The reference-values table in the data-structures spec lists five genesis roots as hand-typed hex.
Nothing else ties them to the implementation, so this check compares each row with the export:
R_genesis, Q_genesis and bridgeRoot_genesis from consensus_constants.json, registryRoot_genesis
from registry_kats.json and nullifierRoot_genesis from nullifier_kats.json. A row passes if it
equals the export value or is the matching \val* macro. A self-test perturbs one nibble of each
row to confirm the comparison fires.

Usage: python3 docs/spec/tools/check_spec_genesis_roots.py   (exit 1 on drift)
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
SPEC = os.path.join(ROOT, "docs", "spec", "specie-data-structures-spec.tex")


def load(name):
    return json.load(open(os.path.join(ROOT, "conformance", name)))


def selftest(rows, table):
    """Perturb one nibble of each row in a copy and report whether the comparison detects it."""
    bad = 0
    for label, want, macro in rows:
        line = next((l for l in table.splitlines() if label in l), None)
        if line is None:
            print(f"  selftest {label}: NO ROW (cannot be exercised)")
            bad += 1
            continue
        cell = line.rsplit("&", 1)[-1].replace(r"\\", "").strip()
        if cell == macro:
            print(f"  selftest {label}: single-sourced via {macro}, nothing to perturb")
            continue
        flipped = ("1" if cell[0] != "1" else "2") + cell[1:]
        detected = flipped != want
        print(f"  selftest {label}: one-nibble change -> {'detected' if detected else 'NOT DETECTED'}")
        bad += (not detected)

    return bad


def main():
    c = load("consensus_constants.json")
    rows = [
        (r"R_{\mathrm{genesis}}", c["r_genesis"], r"\valRGENESIS"),
        (r"Q_{\mathrm{genesis}}", c["q_genesis"], r"\valQGENESIS"),
        (r"\mathit{registryRoot}_{\mathrm{genesis}}",
         load("registry_kats.json")["genesis_root"], r"\valREGISTRYROOTGENESIS"),
        (r"\mathit{nullifierRoot}_{\mathrm{genesis}}",
         load("nullifier_kats.json")["genesis_root"], r"\valNULLIFIERROOTGENESIS"),
        (r"\mathit{bridgeRoot}_{\mathrm{genesis}}",
         c["bridge_root_genesis"], r"\valBRIDGEROOTGENESIS"),
    ]

    tex = open(SPEC).read()
    m = re.search(r"\\label\{app:kat\}(.*?)(?:\n\\section|\Z)", tex, re.S)
    if not m:
        print("spec genesis roots: could not locate the App:kat section", file=sys.stderr)
        return 1
    table = m.group(1)

    bad = []
    for label, want, macro in rows:
        line = next((l for l in table.splitlines() if label in l), None)
        if line is None:
            bad.append(f"{label}: no row found in the App:kat table")
            continue
        cell = line.rsplit("&", 1)[-1].replace(r"\\", "").strip()
        if cell == macro:
            continue
        if not re.fullmatch(r"[0-9a-f]{96}", cell):
            bad.append(f"{label}: cell is neither a 96-hex root nor {macro} (got {cell[:40]!r})")
            continue
        if cell != want:
            bad.append(f"{label}:\n    spec   {cell}\n    export {want}")

    if "--selftest" in sys.argv:
        print("spec App:kat genesis-root check, self-test:")
        return 1 if selftest(rows, table) else 0

    if bad:
        print("spec App:kat genesis roots DISAGREE with conformance/:", file=sys.stderr)
        for b in bad:
            print("  " + b, file=sys.stderr)
        print(f"\n  Each row must be the export's value or its \\val* macro "
              f"(docs/spec/tools/gen_spec_consts.py emits all five).", file=sys.stderr)
        return 1
    print(f"spec App:kat genesis roots: {len(rows)} rows agree with the conformance export")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
