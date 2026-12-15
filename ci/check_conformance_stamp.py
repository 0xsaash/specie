#!/usr/bin/env python3
"""Check that each conformance artifact carries the declared version stamp.

conformance/VERSION declares spec_version, rules_version and export_version. This script first
checks that the generator constants those stamps are written from (gen_conformance.rs and
header.rs) equal the declared values, then that every stamped conformance/*.json artifact carries
the same spec_version and rules_version. A version bump belongs in the generator constants
followed by regeneration, never in the JSON. Exit 0 on success, 1 on mismatch, 2 if VERSION is
unreadable.
"""

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
CONF = ROOT / "conformance"
GEN = ROOT / "prover/validity/src/bin/gen_conformance.rs"
HDR = ROOT / "prover/validity/src/header.rs"


def main() -> int:
    try:
        ver = json.loads((CONF / "VERSION").read_text())
        want_spec = str(ver["spec_version"])
        want_rules = str(ver["rules_version"])
    except Exception as e:                                   # noqa: BLE001
        print(f"  cannot read conformance/VERSION: {e}")
        return 2

    want_export = str(ver.get("export_version"))
    print(f"  conformance/VERSION: spec_version {want_spec}, rules_version {want_rules}, "
          f"export_version {want_export}")

    src_bad = []
    gen = GEN.read_text(errors="replace")
    hdr = HDR.read_text(errors="replace")
    for label, pat, want in (
        ("gen_conformance.rs EXPORT_VERSION", r"const EXPORT_VERSION:\s*u32\s*=\s*(\d+)", want_export),
        ("gen_conformance.rs SPEC_VERSION", r'const SPEC_VERSION:\s*&str\s*=\s*"([0-9.]+)"', want_spec),
        ("header.rs RULES_VERSION", r"pub const RULES_VERSION:\s*u32\s*=\s*(\d+)", want_rules),
    ):
        src = gen if "gen_conformance" in label else hdr
        m = re.search(pat, src)
        if not m:
            src_bad.append(f"  {label}: could not be parsed — the pattern stopped matching, which is a FAILURE")
            continue
        got = m.group(1)
        if got != want:
            src_bad.append(f"  {label} = {got!r} but conformance/VERSION says {want!r}")
        else:
            print(f"  ok       {label} = {got} == VERSION")
    if src_bad:
        print("\n  !! SOURCE/EXPORT MISMATCH — the stamp was edited without the constant it is written from:")
        for line in src_bad:
            print(line)
        print("\n  Bump the constant and REGENERATE; never edit conformance/VERSION or a *.json stamp.")
        return 1
    bad, checked, unstamped = [], 0, 0
    for p in sorted(CONF.glob("*.json")):
        if p.name == "VERSION":
            continue
        try:
            d = json.loads(p.read_text())
        except Exception as e:                               # noqa: BLE001
            bad.append(f"  {p.name}: unparseable ({e})")
            continue
        if not isinstance(d, dict):
            continue
        has = [k for k in ("spec_version", "rules_version") if k in d]
        if not has:
            unstamped += 1
            continue
        checked += 1
        for key, want in (("spec_version", want_spec), ("rules_version", want_rules)):
            if key in d and str(d[key]) != want:
                bad.append(f"  {p.name}: {key} {d[key]!r} != VERSION {want!r}")

    print(f"  {checked} stamped artifact(s) compared, {unstamped} carry no stamp")
    if bad:
        print("\n  !! SPLIT STAMP — these artifacts disagree with conformance/VERSION:")
        for line in bad:
            print(line)
        print("\n  A version bump belongs in prover/validity/src/bin/gen_conformance.rs (SPEC_VERSION) and\n"
              "  prover/validity/src/header.rs (RULES_VERSION), followed by a regeneration — never in the JSON.")
        return 1
    print("  ok       every stamped artifact matches conformance/VERSION")
    return 0


if __name__ == "__main__":
    sys.exit(main())
