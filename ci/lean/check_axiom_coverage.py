#!/usr/bin/env python3
"""Check that every theorem compiled by a RefChain/W24 lane is audited or explicitly exempt.

The checker compares each lane's spliced files with its audit lists, using fully qualified
theorem names from kat_theorems.py. It checks coverage; Lean checks whether an audit
query resolves in the assembly that runs it.

Usage: check_axiom_coverage.py [--selftest]
"""

import glob
import os
import pathlib
import re
import subprocess
import sys

ARRAY_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)=\(", re.M)
EXEMPT_RE = re.compile(r'^([A-Za-z_][A-Za-z0-9_]*_EXEMPT)="([^"]*)"', re.M)
EXPERIMENT = "formal/instances"


def array_body(text, match):
    """Returns the text between the parentheses of a shell array, counting nesting."""
    i, depth = match.end() - 1, 0
    while i < len(text):
        if text[i] == "(":
            depth += 1
        elif text[i] == ")":
            depth -= 1
            if depth == 0:
                return text[match.end():i]
        i += 1
    return ""


def theorems(path, cache={}):
    """Returns the fully qualified top-level theorems of a Lean file."""
    if path not in cache:
        r = subprocess.run([sys.executable, "-I", "ci/lean/kat_theorems.py", path],
                           capture_output=True, text=True)
        cache[path] = {ln.strip() for ln in r.stdout.splitlines() if ln.strip()}
    return cache[path]


def read_lane(path, all_files):
    """Returns (spliced files, audited theorem names, exempt leaf names) for one lane script."""
    text = pathlib.Path(path).read_text(encoding="utf-8", errors="replace")
    spliced = {f for f in all_files if os.path.basename(f) in text}

    audited, derived_from = set(), set()
    for m in ARRAY_RE.finditer(text):
        name, body = m.group(1), array_body(text, m)
        is_audit_list = name == "AUDITED" or (name.endswith("_FILES") and "EXPECTED" in name)
        for w in body.split():
            if w.endswith(".lean") and w.startswith(EXPERIMENT):
                if is_audit_list:
                    derived_from.add(w)
            elif "EXPECTED" in name and "." in w and w[0].isalpha():
                audited.add(w)
    for f in sorted(derived_from):
        audited |= theorems(f)

    exempt = set()
    for m in EXEMPT_RE.finditer(text):
        exempt |= set(m.group(2).split())
    for m in ARRAY_RE.finditer(text):
        if m.group(1).endswith("_EXEMPT"):
            exempt |= set(array_body(text, m).split())
    return spliced, audited, exempt


def run(lanes, drop=None):
    """Returns (rows, failures, orphans); `drop` ignores one lane's audit set as a control."""
    all_files = sorted(glob.glob(f"{EXPERIMENT}/*.lean"))
    spliced_by, audited, exempt = {}, set(), set()
    for lane in lanes:
        sp, au, ex = read_lane(lane, all_files)
        for f in sp:
            spliced_by.setdefault(f, []).append(os.path.basename(lane))
        if os.path.basename(lane) != drop:
            audited |= au
        exempt |= ex

    rows, failures, orphans = [], [], []
    for f in all_files:
        thms = theorems(f)
        if not thms:
            continue
        if f not in spliced_by:
            orphans.append((f, len(thms)))
            continue
        missing = sorted(t for t in thms if t not in audited and t.split(".")[-1] not in exempt)
        rows.append((f, len(thms), len(missing), spliced_by[f]))
        for t in missing:
            failures.append(f"{t} is compiled by {', '.join(spliced_by[f])} and audited by no lane")
    return rows, failures, orphans


def main() -> int:
    lanes = sorted(glob.glob("ci/lean/validate_refchain_*.sh")) + sorted(glob.glob("ci/lean/validate_w24_*.sh"))
    if not lanes:
        print("FAIL  no lane scripts found — run from the repository root")
        return 1

    rows, failures, orphans = run(lanes)
    print(f"  {len(lanes)} lane(s), {len(rows)} spliced experiment file(s)")
    print(f"  {'file':26} {'theorems':>8} {'unaudited':>9}")
    for f, n, miss, by in rows:
        flag = "" if not miss else "   <-- UNAUDITED"
        print(f"  {pathlib.Path(f).stem:26} {n:8} {miss:9}{flag}")
    print(f"  {'TOTAL':26} {sum(r[1] for r in rows):8} {sum(r[2] for r in rows):9}")

    if orphans:
        print("\n  compiled by no lane at all (lake does not build formal/instances):")
        for f, n in orphans:
            print(f"    {pathlib.Path(f).stem:26} {n} theorem(s) — dead to every lane")

    if "--selftest" in sys.argv:
        print()
        _, ctl, _ = run(lanes, drop="validate_refchain_ring.sh")
        if not ctl:
            print("  FAIL  selftest: dropping the ring lane's audit set reported nothing unaudited")
            return 1
        print(f"  ok    selftest: dropping one lane's audit set reports {len(ctl)} unaudited theorem(s)")
        if not theorems(f"{EXPERIMENT}/RefChainTx.lean"):
            print("  FAIL  selftest: the extractor returned nothing for RefChainTx.lean")
            return 1
        private = "Specie.RefChainTx.foldl_snd_zero"
        if private not in theorems(f"{EXPERIMENT}/RefChainTx.lean"):
            print(f"  FAIL  selftest: {private} is not extracted — `private theorem` is invisible again")
            return 1
        print("  ok    selftest: a `private theorem` is extracted, which a `grep '^theorem'` misses")
        _r = subprocess.run([sys.executable, "-I", "ci/lean/kat_theorems.py", "--selftest"], capture_output=True, text=True)
        if _r.returncode != 0:
            print("  FAIL  selftest: kat_theorems.py --selftest failed: " + _r.stderr.strip()[:200])
            return 1
        if "Specie.RefChainPayloadBinds.take?_len" not in theorems(f"{EXPERIMENT}/RefChainPayloadBinds.lean"):
            print("  FAIL  selftest: Specie.RefChainPayloadBinds.take?_len is not extracted whole — a `?` in a theorem name truncates it again")
            return 1
        print("  ok    selftest: a theorem name with `?` or `!` is extracted whole (kat_theorems.py --selftest, and take?_len in RefChainPayloadBinds)")

    if failures:
        print()
        for f in failures[:40]:
            print(f"  FAIL  {f}")
        if len(failures) > 40:
            print(f"  ... and {len(failures) - 40} more")
        print(f"\n==== axiom coverage: RED — {len(failures)} theorem(s) audited by no lane ====")
        return 1
    print("\n==== axiom coverage: GREEN — every compiled theorem is audited or exempt by name ====")
    return 0


if __name__ == "__main__":
    sys.exit(main())
