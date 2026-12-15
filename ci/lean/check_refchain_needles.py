#!/usr/bin/env python3
"""Check that each RefChain mutation control's literal needle matches exactly once.

The validate_refchain_* and validate_w24_* lane scripts mutate Lean sources by replacing a literal
needle. A needle that matches nothing makes the control blind, and one that matches several makes
it ambiguous; either way the control proves nothing. This check reads the target file of each
control and counts the matches. Needles that cannot be evaluated statically (shell variables or
regex metacharacters) are counted against an explicit expectation, so a new one fails the check
instead of silently joining the ignored set.

Usage: check_refchain_needles.py [--selftest]
"""

import glob
import os
import re
import sys

EXPECTED_UNRESOLVED = 1

VAR_RE = re.compile(r'^([A-Z][A-Z0-9_]*)="([^"]*)"', re.M)
SED_RE = re.compile(r"""sed\s+(?:-[a-zA-Z]+\s+)*'s\|([^|]+)\|([^|]*)\|'\s+"\$\{?(\w+)\}?\"""")
PY_RE = re.compile(r'python3\s+(?:-I\s+)?-\s+"\$\{?(\w+)\}?"[^\n]*<<\s*\'(\w+)\'\n(.*?)\n\2\n', re.S)
NEEDLE_RE = re.compile(r"""needle\s*=\s*\(((?:\s*'(?:[^'\\]|\\.)*'\s*)+)\)|needle\s*=\s*('(?:[^'\\]|\\.)*')""")
PART_RE = re.compile(r"'((?:[^'\\]|\\.)*)'")


def unescape(part: str) -> str:
    """Decodes the escapes used in a Python needle literal, leaving non-ASCII text intact."""
    return (part.replace("\\n", "\n").replace("\\t", "\t")
                .replace("\\'", "'").replace('\\"', '"').replace("\\\\", "\\"))


def unresolvable(needle: str) -> bool:
    """True if the needle holds a shell variable or backslash and cannot be matched statically."""
    return "$" in needle or "\\" in needle


def collect(lane_path: str):
    """Yields (control kind, target path or None, needle) for each control in one lane script."""
    text = open(lane_path, encoding="utf-8", errors="replace").read()
    variables = {k: v for k, v in VAR_RE.findall(text) if v.endswith(".lean")}

    for old, _new, var in SED_RE.findall(text):
        yield "sed", variables.get(var), old

    for var, _delim, body in PY_RE.findall(text):
        for match in NEEDLE_RE.finditer(body):
            blob = match.group(1) or match.group(2) or ""
            needle = "".join(unescape(p) for p in PART_RE.findall(blob))
            if needle.strip():
                yield "py", variables.get(var), needle


def run(lanes):
    failures, unresolved, checked = [], [], 0
    for lane in lanes:
        base = os.path.basename(lane)
        for kind, target, needle in collect(lane):
            shown = needle.replace("\n", "\\n")[:70]
            if unresolvable(needle):
                unresolved.append(f"{base} [{kind}] {shown}")
                continue
            if target is None:
                failures.append(f"{base} [{kind}] target file could not be resolved for: {shown}")
                continue
            if not os.path.exists(target):
                failures.append(f"{base} [{kind}] target {target} does not exist")
                continue
            count = open(target, encoding="utf-8", errors="replace").read().count(needle)
            checked += 1
            if count != 1:
                verdict = "BLIND (matches nothing)" if count == 0 else f"AMBIGUOUS ({count} matches)"
                failures.append(f"{base} [{kind}] {verdict} in {target}: {shown}")
    return failures, unresolved, checked


def main() -> int:
    selftest = "--selftest" in sys.argv
    lanes = sorted(glob.glob("ci/lean/validate_refchain_*.sh")) + sorted(glob.glob("ci/lean/validate_w24_*.sh"))
    if not lanes:
        print("FAIL  no lane scripts found — run from the repository root")
        return 1

    failures, unresolved, checked = run(lanes)

    print(f"  {checked} literal needle(s) checked across {len(lanes)} lane(s)")
    for line in unresolved:
        print(f"  unresolved (shell var or regex): {line}")
    if len(unresolved) != EXPECTED_UNRESOLVED:
        failures.append(
            f"the unresolved-needle count is {len(unresolved)}, pinned at {EXPECTED_UNRESOLVED} — "
            "a needle this check cannot evaluate must be acknowledged, not ignored")

    if selftest:
        probe = "def outCoin1 : Coin := { amount := 28998,"
        hits = sum(open(f, encoding="utf-8", errors="replace").read().count(probe)
                   for f in glob.glob("formal/**/*.lean", recursive=True))
        if hits != 0:
            print(f"  FAIL  selftest: the known-stale probe still occurs {hits} time(s); pick another")
            return 1
        print("  ok    selftest: a known-stale needle is detected as matching nothing")
        if not unescape("x\\ny").endswith("\ny"):
            print("  FAIL  selftest: newline unescaping is broken")
            return 1
        if unescape("⟨hfv, hrv⟩") != "⟨hfv, hrv⟩":
            print("  FAIL  selftest: non-ASCII needles are being corrupted (the unicode_escape trap)")
            return 1
        print("  ok    selftest: non-ASCII needles survive unescaping")

    if failures:
        print()
        for f in failures:
            print(f"  FAIL  {f}")
        print(f"\n==== refchain needles: RED — {len(failures)} problem(s) ====")
        return 1
    print("==== refchain needles: GREEN — every mutation control still finds its target, uniquely ====")
    return 0


if __name__ == "__main__":
    sys.exit(main())
