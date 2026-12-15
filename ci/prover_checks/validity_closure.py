#!/usr/bin/env python3
"""Accounts for every prover/validity test file in the gate.

A file is either run by the fast tier's crate-wide pass or has a row in ci/validity_tests.tsv
(run whole elsewhere, excluded with a reason, or waiting on the Lean side).

  --check   fail on an unaccounted file, a row for a missing file, a bad status, an empty reason,
            a duplicate row, or an "elsewhere" row that no whole-file invocation runs
  --sweep   print the cargo arguments for the crate-wide pass (--test <name> for each file)
"""
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
TESTS = os.path.join(ROOT, "prover", "validity", "tests")
TABLE = os.path.join(ROOT, "ci", "validity_tests.tsv")
RUNNERS = [os.path.join(ROOT, "ci", "prover-gate.sh"), os.path.join(ROOT, "ci", "conformance.sh")]
STATUSES = {"elsewhere", "excluded", "lean"}


def test_files():
    return sorted(f[:-3] for f in os.listdir(TESTS) if f.endswith(".rs"))


def table():
    rows, problems = {}, []
    with open(TABLE) as f:
        for n, line in enumerate(f, 1):
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.rstrip("\n").split("\t")
            if len(parts) != 3:
                problems.append(f"{TABLE}:{n}: expected file<TAB>status<TAB>reason")
                continue
            name, status, reason = parts
            if name in rows:
                problems.append(f"{TABLE}:{n}: duplicate row for {name}")
            if status not in STATUSES:
                problems.append(f"{TABLE}:{n}: {name}: status must be one of {sorted(STATUSES)}")
            if not reason.strip():
                problems.append(f"{TABLE}:{n}: {name}: empty reason")
            rows[name] = status
    return rows, problems


def whole_file_runs():
    """Names run by an unfiltered `cargo test --test <name>` (no test-name filter, no --ignored)."""
    runs = set()
    for path in RUNNERS:
        for line in open(path):
            if "cargo test" not in line:
                continue
            args = line.split("cargo test", 1)[1]
            args = re.split(r"2>&1|\||\)", args)[0].split()
            names, filtered, i = [], False, 0
            while i < len(args):
                a = args[i]
                if a in ("--test", "--features", "-p", "--target-dir"):
                    if a == "--test" and i + 1 < len(args):
                        names.append(args[i + 1])
                    i += 2
                    continue
                if a == "--ignored" or not a.startswith("-"):
                    filtered = True
                i += 1
            if not filtered:
                runs.update(names)
    return runs


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
    files = test_files()
    rows, problems = table()
    if mode == "--sweep":
        if problems:
            sys.exit("validity_closure: table is malformed; run --check")
        print(" ".join(f"--test {t}" for t in files if t not in rows))
        return
    if mode != "--check":
        sys.exit(__doc__)
    on_disk = set(files)
    for name in rows:
        if name not in on_disk:
            problems.append(f"row for {name}, but prover/validity/tests/{name}.rs does not exist")
    runs = whole_file_runs()
    for name, status in rows.items():
        if status == "elsewhere" and name not in runs:
            problems.append(f"{name} is marked elsewhere, but no whole-file run of it exists in "
                            "ci/prover-gate.sh or ci/conformance.sh")
    swept = [t for t in files if t not in rows]
    if problems:
        for p in problems:
            print(f"  FAIL {p}")
        sys.exit(f"validity_closure: {len(problems)} problem(s)")
    counts = {s: sum(1 for v in rows.values() if v == s) for s in sorted(STATUSES)}
    print(f"  ok       {len(files)} prover/validity test files: {len(swept)} in the crate-wide pass, "
          + ", ".join(f"{v} {k}" for k, v in counts.items()))


if __name__ == "__main__":
    main()
