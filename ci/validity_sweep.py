#!/usr/bin/env python3
"""Select the validity integration tests for the prover gate's crate-wide cargo pass."""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TESTS = os.path.join(ROOT, "prover", "validity", "tests")
TABLE = os.path.join(ROOT, "ci", "validity_tests.tsv")
STATUSES = {"elsewhere", "excluded", "lean"}


def test_files():
    """List integration test targets in a stable order."""
    return sorted(f[:-3] for f in os.listdir(TESTS) if f.endswith(".rs"))


def table():
    """Read sweep exclusions and report malformed rows."""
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


def print_sweep(files, rows, problems):
    """Print Cargo arguments only when the exclusions could be read reliably."""
    if problems:
        sys.exit("\n".join(problems))
    print(" ".join(f"--test {t}" for t in files if t not in rows))


if __name__ == "__main__":
    print_sweep(test_files(), *table())
