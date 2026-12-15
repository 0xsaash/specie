#!/usr/bin/env python3
"""Mutation matrix for the native ledger requirement set (`node/consensus/ledger.hpp`).

Each row rewrites one `return Reject::X;` / `return BlockReject::X;` site to return the accepting
value and runs the `check-ledger` harness. A reject reason is KILLED when that harness fails;
otherwise the other reason-pinned harnesses run, giving `covered:<harness>`, or the row SURVIVES.
Guards that no constructible input can reach are marked `defensive`.

Usage: python3 ci/mutants_requirements.py
"""

import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutants_lib import ROOT, RunDir, HarnessError, baseline, finalize, main_guard, make_target, mutation_diff, require_clean
import subprocess

STV = os.path.join(ROOT, "node/consensus")
LEDGER = os.path.join(STV, "ledger.hpp")

REASONS = [
    ("Reject", "BadConservation"),
    ("Reject", "BelowFloor"),
    ("Reject", "DoubleSpendInBatch"),
    ("Reject", "ChainedSpendNotAllowed"),
    ("Reject", "UnknownInput"),
    ("Reject", "FeeBelowMinimum"),
    ("Reject", "FeeCeilingExceeded"),
    ("Reject", "MalformedNoInputs"),
    ("Reject", "MalformedNoOutputs"),
    ("Reject", "MalformedDuplicateInput"),
    ("Reject", "TooManyInputs"),
    ("Reject", "TooManyOutputs"),
    ("Reject", "AmountOverflow"),
    ("Reject", "ExpiredTx"),
    ("Reject", "CommitmentIsEmpty"),
    ("Reject", "BridgeLockUnregisteredChain"),
    ("Reject", "BridgeLockMalformedCommitment"),
    ("Reject", "BridgeLockInvalidOutputs"),
    ("Reject", "BridgeLockAmountOutOfRange"),
    ("Reject", "BridgeRegisterInvalidOutputs"),
    ("BlockReject", "InputReusedInBlock"),
    ("BlockReject", "CoinbaseWrongEmission"),
    ("BlockReject", "CoinbaseBadSalt"),
]

def restore():
    """Revert the mutated ledger header with git checkout."""
    subprocess.run(["git", "checkout", "--", LEDGER], cwd=ROOT, check=True)

def apply(enum, reason):
    """Neutralize every `return Enum::Reason;` site in the ledger; return the site count."""
    s = open(LEDGER).read()
    find = f"return {enum}::{reason};"
    n = s.count(find)
    if n == 0:
        return 0
    s = s.replace(find, f"return {enum}::None; /* MUTANT */")
    open(LEDGER, "w").write(s)
    return n

# Run only for rows that survive the primary harness.
ESCALATE = ["test-ledger", "check-indexed-ledger"]

DEFENSIVE_UNREACHABLE = {
    "CommitmentIsEmpty": "Output::commit() = commitment_12(amount,owner,salt) is a HASH; a zero commitment "
                         "(Word12{}) is a preimage of 0, computationally unconstructible. Defense-in-depth against "
                         "a degenerate/corrupted output, not a reachable check — no passing negative can exist.",
}

EXPECTED = {
    "MalformedNoInputs": "covered:test-ledger",
    "MalformedNoOutputs": "covered:test-ledger",
    "CommitmentIsEmpty": "defensive",
}
PRIMARY = "check-ledger"

def main():
    require_clean([LEDGER])
    rd = RunDir("requirements")
    restore()
    for t in [PRIMARY, *ESCALATE]:
        baseline(f"make {t}", lambda log, t=t: make_target(STV, t, log), rd)
    rows = []
    for enum, reason in REASONS:
        exp = EXPECTED.get(reason, "KILLED")
        slug = rd.slug(f"{enum}_{reason}")
        row = {"name": f"{enum}::{reason}", "expected": exp, "logs": [], "diff": None, "sites": 0}
        n = apply(enum, reason)
        if n == 0:
            restore()
            row.update(verdict="APPLY-ERR", detail="no `return Enum::Reason;` site in ledger.hpp"); rows.append(row)
            print(f"  {enum}::{reason:32} -> APPLY-ERR", flush=True); continue
        row["sites"] = n
        row["diff"] = rd.write(f"{slug}.diff", mutation_diff(LEDGER))
        primary = make_target(STV, PRIMARY, os.path.join(rd.path, f"{slug}.{PRIMARY}.log"))
        row["logs"].append(primary.log)
        if primary.status == "FAIL":
            v, d = "KILLED", f"{PRIMARY}: {primary.detail}"
        elif primary.status != "PASS":
            v, d = primary.status, f"{PRIMARY}: {primary.detail}"
        elif reason in DEFENSIVE_UNREACHABLE:
            v, d = "defensive", DEFENSIVE_UNREACHABLE[reason]
        else:
            v, d = "SURVIVED", f"{PRIMARY} green with the reason neutralized"
            for t in ESCALATE:
                r = make_target(STV, t, os.path.join(rd.path, f"{slug}.{t}.log"))
                row["logs"].append(r.log)
                if r.status == "FAIL":
                    v, d = f"covered:{t}", r.detail; break
                if r.status != "PASS":
                    v, d = r.status, f"{t}: {r.detail}"; break
        restore()
        row.update(verdict=v, detail=d); rows.append(row)
        print(f"  {enum}::{reason:32} ({n} site{'s' if n > 1 else ''}) -> {v}", flush=True)
    return finalize("requirements", rows, rd, "REQUIREMENT-SET MUTATION MATRIX (native ledger.hpp checks)", expected_rows=[f"{e}::{r}" for e, r in REASONS])

if __name__ == "__main__":
    raise SystemExit(main_guard(main))
