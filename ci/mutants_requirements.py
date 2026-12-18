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

def find_sites(enum, reason):
    """Return byte offsets of every `return Enum::Reason;` site in ledger.hpp."""
    s = open(LEDGER).read()
    find = f"return {enum}::{reason};"
    offsets = []
    pos = 0
    while True:
        idx = s.find(find, pos)
        if idx < 0:
            break
        offsets.append(idx)
        pos = idx + len(find)
    return offsets


def apply_site(enum, reason, site_offset):
    """Neutralize a single `return Enum::Reason;` site at `site_offset`."""
    s = open(LEDGER).read()
    find = f"return {enum}::{reason};"
    repl = f"return {enum}::None; /* MUTANT */"
    assert s[site_offset:site_offset + len(find)] == find
    line = s.count("\n", 0, site_offset) + 1
    s = s[:site_offset] + repl + s[site_offset + len(find):]
    open(LEDGER, "w").write(s)
    return line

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
        offsets = find_sites(enum, reason)
        n = len(offsets)
        if n == 0:
            restore()
            row.update(verdict="APPLY-ERR", detail="no `return Enum::Reason;` site in ledger.hpp"); rows.append(row)
            print(f"  {enum}::{reason:32} -> APPLY-ERR", flush=True); continue
        row["sites"] = n
        # Mutate each site independently so a multi-site reason (such as CoinbaseWrongEmission's
        # count and sum clauses) is scored KILLED only when every individual site is caught.
        site_verdicts = []
        diffs = []
        for si, off in enumerate(offsets):
            line = apply_site(enum, reason, off)
            suffix = f".s{si + 1}" if n > 1 else ""
            diffs.append(rd.write(f"{slug}{suffix}.diff", mutation_diff(LEDGER)))
            primary = make_target(STV, PRIMARY, os.path.join(rd.path, f"{slug}{suffix}.{PRIMARY}.log"))
            row["logs"].append(primary.log)
            if primary.status == "FAIL":
                sv, sd = "KILLED", f"L{line} {PRIMARY}: {primary.detail}"
            elif primary.status != "PASS":
                sv, sd = primary.status, f"L{line} {PRIMARY}: {primary.detail}"
            elif reason in DEFENSIVE_UNREACHABLE:
                sv, sd = "defensive", DEFENSIVE_UNREACHABLE[reason]
            else:
                sv, sd = "SURVIVED", f"L{line}: {PRIMARY} green with site neutralized"
                for t in ESCALATE:
                    r = make_target(STV, t, os.path.join(rd.path, f"{slug}{suffix}.{t}.log"))
                    row["logs"].append(r.log)
                    if r.status == "FAIL":
                        sv, sd = f"covered:{t}", f"L{line} {r.detail}"; break
                    if r.status != "PASS":
                        sv, sd = r.status, f"L{line} {t}: {r.detail}"; break
            restore()
            site_verdicts.append((sv, sd))
        row["diff"] = diffs[0] if len(diffs) == 1 else diffs
        # Aggregate per-site verdicts: any non-kill/unexpected failure dominates.
        bad_infra = [(sv, sd) for sv, sd in site_verdicts if sv not in ("KILLED", "SURVIVED", "defensive") and not sv.startswith("covered:")]
        survived = [(sv, sd) for sv, sd in site_verdicts if sv == "SURVIVED"]
        if bad_infra:
            v, d = bad_infra[0]
        elif survived:
            v, d = "SURVIVED", "; ".join(sd for _, sd in survived)
        elif all(sv == "defensive" for sv, _ in site_verdicts):
            v, d = "defensive", site_verdicts[0][1]
        elif all(sv == "KILLED" for sv, _ in site_verdicts):
            v, d = "KILLED", "; ".join(sd for _, sd in site_verdicts)
        else:
            cov = [sv for sv, _ in site_verdicts if sv.startswith("covered:")]
            v = cov[0] if cov else site_verdicts[0][0]
            d = "; ".join(sd for _, sd in site_verdicts)
        row.update(verdict=v, detail=d); rows.append(row)
        print(f"  {enum}::{reason:32} ({n} site{'s' if n > 1 else ''}, per-site) -> {v}", flush=True)
    return finalize("requirements", rows, rd, "REQUIREMENT-SET MUTATION MATRIX (native ledger.hpp checks)", expected_rows=[f"{e}::{r}" for e, r in REASONS])

if __name__ == "__main__":
    raise SystemExit(main_guard(main))
