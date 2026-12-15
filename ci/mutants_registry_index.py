#!/usr/bin/env python3
"""Mutation matrix for the registry-transition path-index accumulator (`registry_transition24.rs`).

Each row neutralizes one constraint of the index accumulator (IDX/POW/ABP columns) and runs its
paired negative test, which asserts the forged trace is rejected; the test failing means the
mutant accepted the forgery (KILLED). The CONTROL row checks the last-row root weld.

Usage: python3 ci/mutants_registry_index.py [name-substring]
"""

import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutants_lib import ROOT, RunDir, baseline, cargo_test, finalize, main_guard, mutation_diff, require_clean
import subprocess

PROVER = os.path.join(ROOT, "prover", "validity")
AIR = os.path.join(ROOT, "prover/validity/src/air/registry_transition24.rs")
NEUT = "builder.assert_zero(AB::Expr::zero()); /* MUTANT */"
GUARD_FILE = "pq_w24_registry_index_pi"

MUTANTS = [
    ("CONTROL last-row new_root exit weld",
     ["builder.when_last_row().assert_eq(n_exit, new_root[i].clone());"],
     "pq_w24_registry", "pq_w24_registry_transition_circuit_sound",
     "KILLED (harness self-check: the tampered-new_root negative flips without the exit weld)"),
    ("IDX exit weld (last row: IDX + ABP·POW == index PI)",
     ["builder.when_last_row().assert_eq(l(IDX) + l(ABP) * l(POW), index);"],
     GUARD_FILE, "t1_forged_index_pi_on_valid_path_is_rejected",
     "KILLED — the SOLE binding of the index PI to the accumulator: without it any index composes with a valid path (the control accepts index+1, a flipped bit and 0)."),
    ("IDX first-row pin (IDX == 0)",
     ["builder.when_first_row().assert_zero(l(IDX));"],
     GUARD_FILE, "t2_idx_first_row_offset_is_rejected",
     "KILLED — an IDX chain starting at δ satisfies every recurrence step and exits at index+δ; only this pin rejects it."),
    ("POW first-row pin (POW == 1)",
     ["builder.when_first_row().assert_eq(l(POW), one.clone());"],
     GUARD_FILE, "t3_pow_first_row_doubled_is_rejected",
     "KILLED — powers 2,4,8,… satisfy every doubling step and exit at 2·index; only this pin rejects it."),
    ("ABP product (ABP == ACTIVE·BIT)",
     ["builder.assert_eq(l(ABP), active.clone() * bit.clone());"],
     GUARD_FILE, "t4_padding_row_bit_reaching_the_index_is_rejected",
     "KILLED — with the product unenforced the ABP helper is free: ABP=1 on a padding row (ACTIVE=0) adds 2^30 to the index and composes."),
    ("IDX recurrence (next.IDX == IDX + ABP·POW)",
     ["builder.when_transition().assert_eq(next[IDX].into(), l(IDX) + l(ABP) * l(POW));"],
     GUARD_FILE, "t5_idx_recurrence_break_is_rejected",
     "KILLED — an interior +7 jump in the IDX chain is invisible to every other constraint."),
    ("POW recurrence (next.POW == POW + ACTIVE·POW)",
     ["builder.when_transition().assert_eq(next[POW].into(), l(POW) + active.clone() * l(POW));"],
     GUARD_FILE, "t6_pow_recurrence_break_is_rejected",
     "KILLED — a POW chain that stops doubling below the set bit halves the exit; only this recurrence rejects it."),
]

COMPLETENESS = (GUARD_FILE, "honest_index_pi_proves_and_evaluates")

def restore():
    """Revert the mutated AIR source with git checkout."""
    subprocess.run(["git", "checkout", "--", AIR], cwd=ROOT, check=True)

def apply(finds):
    """Neutralize each constraint string in the AIR source; False if any is missing."""
    s = open(AIR).read()
    for find in finds:
        if find not in s:
            return False
        s = s.replace(find, NEUT, 1)
    open(AIR, "w").write(s)
    return True

def main():
    filt = sys.argv[1] if len(sys.argv) > 1 else None
    selected = [m for m in MUTANTS if not filt or filt.lower() in m[0].lower() or m[0].startswith("CONTROL")]
    require_clean([AIR])
    rd = RunDir("registry_index")
    restore()
    baseline("completeness %s::%s" % COMPLETENESS, lambda log: cargo_test(PROVER, *COMPLETENESS, log), rd)
    for tf, fn in sorted({(m[2], m[3]) for m in selected}):
        baseline(f"guard {tf}::{fn}", lambda log, tf=tf, fn=fn: cargo_test(PROVER, tf, fn, log), rd)
    rows = []
    for i, (name, finds, tf, fn, exp) in enumerate(selected):
        row = {"name": name, "expected": exp, "logs": [], "diff": None}
        restore()
        if not apply(finds):
            restore()
            row.update(verdict="APPLY-ERR", detail="find string absent — the AIR moved under the runner"); rows.append(row); continue
        row["diff"] = rd.write(f"{i:02d}_mutation.diff", mutation_diff(AIR))
        log = os.path.join(rd.path, f"{i:02d}_guard.log")
        r = cargo_test(PROVER, tf, fn, log)
        row["logs"].append(os.path.relpath(log, ROOT))
        restore()
        verdict = {"PASS": "SURVIVED", "FAIL": "KILLED"}.get(r.status, r.status)
        row.update(verdict=verdict, detail=r.detail); rows.append(row)
        print(f"  {name:64} -> {verdict}", flush=True)
    restore()
    return finalize("registry_index", rows, rd, "REGISTRY-TRANSITION INDEX-ACCUMULATOR MUTATION MATRIX", expected_rows=[m[0] for m in MUTANTS])

if __name__ == "__main__":
    sys.exit(main_guard(main))
