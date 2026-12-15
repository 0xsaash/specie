#!/usr/bin/env python3
"""Mutation matrix for the fold's carried-state bridge welds in prover/fold/specie-fold/src/gadgets.rs.

Each row replaces one weld (genesis pin, IVC-state thread, bridge-op-digest binding) with a
self-connection and runs the consensus_gate test that forges exactly that violation. KILLED means
the guard fails once the weld is gone; the CONTROL row checks the harness reaches the guard.
Run: python3 ci/mutants_fold_bridge.py; shared harness in ci/mutants_lib.py.
"""

import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutants_lib import ROOT, RunDir, HarnessError, baseline, cargo_test, finalize, main_guard, mutation_diff, require_clean
import subprocess

FOLD = os.path.join(ROOT, "prover/fold/specie-fold")
SRC = os.path.join(FOLD, "src/gadgets.rs")

TF = "consensus_gate"

MUTANTS = [
    ("CONTROL genesis-pin (initial == genesis)",
     [("b.assert_zero(d0);", "{ let _z = b.zero(); let _ = d0; b.assert_zero(_z); }")],
     "specie_bridge_carried_weld_rejects_nongenesis_initial",
     "KILLED (harness self-check — a carried initial root != genesis is caught by this pin alone)"),

    ("thread weld (x_entering == aggregate.x_in)",
     [("let d_in = b.sub(x_entering, agg_pis[in_off + i]);", "let d_in = b.sub(x_entering, x_entering);")],
     "specie_bridge_carried_weld_rejects_broken_thread",
     "KILLED — the IVC-state thread: inner_latest must equal the aggregate's entering root"),

    ("bd_out weld (aggregate.bd_out == block PI_BRIDGE_OP_DIGEST)",
     [("let d_bd_out = b.sub(agg_pis[60 + i], block_digest[i]);", "let d_bd_out = b.sub(agg_pis[60 + i], agg_pis[60 + i]);")],
     "specie_bridge_carried_weld_rejects_wrong_block_digest",
     "KILLED — binds the block's bridge-op-digest to the folded aggregate"),
]

def restore():
    """Reverts the mutated source with git checkout."""
    subprocess.run(["git", "checkout", "--", SRC], cwd=ROOT, check=True)

def apply(pairs):
    """Applies each (find, replace) pair once; false if any find string is absent."""
    s = open(SRC).read()
    for find, repl in pairs:
        if find not in s:
            return False
        s = s.replace(find, repl, 1)
    open(SRC, "w").write(s)
    return True

def main():
    require_clean([SRC])
    rd = RunDir("fold_bridge")
    restore()
    for fn in sorted({m[2] for m in MUTANTS}):
        baseline(f"guard {TF}::{fn}", lambda log, fn=fn: cargo_test(FOLD, TF, fn, log), rd)
    rows = []
    for name, pairs, fn, exp in MUTANTS:
        slug = rd.slug(name)
        row = {"name": name, "expected": exp, "logs": [], "diff": None}
        if not apply(pairs):
            restore()
            row.update(verdict="APPLY-ERR", detail="a find string is absent from the source"); rows.append(row)
            print(f"  {name:52} -> APPLY-ERR", flush=True); continue
        row["diff"] = rd.write(f"{slug}.diff", mutation_diff(SRC))
        guard = cargo_test(FOLD, TF, fn, os.path.join(rd.path, f"{slug}.guard.log"))
        row["logs"].append(guard.log)
        restore()
        v, d = {"PASS": ("SURVIVED", guard.detail), "FAIL": ("KILLED", guard.detail)}.get(guard.status, (guard.status, guard.detail))
        row.update(verdict=v, detail=d); rows.append(row)
        print(f"  {name:52} -> {v}", flush=True)
    return finalize("fold_bridge", rows, rd, "FOLD BRIDGE-CARRIED-WELD MUTATION MATRIX", expected_rows=[m[0] for m in MUTANTS])

if __name__ == "__main__":
    raise SystemExit(main_guard(main))
