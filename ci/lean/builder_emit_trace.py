#!/usr/bin/env python3
"""Emit the Lean model's reconstructed trace as a trace file, with per-column provenance.

builder_model_diff.py checks expression-pinned equations on this reconstruction but never writes
it out. This writes it in the format `builder_trace_dump` emits, so the Rust evaluator can check
every AIR assertion on the same cells. A `.provenance` file labels each column:
  lean-built  a ColBuilder column; lean-model  the zero-flag inverse recomputed from the model;
  zeroed      no Lean witness supplies it; borrowed  taken from the Rust trace, not justified
              by the Lean proof. Derived permutation blocks are labelled lean-derived-perm.

Usage: python3 ci/lean/builder_emit_trace.py FIXTURE --out FILE [--trace-dir DIR]
       [--derive-perm BASES|incoherent|fixpoint]
"""
import argparse
import os
import re
import sys

ROOT = os.environ.get(
    "SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import builder_eval as B  # noqa: E402
import builder_model_diff as D  # noqa: E402
import gen_col_builder as G  # noqa: E402
import owed_classify as M  # noqa: E402
import perm_fill as PF  # noqa: E402

sys.setrecursionlimit(100000)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("fixture")
    ap.add_argument("--trace-dir", default="/tmp")
    ap.add_argument("--out", required=True)
    ap.add_argument("--derive-perm", default="",
                    help="comma-separated perm-block bases to DERIVE from the reconstruction's own "
                         "cells instead of borrowing from Rust, or `incoherent` for every block whose "
                         "wired inputs read a recomputed column")
    args = ap.parse_args()

    path = os.path.join(args.trace_dir, f"builder_trace_{args.fixture}.txt")
    bodies = M.gate_bodies(air="BlockAir")
    zero_columns = D.unsupplied(bodies)

    mo = D.trace_model(path, False, zero_columns)
    header = open(path).readline().split()
    T, W = int(header[0]), int(header[1])

    built = set(mo.point) | set(mo.rec)
    prov = {}
    for c in range(W):
        if c in built:
            prov[c] = "lean-built"
        elif c == D.ZERO_TEST_INVERSE:
            prov[c] = "lean-model"
        elif c in zero_columns:
            prov[c] = "zeroed"
        else:
            prov[c] = "borrowed"

    counts = {}
    for c in range(W):
        counts[prov[c]] = counts.get(prov[c], 0) + 1
    print(f"reconstruction of {args.fixture}: {T} rows x {W} cols")
    for k in ("lean-built", "lean-model", "zeroed", "borrowed"):
        print(f"  {k:<12} {counts.get(k, 0):>5} columns")

    bor = sorted(c for c in range(W) if prov[c] == "borrowed")
    runs = []
    for c in bor:
        if runs and c == runs[-1][1] + 1:
            runs[-1][1] = c
        else:
            runs.append([c, c])
    print(f"  borrowed runs: {len(runs)}")
    for a, b in runs[:8]:
        print(f"    {a}-{b}" if a != b else f"    {a}")
    if len(runs) > 8:
        print(f"    ... and {len(runs) - 8} more")

    pis = [int(x) for x in open(path).read().split("\n")[1].split()]
    rows = []
    for r in range(T):
        rows.append([mo.M(r, c) % B.P for c in range(W)])
        if (r + 1) % 32 == 0:
            print(f"  {r + 1}/{T} rows emitted", flush=True)

    pbases = []
    for _b in sorted(set(G.perm_bases(os.path.join(ROOT, "formal/extracted/perm_block_inputs.txt")).values())):
        try:
            PF.lane_forms(_b)
        except SystemExit:
            continue
        pbases.append(_b)
    recomputed = {c for c in range(W) if prov[c] in ("lean-built", "lean-model")}
    incoherent = []
    for b in pbases:
        try:
            forms = PF.lane_forms(b)
        except SystemExit:
            continue
        reads = set()
        for f in forms.values():
            for m in PF.TERM.finditer(f.replace(" ", "")):
                if m.group(2) == "c":
                    reads.add(int(m.group(3)))
        if reads & recomputed:
            incoherent.append((b, sorted(reads & recomputed)))
    print(f"  perm blocks whose inputs read a recomputed column: {len(incoherent)} of {len(pbases)}")
    for b, rs in incoherent:
        print(f"    base {b:<5} reads recomputed {rs[:6]}{' ...' if len(rs) > 6 else ''}")

    if args.derive_perm:
        if args.derive_perm == "incoherent":
            want = [b for b, _ in incoherent]
        elif args.derive_perm == "fixpoint":
            want, known = [], set(recomputed)
            while True:
                added = []
                for b in pbases:
                    if b in want:
                        continue
                    try:
                        forms = PF.lane_forms(b)
                    except SystemExit:
                        continue
                    reads = set()
                    for f in forms.values():
                        for m in PF.TERM.finditer(f.replace(" ", "")):
                            if m.group(2) == "c":
                                reads.add(int(m.group(3)))
                    if reads <= known:
                        added.append(b)
                if not added:
                    break
                for b in added:
                    want.append(b)
                    known |= {c for c in range(b, b + 215) if c < W}
                print(f"  fixpoint pass: +{len(added)} block(s) {added}")
            print(f"  fixpoint: {len(want)} of {len(pbases)} blocks derivable from the model's columns")
        else:
            want = [int(x) for x in args.derive_perm.split(",")]
        nodes, eqs, outs = PF.parse_block()
        span = {b: range(b, b + 215) for b in want}
        def deps(b):
            reads = set()
            for f in PF.lane_forms(b).values():
                for m in PF.TERM.finditer(f.replace(" ", "")):
                    if m.group(2) == "c":
                        reads.add(int(m.group(3)))
            return {o for o in want if o != b and any(c in span[o] for c in reads)}
        order, placed = [], set()
        while len(order) < len(want):
            ready = [b for b in want if b not in placed and deps(b) <= placed]
            if not ready:
                sys.exit(f"perm derivation: cyclic dependency among {sorted(set(want) - placed)}")
            for b in sorted(ready):
                order.append(b); placed.add(b)
        print(f"  deriving perm blocks in dependency order: {order}")
        for b in order:
            for r in range(T):
                lanes = PF.lanes_at(b,
                                    lambda c: rows[r][c] if c < W else 0,
                                    lambda c: mo.Pp(r, c),
                                    lambda k: pis[k] if k < len(pis) else 0)
                for off, v in PF.fill(nodes, eqs, lanes).items():
                    if b + off < W:
                        rows[r][b + off] = v
            for off in range(215):
                if b + off < W:
                    prov[b + off] = "lean-derived-perm"
            print(f"    base {b}: 215 cells x {T} rows derived from the reconstruction")

    with open(args.out, "w") as f:
        f.write(" ".join(header) + "\n")
        f.write(" ".join(str(x) for x in pis) + "\n")
        for row in rows:
            f.write(" ".join(str(x) for x in row) + "\n")

    pmap = args.out + ".provenance"
    with open(pmap, "w") as f:
        f.write("# column\tprovenance  (lean-built | lean-model | lean-derived-perm | zeroed"
                " | borrowed)\n")
        for c in range(W):
            f.write(f"{c}\t{prov[c]}\n")
    print(f"wrote {args.out} and {pmap}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
