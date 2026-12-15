#!/usr/bin/env python3
"""Fill a Poseidon2 compression block's cells from its input lanes, using the AIR's own equations.

formal/extracted/poseidon2_perm_equations.txt holds one compression block as the prover builds it:
every asserted equation as a DAG in topological order, with block-relative cells and abstract input
lanes. Each `eq <cell> <node>` says the AIR asserts node = cell, so evaluating the node gives it
the value the AIR requires. The constraint system itself defines the cells.

This keeps a recomputed trace coherent: where a block's input is a column recomputed from the Lean
model, the block must hold the permutation of that input, not of the exported trace's input.
--selftest TRACE fills each block from the trace's own input cells and compares every filled cell
against the trace; a mismatch means the lane packing, evaluation order or equation file is wrong.
The packing (in 0..11 = lo half, in 12..23 = hi half) is confirmed by that check.

Usage: perm_fill.py [--selftest TRACE] [--bases B1,B2,...]
"""
import argparse
import os
import re
import sys

P = 2130706433
ROOT = os.environ.get(
    "SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
)
EQUATIONS = os.path.join(ROOT, "formal/extracted/poseidon2_perm_equations.txt")
INPUTS = os.path.join(ROOT, "formal/extracted/perm_block_inputs.txt")


def parse_block():
    """Parse the equation file into its node DAG, ordered cell equations and output lanes."""
    nodes, eqs, outs = {}, [], {}
    for line in open(EQUATIONS, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        f = line.split()
        if f[0].startswith("n") and f[1] == "=":
            k = int(f[0][1:])
            op = f[2]
            if op == "in":
                nodes[k] = ("in", int(f[3]))
            elif op == "const":
                nodes[k] = ("const", int(f[3]) % P)
            elif op == "cell":
                nodes[k] = ("cell", int(f[3]))
            elif op in ("add", "mul", "sub"):
                nodes[k] = (op, int(f[3]), int(f[4]))
            elif op == "neg":
                nodes[k] = ("neg", int(f[3]))
            else:
                sys.exit(f"perm_fill: unknown node op {op!r} in {line!r}")
        elif f[0] == "eq":
            eqs.append((int(f[1]), int(f[2][1:]) if f[2].startswith("n") else int(f[2])))
        elif f[0] == "out":
            outs[int(f[1])] = int(f[2])
        else:
            sys.exit(f"perm_fill: unknown line {line!r}")
    return nodes, eqs, outs


def fill(nodes, eqs, lanes):
    assert len(lanes) == 24, f"a compression block takes 24 input lanes, got {len(lanes)}"
    cells, memo = {}, {}

    def ev(k):
        if k in memo:
            return memo[k]
        t = nodes[k]
        if t[0] == "in":
            v = lanes[t[1]] % P
        elif t[0] == "const":
            v = t[1]
        elif t[0] == "cell":
            if t[1] not in cells:
                sys.exit(f"perm_fill: node {k} reads cell {t[1]} before any equation defines it "
                         f"-- the equation file is not in topological order")
            v = cells[t[1]]
        elif t[0] == "add":
            v = (ev(t[1]) + ev(t[2])) % P
        elif t[0] == "sub":
            v = (ev(t[1]) - ev(t[2])) % P
        elif t[0] == "mul":
            v = (ev(t[1]) * ev(t[2])) % P
        elif t[0] == "neg":
            v = (-ev(t[1])) % P
        else:
            sys.exit(f"perm_fill: unhandled node {t!r}")
        memo[k] = v
        return v

    for cell, node in eqs:
        cells[cell] = ev(node)
    return cells


def lane_forms(base, air="block_tx24"):
    out = {}
    for line in open(INPUTS, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        f = line.split(None, 4)
        if len(f) >= 5 and f[0] == air and f[1] == str(base):
            out[(f[2], int(f[3]))] = f[4].strip()
    if len(out) != 24:
        sys.exit(f"perm_fill: block {base} has {len(out)} wired lanes, expected 24")
    return out


TERM = re.compile(r"([+-]?\d+)\*([cpP])(\d+)|([+-]?\d+)")


def eval_form(form, cell, prep, pub):
    total = 0
    for m in TERM.finditer(form.replace(" ", "")):
        if m.group(4) is not None:
            total += int(m.group(4))
        else:
            k, kind, idx = int(m.group(1)), m.group(2), int(m.group(3))
            total += k * {"c": cell, "p": prep, "P": pub}[kind](idx)
    return total % P


def lanes_at(base, cell, prep, pub):
    forms = lane_forms(base)
    return [eval_form(forms[("lo", i)], cell, prep, pub) for i in range(12)] + \
           [eval_form(forms[("hi", i)], cell, prep, pub) for i in range(12)]


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--selftest", metavar="TRACE",
                    help="fill every block from this trace's own inputs and compare to its cells")
    ap.add_argument("--bases", default="", help="comma-separated bases to self-test (default: all)")
    args = ap.parse_args()
    nodes, eqs, outs = parse_block()
    print(f"equations: {len(nodes)} nodes, {len(eqs)} asserted cells, {len(outs)} output lanes")

    if not args.selftest:
        return 0

    ls = open(args.selftest).read().split("\n")
    hdr = ls[0].split()
    T, W = int(hdr[0]), int(hdr[1])
    pis = [int(x) for x in ls[1].split()]
    tr = [[int(x) for x in l.split()] for l in ls[2:2 + T]]
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import gen_col_builder as G
    bases = sorted(set(G.perm_bases(INPUTS).values()))
    if args.bases:
        want = {int(x) for x in args.bases.split(",")}
        bases = [b for b in bases if b in want]
    import builder_eval as B
    mo = B.Model(11, segs=int(hdr[3]), h=int(hdr[4]), n=0, T=T)

    bad = 0
    for base in bases:
        rows_bad = 0
        for r in range(T):
            lanes = lanes_at(base, lambda c: tr[r][c] if c < W else 0,
                             lambda c: mo.Pp(r, c), lambda k: pis[k] if k < len(pis) else 0)
            cells = fill(nodes, eqs, lanes)
            for off, v in cells.items():
                col = base + off
                if col < W and tr[r][col] % P != v:
                    rows_bad += 1
                    if rows_bad == 1:
                        print(f"  MISMATCH base {base} row {r} cell +{off} (col {col}): "
                              f"trace {tr[r][col]} filled {v}")
                    break
        if rows_bad:
            print(f"  base {base}: {rows_bad} of {T} rows mismatched")
            bad += 1
        else:
            print(f"  ok base {base}: all {T} rows reproduce the trace exactly")
    print(f"selftest: {len(bases) - bad} of {len(bases)} blocks reproduce the trace")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
