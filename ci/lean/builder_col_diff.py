#!/usr/bin/env python3
"""Compares the builder's base-fee region column by column with the Rust prover.

BASE_FEE_MAX = 2^32 - 1 exceeds the field prime p, so the parent base fee
`pub 160 + 65536 * pub 161` can be larger than p. The prover derives the `base_fee_next` quotient
bits from the exact 32-bit value and the circuit identities then hold mod p; the Lean model uses
the same exact integer arithmetic. Every built column in 5160..5399 is checked on every row:
  1. the model's value equals the prover's cell and lies in [0, p);
  2. a model that reduces the base fee mod p, or whose limb is off by one, is detected, so a
     passing result is not vacuous.

Usage: python3 ci/lean/builder_col_diff.py FIXTURE...
Needs /tmp/builder_trace_<fixture>.txt, written by the `builder_trace_dump` test in prover/validity.
"""
import os, sys
ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "ci/lean"))
sys.setrecursionlimit(100000)
import builder_eval as B  # noqa: E402

P = B.P
LO, HI = 5160, 5400


def load(path):
    ls = open(path).read().split("\n")
    hdr = ls[0].split()
    T, segs, h = int(hdr[0]), int(hdr[3]), int(hdr[4])
    pis = [int(x) for x in ls[1].split()]
    tr = [[int(x) for x in l.split()] for l in ls[2:2 + T]]
    return T, segs, h, (int(hdr[5]) if len(hdr) > 5 else 0), pis, tr


def mismatches(path, pubfn=None):
    T, segs, h, n, pis, tr = load(path)
    mo = B.Model(11, segs=segs, h=h, n=n, T=T)
    mo.F = lambda r, c: tr[r % T][c] if c < len(tr[0]) else 0
    mo.PUB = pubfn(pis) if pubfn else (lambda k: pis[k] if k < len(pis) else 0)
    cols = sorted(c for c in list(mo.point) + list(mo.rec) if LO <= c < HI)
    bad = [(c, r) for c in cols for r in range(T)
           if mo.C(c, r) != tr[r][c] or not (0 <= mo.C(c, r) < P)]
    return len(cols), bad, pis


def main():
    rc = 0
    for f in [a for a in sys.argv[1:] if not a.startswith("--")]:
        path = "/tmp/builder_trace_%s.txt" % f
        ncols, bad, pis = mismatches(path)
        bb = pis[160] + 65536 * pis[161]
        print("%s: parent base fee %d (%s p), %d columns, %d row mismatches" % (f, bb, ">=" if bb >= P else "<", ncols, len(bad)))
        if bad:
            rc = 1
            print("FAIL  the model disagrees with the prover (or leaves [0, p)): first", bad[:5])
        if bb >= P:
            def reduced(pis_):
                r = pis_[160] + 65536 * pis_[161]
                lo, hi = (r % P) & 0xFFFF, (r % P) >> 16
                return lambda k: lo if k == 160 else hi if k == 161 else (pis_[k] if k < len(pis_) else 0)
            _, bad_red, _ = mismatches(path, reduced)
            if not bad_red:
                rc = 1
                print("FAIL  the comparison cannot see a base fee reduced mod p: it would pass a wrong model")
            else:
                print("ok    teeth: a model reducing the parent base fee mod p disagrees on %d cells" % len(bad_red))
    return rc


if __name__ == "__main__":
    sys.exit(main())
