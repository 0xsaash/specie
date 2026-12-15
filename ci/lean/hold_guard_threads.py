"""The two threaded hold-guard hypotheses, as the generated completeness theorems carry them.

`HoldGuardsOf` cannot prove two of `HoldGuards`' fields for an arbitrary free assignment: the bridge
selector sum is one-hot only for a witness built from a `SelData`, and the SCB2 chain needs `SCB2`
off at row 1. Every theorem that takes a free assignment therefore threads them as `hgd1` / `hgd2`.

The text is derived here, once, from the source `gen_hold_guards_of.py` reads (the non-product
guards of `structure HoldGuards`), so the generators of `OwedOf` and `WitnessComplete` cannot
drift from it.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_hold_guards_of as _hg


def threaded():
    """Returns (name, guard) for each distinct multi-cell non-product guard, in order."""
    seen, out = {}, []
    for _name, cells, guard, plain in _hg.fields():
        if len(cells) > 1 and not plain and guard not in seen:
            seen[guard] = "hgd%d" % (len(seen) + 1)
            out.append((seen[guard], guard))
    return out


def names():
    """Returns the hypothesis names, in order."""
    return [n for n, _ in threaded()]


def args():
    """Returns the hypothesis names as a space-prefixed argument string."""
    return "".join(" " + n for n in names())


def binders(trace, header, why=True):
    """Returns the binder lines for the threaded hypotheses, appended to header."""
    out = list(header)
    for nm, g in threaded():
        gt = g.replace("t.", "(%s)." % trace)
        if why:
            out.append("    -- %s" % _hg._why(g))
        out.append("    (%s : \u2200 r, %s = 0 \u2228 %s = 1)" % (nm, gt, gt))
    return "\n".join(out) + "\n"
