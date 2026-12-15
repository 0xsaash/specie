#!/usr/bin/env python3
"""Check that a level quantifier over a row-offset accessor is bounded.

Some trace accessors turn a level into a row offset, for example `sibs t j h k` is the cell at row
`j*h + 2 + k`. A predicate `forall k, <accessor> base k = ...` with no bound on `k` constrains cells
outside its own instance, and two instances whose bases differ by the stride share a cell, so no
multi-instance trace satisfies it. Theorems proved from it still compile but hold vacuously.

The check fails when a `Prop` quantifies a level unboundedly over such an accessor, unless its name
ends in `Unbounded` (a predicate kept on purpose as the record of a rejected design). The counts
are pinned in level_bounds.pin. Multi-line signatures must be matched.

Usage: check_level_bounds.py [--selftest]
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
F = os.path.join(ROOT, "formal", "Specie")
PIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "level_bounds.pin")

ACCESSOR = re.compile(r"^def (\w+) \(t : Trace\) \(([^)]*)\) : (\w+) :=\s*(.*)$", re.M)
ROWSUM = re.compile(r"\b(word|main) t \(?[^)]*\+\s*\w+\)?")
PROPDEF = re.compile(r"^def (\w+)(?:[^\n]*\n(?!def |theorem |/--))*?[^\n]*: Prop :=\n((?:  [^\n]*\n)+)", re.M)
UNBOUNDED = re.compile(r"∀ (\w+), (?!\w+ <)")


def sources():
    for dp, _, fns in os.walk(F):
        for fn in sorted(fns):
            if fn.endswith(".lean"):
                p = os.path.join(dp, fn)
                yield os.path.relpath(p, F), open(p, encoding="utf-8").read()


def accessors():
    """Find accessors that turn a level variable into a row offset."""
    out = {}
    for fn, src in sources():
        for m in ACCESSOR.finditer(src):
            name, args, _, body = m.groups()
            if ROWSUM.search(body) and " k" in args:
                out[name] = (fn, body.strip()[:64])
    return out


def offenders(acc, propdef=PROPDEF, srcs=None):
    """List Props that quantify a level without a bound over one of the accessors."""
    out = []
    for fn, src in (sources() if srcs is None else srcs):
        for m in propdef.finditer(src):
            name, body = m.groups()
            unb = sorted(set(UNBOUNDED.findall(body)))
            used = sorted(a for a in acc if re.search(r"\b%s\b" % a, body))
            if unb and used:
                out.append((name, fn, unb, used))
    return out


def main():
    acc = accessors()
    offs = offenders(acc)
    allowed = [o for o in offs if o[0].endswith("Unbounded")]
    bad = [o for o in offs if not o[0].endswith("Unbounded")]

    print("row-offset accessors (a level becomes a row): %d" % len(acc))
    for n, (fn, b) in sorted(acc.items()):
        print("   %-10s %-22s %s" % (n, fn, b))
    print()
    print("predicates quantifying a level UNBOUNDED over one: %d (%d kept as rejected records)"
          % (len(offs), len(allowed)))
    for name, fn, unb, used in offs:
        print("   %-24s %-22s %s %s" % (name, fn, unb, used))

    if bad:
        print()
        for name, fn, unb, used in bad:
            print("  LEVEL    %s (%s) quantifies %s unbounded over %s" % (name, fn, unb, used))
        print("           Two instances at bases a stride apart then share a cell, so no multi-instance")
        print("           trace satisfies it and everything proved FROM it holds vacuously. Bound the")
        print("           quantifier by the fold's depth, or rename it `*Unbounded` if it is a record.")
        return 1

    counts = [len(acc), len(offs), len(allowed)]
    if not os.path.exists(PIN):
        open(PIN, "w").write("%d %d %d\n" % tuple(counts))
        print("\n  wrote the pin: %s" % counts)
        return 0
    want = [int(x) for x in open(PIN).read().split()[:3]]
    if want != counts:
        print("\n  LEVEL    the counts moved: pinned %s, measured %s" % (want, counts))
        print("           A NEW row-offset accessor needs its predicates checked by hand; a new")
        print("           unbounded record needs a reason. Repin once you have decided which.")
        return 1
    print("\nlevel-bound counts match the pin (%d accessors, %d unbounded, all %d rejected records)"
          % tuple(want))
    return 0


def selftest():
    acc = accessors()
    ok = True

    strict = re.compile(r"^def (\w+)[^\n]*: Prop :=\n((?:  [^\n]*\n)+)", re.M)
    full, part = len(offenders(acc)), len(offenders(acc, strict))
    if full > part:
        print("  ok  multi-line signatures are load-bearing (%d of %d instances are only found with"
              " them)" % (full - part, full))
    else:
        print("  DEAD  every instance has a one-line signature; this control cannot catch the trap")
        ok = False

    names = [o[0] for o in offenders(acc)]
    bounded = [n for n in ("RailCarries", "ApCarries") if n not in names]
    if len(bounded) == 2:
        print("  ok  the bounded predicates are not flagged (RailCarries, ApCarries)")
    else:
        print("  DEAD  a bounded predicate is being flagged, or is missing: %r" % names)
        ok = False

    bad_src = ("def ProbeBad (t : Trace) (P : Word → Word → Word)\n"
               "    (j h i : Nat) : Prop :=\n"
               "  (∀ k, sibs t j h k = f i k)\n"
               "  ∧ True\n")
    good_src = ("def ProbeGood (t : Trace) (P : Word → Word → Word)\n"
                "    (j h i : Nat) : Prop :=\n"
                "  (∀ k, k < h - 2 → sibs t j h k = f i k)\n"
                "  ∧ True\n")
    got = [o[0] for o in offenders(acc, srcs=[("probe_bad.lean", bad_src),
                                              ("probe_good.lean", good_src)])]
    if got == ["ProbeBad"]:
        print("  ok  the real pipeline catches an unbounded probe and passes the bounded one")
    else:
        print("  DEAD  the pipeline reported %r on the two probes, expected ['ProbeBad']" % got)
        ok = False

    if offenders({}) == []:
        print("  ok  the accessor set is load-bearing (no accessors -> no instances)")
    else:
        print("  DEAD  instances are reported with an empty accessor set"); ok = False

    print("==== level-bound selftest: %s ====" % ("every control fires" if ok else "A CONTROL DID NOT FIRE"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(selftest() if "--selftest" in sys.argv else main())
