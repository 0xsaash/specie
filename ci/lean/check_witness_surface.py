#!/usr/bin/env python3
"""Pins two different facts about the column surface of the Lean witness construction.

(a) Every column a builder definition reads must be supplied. `Specie.Machines.ColBuilder.col`'s 495
column definitions read 363 distinct free-row columns. `Specie.Machines.WitnessPerm.frOfPerm`
supplies 228 from the wired perm blocks and `Specie.Machines.WitnessInput.frOfWit` names the other
135 as the block's own witness. The partition is exact and must stay so: `frOfWit` falls through to
a literal 0, so a definition reading an unsupplied column would silently compute from zero.

(b) 104 columns are supplied by nothing and are zero in every constructed trace. Only the `Residual`
structure refers to them, and four carry live AIR gates (columns 7883-7886, the signature tweak
`apKp`), so the construction cannot express a nonzero tweak. Run with `--selftest` for the controls.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
F = os.path.join(ROOT, "formal", "Specie")
PIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "witness_surface.pin")

CDEF = re.compile(r"^def c\d+ \(free pp : Nat → Row\) \(pub : Row\)(.*?)(?=^def |^theorem |\Z)",
                  re.M | re.S)
ACC = re.compile(r"free (\((?:[^()]|\([^()]*\))*\)|[^\s()]+) (\d+)")


GATE_GATES = 31
GATE_COLS = 34
GATE_IN_BUILDER = 28
GATE_UNSUPPLIED = 0


def gate_surface():
    """Count owed gates whose columns are all free, and return that count with the column set."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import owed_classify as oc
    per, bodies, cd = oc.owed_by_field(), oc.gate_bodies(), oc.col_defs()
    al = oc.aliases()
    cols, n = set(), 0
    for g in sorted({x for v in per.values() for x in v}):
        b = bodies.get(al.get(g, g), "")
        c = {int(x) for x in re.findall(r"\((?:l|n) (\d+)\)", b)}
        if c and {oc.kind_of_col(cd, x) for x in c} == {"free"}:
            n += 1
            cols |= c
    return n, cols


def measure():
    """Read the Lean sources and return the defined, read, referenced, written and perm column sets."""
    cb = open(os.path.join(F, "Machines/ColBuilder.lean"), encoding="utf-8").read()
    wi = open(os.path.join(F, "Machines/WitnessInput.lean"), encoding="utf-8").read()
    wp = open(os.path.join(F, "Machines/WitnessPerm.lean"), encoding="utf-8").read()

    defined = set(int(x) for x in re.findall(r"^def c(\d+) \(free pp", cb, re.M))
    defread = set()
    for m in CDEF.finditer(cb):
        for _, c in ACC.findall(m.group(1)):
            defread.add(int(c))
    allref = set(int(c) for _, c in ACC.findall(cb))

    assert re.search(r"if c = \d+ then w\.\w+ r(?: \d+)? else\s*\n\s*0", wi), \
        "frOfWit's fallthrough is not the literal 0 this check assumes -- re-read it"
    written = set(int(m) for m in re.findall(r"if c = (\d+) then", wi[wi.index("def frOfWit"):]))

    bases = set(int(x) for x in re.search(
        r"def permBases : List Nat := \[([^\]]*)\]", wp).group(1).split(","))
    rng = [(int(a), int(b)) for a, b in re.findall(r"if (\d+) ≤ c ∧ c < (\d+) then", wp)]
    overlay = set(a for a, _ in rng)
    if bases != overlay:
        return None, ("`permBases` and `frOfPerm`'s ranges name different bases: list-only %s, "
                      "overlay-only %s" % (sorted(bases - overlay), sorted(overlay - bases)))
    perm = set()
    for a, b in rng:
        perm |= set(range(a, b))

    return (defined, defread, allref, written, perm), None


def gated(zero):
    """List owed gates sitting on the given zero-valued columns."""
    p = os.path.join(F, "DefBridgeResidual.txt")
    if not os.path.exists(p):
        return []
    rows = re.findall(r"^--   (\S+)\s+\(column (\d+)\)", open(p, encoding="utf-8").read(), re.M)
    return sorted(g for g, c in rows if int(c) in zero)


def runs(xs):
    """Format a set of column numbers as comma-separated ranges."""
    out = []
    for c in sorted(xs):
        if out and c == out[-1][1] + 1:
            out[-1][1] = c
        else:
            out.append([c, c])
    return ", ".join("%d-%d(%d)" % (a, b, b - a + 1) if b > a else str(a) for a, b in out)


def main():
    m, err = measure()
    if err:
        print("  SURFACE  %s" % err)
        return 1
    defined, defread, allref, written, perm = m
    unsupplied = defread - written - perm
    zero = allref - defined - written - perm
    g = gated(zero)

    print("(a) the read surface of the column DEFINITIONS")
    print("    columns defined by `Specie.Machines.ColBuilder.col`              %d" % len(defined))
    print("    distinct free-row columns those definitions read %d" % len(defread))
    print("      supplied by the perm overlay                   %d" % len(defread & perm))
    print("      named by `frOfWit`                             %d" % len(defread & written))
    print("      UNSUPPLIED (must be 0)                         %d" % len(unsupplied))
    if unsupplied:
        print("  SURFACE  a column DEFINITION reads a column nothing supplies: %s" % runs(unsupplied))
        print("           `frOfWit` falls through to 0, so that definition computes from a zero.")
        return 1

    print()
    print("(b) columns supplied by nothing, hence identically zero in any constructed trace")
    print("    referenced anywhere in Machines/ColBuilder.lean           %d" % len(allref))
    print("    of those, neither defined nor supplied           %d" % len(zero))
    print("      %s" % runs(zero))
    print("    owed gates on one of them                        %d  %s"
          % (len(g), ", ".join(x.replace("Specie.Extracted.", "") for x in g)))

    ngates, gcols = gate_surface()
    sup = written | perm
    print()
    print("(c) columns the OWED GATES constrain, which (a) and (b) cannot see")
    print("    owed gates whose every column is free            %d" % ngates)
    print("    distinct free columns they constrain             %d" % len(gcols))
    print("      also in the builder's read surface             %d" % len(gcols & defread))
    print("      neither built nor supplied                     %d" % len(gcols - defread - sup))
    cbad = []
    for name, want, got in (("gates", GATE_GATES, ngates),
                            ("columns", GATE_COLS, len(gcols)),
                            ("overlap with the builder", GATE_IN_BUILDER, len(gcols & defread)),
                            ("unsupplied", GATE_UNSUPPLIED, len(gcols - defread - sup))):
        if want != got:
            cbad.append("(c) %s: pinned %d, measured %d" % (name, want, got))
    if gcols == defread:
        cbad.append("(c) the gate surface and the builder read surface are the SAME set -- "
                    "section (c) is measuring (a) over again")
    if cbad:
        print()
        for b in cbad:
            print("  SURFACE  %s" % b)
        return 1
    print("    (both surfaces are %d columns and share %d -- they are different sets)"
          % (len(gcols), len(gcols & defread)))

    counts = [len(defread), len(unsupplied), len(zero), len(g)]
    if not os.path.exists(PIN):
        open(PIN, "w").write("%d %d %d %d\n" % tuple(counts))
        print("\n  wrote the pin: %s" % counts)
        return 0
    want = [int(x) for x in open(PIN).read().split()[:4]]
    if want != counts:
        print("\n  SURFACE  the counts moved: pinned %s, measured %s" % (want, counts))
        print("           (a) is read-surface and unsupplied; (b) is zero-valued and gated.")
        return 1
    print("\ncounts match the pin: %d read by definitions, %d unsupplied, %d identically zero, %d gated"
          % tuple(want))
    return 0


def selftest():
    """Run the negative controls and report whether every one fires."""
    m, err = measure()
    assert not err, err
    defined, defread, allref, written, perm = m
    ok = True

    if len(allref) > len(defread):
        print("  ok  definition-reads and all-references differ (%d vs %d) -- conflating them is what"
              " produced the false '%d unsupplied'" % (len(defread), len(allref), len(allref - defread)))
    else:
        print("  DEAD  the two read sets coincide; this control cannot catch the conflation"); ok = False

    if defread - perm and defread - written and not (defread - perm - written):
        print("  ok  the definition read surface partitions exactly into perm (%d) + frOfWit (%d)"
              % (len(defread & perm), len(defread & written)))
    else:
        print("  DEAD  the partition is not exact, so (a)'s pin of 0 is not meaningful"); ok = False

    zero = allref - defined - written - perm
    if zero and gated(zero):
        print("  ok  (b) is non-empty (%d columns) and %d owed gates sit on them"
              % (len(zero), len(gated(zero))))
    elif not zero:
        probe = next((c for c in sorted(allref & written) if gated({c})), None)
        mut = allref - defined - (written - {probe}) - perm if probe is not None else set()
        if probe is not None and probe in mut and gated(mut):
            print("  ok  (b) is empty (the goal state) and the check is sensitive: dropping the supply of column %d reports it, with %d owed gate(s) on it"
                  % (probe, len(gated(mut))))
        else:
            print("  DEAD  (b) is empty and no supplied column has a gate on it, so dropping a supply would not show"); ok = False
    else:
        print("  DEAD  (b) is ungated, so there is nothing to pin"); ok = False

    cb = open(os.path.join(F, "Machines/ColBuilder.lean"), encoding="utf-8").read()
    other = [row for row, _ in ACC.findall(cb) if row != "r"]
    if other:
        print("  ok  non-`free r` accessors are matched (%d: %s)"
              % (len(other), ", ".join(sorted(set(other))[:4])))
    else:
        print("  DEAD  only `free r N` is matched"); ok = False

    print("==== witness-surface selftest: %s ====" % ("every control fires" if ok else "A CONTROL DID NOT FIRE"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(selftest() if "--selftest" in sys.argv else main())
