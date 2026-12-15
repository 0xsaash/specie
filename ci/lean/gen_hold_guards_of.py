#!/usr/bin/env python3
"""Emit formal/Specie/Machines/HoldGuardsOf.lean: HoldSat.HoldGuards for the construction.

Each field of HoldGuards says a hold guard is 0/1. It is proved field by field, by guard shape:
  t.pp r K    a layout selector: a computation on ppAll.
  t.main r K  where the builder proves boolC<K>: that theorem, which needs an Env.
  t.main r K  where it does not: a named hypothesis per column, since nothing in the corpus
              establishes it and folding it into a larger assumption would hide that.
Products of 0/1 cells are proved from their factors; guards that sum cells can reach 2, so each
distinct sum or difference guard is threaded as its own hypothesis.
"""
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/HoldGuardsOf.lean")

TRACE = "(traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)"
PPALL = "Specie.Machines.LayoutJoint.ppAll segs h n"
PPALLP = "(Specie.Machines.LayoutJoint.ppAll segs h n)"


def _why(guard):
    """Explains in the emitted declaration why a guard is threaded as a hypothesis."""
    if "+" in guard:
        return ("a SUM of 0/1 cells, which can be 2 -- needs the summed selectors ONE-HOT. "
                "DISCHARGED at the construction by `Specie.Machines.BridgeSelOneHot.holdGuard_bridge_sum`, "
                "from `Specie.Gen.WitnessBool.opPreds`: it pins SLOCKW/SRELW/SREGW to `ot r = some 3/4/5` and "
                "`ot r` is one value, so at most one fires.")
    return ("a SUBTRACTION chain, -1 at `pp 1 = 1, pp 32 = 1, SCB2C1 = 1`. DISCHARGED at the "
            "construction by `Specie.Machines.BridgeSelOneHot.holdGuard_scb2`: `c4824` is `pp 1 * SCB2`, so it "
            "is gated by `pp 1`, and `pp 32` fires only at row 1 where `SCB2` is 0 -- segment 1 owns "
            "the second coinbase and `1 / h = 0` once `2 <= h` (`scb2_row1_zero`).")


def _freebits():
    """Columns Env.free01 already proves 0/1 (ColBuilder.freeBitCols)."""
    src = open(os.path.join(D, "Machines/ColBuilder.lean")).read()
    m = re.search(r"^def freeBitCols : List Nat := \[([^\]]*)\]", src, re.M)
    assert m, "could not read `freeBitCols`"
    return set(int(x) for x in re.findall(r"\d+", m.group(1)))


def _cbdef():
    return set(int(x) for x in re.findall(
        r"^def c(\d+) \(free pp", open(os.path.join(D, "Machines/ColBuilder.lean")).read(), re.M))


def _cell_main(k):
    if k in _cbdef():
        return "Specie.Machines.ColBuilder.c%d fr %s pub r" % (k, PPALLP)
    if k in _freebits():
        return "fr r %d" % k
    return "Specie.Machines.ColBuilder.col %d fr %s pub r" % (k, PPALLP)


def fields():
    """Every HoldGuards field as (name, cells, guard, is-plain-product); fails on unreadable guards."""
    s = open(os.path.join(D, "Machines/HoldSat.lean")).read()
    m = re.search(r"^structure HoldGuards \(t : Trace\) : Prop where\n(.*?)(?=^\S)", s, re.M | re.S)
    assert m, "could not locate `structure HoldGuards`"
    out, unparsed = [], []
    for line in m.group(1).splitlines():
        if not line.strip():
            continue
        mm = re.match(r"^  ([A-Za-z_][A-Za-z_0-9']*)\s*:\s*∀ r, (.*?) = 0 ∨", line)
        if not mm:
            unparsed.append(line.strip()[:70]); continue
        nx = re.fullmatch(r"t\.main \(r \+ 1\) (\d+)", mm.group(2).strip())
        if nx:
            out.append((mm.group(1), [("main1", int(nx.group(1)))], mm.group(2).strip(), False))
            continue
        cells = [(k, int(c)) for k, c in re.findall(r"t\.(pp|main) r (\d+)", mm.group(2))]
        if not cells:
            unparsed.append(line.strip()[:70]); continue
        guard = mm.group(2).strip()
        bare = re.sub(r"t\.(?:pp|main) r \d+", "X", guard)
        plain_product = re.fullmatch(r"[X()\s*]*", bare) is not None
        out.append((mm.group(1), list(dict.fromkeys(cells)), guard, plain_product))
    assert out, "parsed no fields from `HoldGuards`"
    # Unreadable guards must fail: silently dropping one would leave the instance missing a field.
    assert not unparsed, ("guard(s) whose cells this cannot read, which would be dropped from the "
                          "instance: %s" % unparsed)
    return out


def main():
    fs = fields()
    cb = open(os.path.join(D, "Machines/ColBuilder.lean")).read()
    boolc = set(int(x) for x in re.findall(r"^theorem boolC(\d+) \(E : Env", cb, re.M))
    envof = open(os.path.join(D, "Machines/EnvOf.lean")).read()
    have_pp = set(int(x) for x in re.findall(r"^theorem pp_(\d+) ", envof, re.M))

    allcells = [(kind, k) for _, cells, _, plain in fs
                for kind, k in cells if plain or len(cells) == 1]
    _seen, threaded, thname = {}, [], {}
    for name, cells, guard, plain in fs:
        if len(cells) > 1 and not plain:
            if guard not in _seen:
                _seen[guard] = "hgd%d" % (len(_seen) + 1)
                threaded.append((_seen[guard], guard))
            thname[name] = _seen[guard]
    ppk = sorted({k for kind, k in allcells if kind == "pp"})
    mainb = sorted({k for kind, k in allcells if kind == "main" and k in boolc})
    freebits = _freebits()
    mainf = sorted({k for kind, k in allcells
                    if kind == "main" and k not in boolc and k in freebits})
    mainh = sorted({k for kind, k in allcells
                    if kind == "main" and k not in boolc and k not in freebits})
    missing = [k for k in ppk if k not in have_pp]
    assert not missing, ("EnvOf has no `pp_%s` reduction for guard column(s) %s -- the layout premise does "
                         "not reach them" % (missing, missing))

    o = ['-- `HoldGuards` FOR THE CONSTRUCTION.  GENERATED by ci/lean/gen_hold_guards_of.py -- do not edit.\n'
         '--\n'
         '-- %d fields over %d distinct guards. The hand-written predecessor proved them all with ONE tactic,\n'
         '-- on the assumption that every hold guard is a layout selector -- true of the 29 holds `HoldSat`\n'
         '-- emitted then, false once 24 more were recovered with guards on MAIN columns. It failed 26 ways,\n'
         '-- and because nothing rebuilt it, `Completeness` was compiled against the stale olean for several\n'
         '-- commits. Generated per field now, so the shapes cannot drift apart again.\n'
         '--\n'
         '--   %d fields: layout selectors %s -- a computation on `ppAll`\n'
         '--   %d fields: main columns %s -- the builder proves booleanity (`boolC`), which needs an `Env`\n'
         '--   %d fields: main columns %s -- NOTHING in the corpus proves these 0/1, so they are named\n'
         '--     hypotheses rather than folded into a larger assumption\n'
         'import Specie.Machines.HoldSat\n'
         'import Specie.Machines.EnvOf\n'
         'import Specie.Machines.ConstructProbe\n'
         '\n'
         'set_option linter.unusedVariables false\n'
         'set_option maxHeartbeats 4000000\n'
         '\n'
         'namespace Specie.Machines.HoldGuardsOf\n'
         '\n'
         'open Specie.Machines.ConstructProbe\n'
         '\n'
         % (len(fs), len(ppk) + len(mainb) + len(mainh),
            sum(1 for kind, _ in allcells if kind == "pp"), ppk,
            sum(1 for kind, k in allcells if kind == "main" and k in boolc), mainb,
            sum(1 for kind, k in allcells if kind == "main" and k not in boolc), mainh)]

    hyps = "".join(
        "    (hm%d : ∀ r, %s = 0 ∨ %s = 1)\n"
        % (k, _cell_main(k), _cell_main(k)) for k in mainh) + "".join(
        "    (hg_%s : ∀ r, (%s).main r 0 = (%s).main r 0)\n" % (nm, TRACE, TRACE)
        for nm, _ in [])

    hyps = hyps + "".join(
        "    -- %s\n    (%s : ∀ r, %s = 0 ∨ %s = 1)\n"
        % (_why(g), nm, g.replace("t.", "(%s)." % TRACE), g.replace("t.", "(%s)." % TRACE))
        for nm, g in threaded)
    o.append("/-- **`HoldGuards` OF THE CONSTRUCTION.** -/\n")
    o.append("theorem holdGuards_traceOfFree (segs h n T : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row)\n"
             "    (pub : Specie.Machines.ColBuilder.Row)\n"
             "    (E : Specie.Machines.ColBuilder.Env fr %s)\n" % PPALLP)
    o.append(hyps)
    o.append("    : Specie.Machines.HoldSat.HoldGuards %s where\n" % TRACE)
    cbdef = set(int(x) for x in re.findall(r"^def c(\d+) \(free pp", cb, re.M))

    def cellexpr(kind, k):
        if kind == "pp":
            return "%s r %d" % (PPALL, k)
        if k in cbdef:
            return "Specie.Machines.ColBuilder.c%d fr %s pub r" % (k, PPALLP)
        if k in freebits:
            return "fr r %d" % k
        return "Specie.Machines.ColBuilder.col %d fr %s pub r" % (k, PPALLP)

    def route(kind, k, i):
        e = cellexpr(kind, k)
        if kind == "pp":
            return ("    have hb%d : %s = 0 ∨ %s = 1 := by\n"
                    "      rw [Specie.Machines.EnvOf.pp_%d]\n"
                    "      first | (split_ifs <;> simp) | simp\n" % (i, e, e, k))
        if k in boolc:
            return "    have hb%d : %s = 0 ∨ %s = 1 := Specie.Machines.ColBuilder.boolC%d E r\n" % (i, e, e, k)
        if k in freebits:
            return ("    have hb%d : %s = 0 ∨ %s = 1 := "
                    "E.free01 r %d (by simp [Specie.Machines.ColBuilder.freeBitCols])\n" % (i, e, e, k))
        return "    have hb%d : %s = 0 ∨ %s = 1 := hm%d r\n" % (i, e, e, k)

    for name, cells, guard, plain in fs:
        if len(cells) == 1:
            kind, k = cells[0]
            if kind == "main1":
                assert k in boolc, ("next-row guard on column %d has no `boolC%d`: nothing proves it "
                                    "0/1, and it would be a new threaded premise" % (k, k))
                o.append("  %s := fun r => by exact Specie.Machines.ColBuilder.boolC%d (pub := pub) E (r + 1)\n" % (name, k))
                continue
            if kind == "pp":
                o.append("  %s := fun r => by\n"
                         "    show %s r %d = 0 ∨ %s r %d = 1\n"
                         "    rw [Specie.Machines.EnvOf.pp_%d]\n"
                         "    first | (split_ifs <;> simp) | simp\n" % (name, PPALL, k, PPALL, k, k))
            elif k in boolc:
                o.append("  %s := fun r => by exact Specie.Machines.ColBuilder.boolC%d (pub := pub) E r\n" % (name, k))
            elif k in freebits:
                o.append("  %s := fun r => by\n"
                         "    exact E.free01 r %d (by simp [Specie.Machines.ColBuilder.freeBitCols])\n"
                         % (name, k))
            else:
                o.append("  %s := fun r => by exact hm%d r\n" % (name, k))
            continue
        if not plain:
            o.append("  %s := %s\n" % (name, thname[name]))
            continue
        shown = guard
        for kind, k in cells:
            src = "t.pp r %d" % k if kind == "pp" else "t.main r %d" % k
            shown = re.sub(r"%s\b" % re.escape(src), cellexpr(kind, k), shown)
        o.append("  %s := fun r => by\n" % name)
        o.append("    show %s = 0 ∨ %s = 1\n" % (shown, shown))
        for i, (kind, k) in enumerate(cells):
            o.append(route(kind, k, i))
        n = len(cells)
        o.append("    %s <;> simp [%s]\n"
                 % (" <;> ".join("rcases hb%d with hb%d | hb%d" % (i, i, i) for i in range(n)),
                    ", ".join("hb%d" % i for i in range(n))))
    o.append("\nend Specie.Machines.HoldGuardsOf\n")

    text = "".join(o)
    open(OUT, "w").write(text)
    nprod = sum(1 for _, cells, _, _ in fs if len(cells) > 1)
    print("wrote %s: %d fields (%d single-cell, %d product); pp guards %s; boolC guards %s; "
          "hypotheses %s (%d lines)"
          % (OUT, len(fs), len(fs) - nprod - len(threaded), nprod, ppk, mainb, mainh + mainf,
             text.count("\n")) + "; threaded whole: %d field(s) over %d distinct guard(s)"
          % (sum(1 for _, cells, _, plain in fs if len(cells) > 1 and not plain), len(threaded)))


if __name__ == "__main__":
    main()
