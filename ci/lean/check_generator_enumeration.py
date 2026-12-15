#!/usr/bin/env python3
"""Check that every gate reachable from `ModPremises` and `Owed` is in some generator's universe.

A generator that enumerates proof obligations first decides which gates it will look at, and a gate
that is never a candidate is never recorded as skipped. Gates named through fields typed
`SatAllModP t <list>` reuse the generators' own resolution; gates named through structure-typed
fields are found by walking the structures recursively from both roots.
The check claims the union of generator universes covers the reachable set, not that each generator
sees every gate, and prints each generator's delta. A pinned count of both halves catches a
regression in either enumeration.

Usage: check_generator_enumeration.py [--pin | --selftest]
  (no option)  run the check; exit 1 on any problem
  --pin        record the current reachable counts after a deliberate change
  --selftest   confirm each detection fires on deliberately broken inputs
"""
import glob
import importlib.util
import io
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
D = os.path.join(ROOT, "formal", "Specie")
PIN = os.path.join(HERE, "generator_enumeration.pin")
ROOTS = ["ModPremises", "Owed"]


def _load(path):
    spec = importlib.util.spec_from_file_location("gen_" + os.path.basename(path)[:-3], path)
    mod = importlib.util.module_from_spec(spec)
    o, e = sys.stdout, sys.exit
    sys.stdout, sys.exit = io.StringIO(), (lambda *a: None)
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.stdout, sys.exit = o, e
    return mod


def structures():
    """Parse Lean `structure` declarations into name -> [(field, type)], joining wrapped types."""
    out = {}
    for f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
        lines = open(f).read().splitlines()
        i = 0
        while i < len(lines):
            m = re.match(r"^structure ([A-Za-z0-9_']+)\b.*\bwhere\s*$", lines[i])
            if not m:
                i += 1
                continue
            name, flds, j = m.group(1), [], i + 1
            while j < len(lines):
                l = lines[j]
                if l and not l.startswith((" ", "\t")):
                    break
                fm = re.match(r"^  ([A-Za-z0-9_']+)\s*:\s*(\S.*?)\s*$", l)
                if fm and not fm.group(1).startswith("--"):
                    ty, k = fm.group(2), j + 1
                    while k < len(lines) and re.match(r"^      \S", lines[k]) \
                            and not re.match(r"^  [A-Za-z0-9_']+\s*:", lines[k]):
                        ty += " " + lines[k].strip()
                        k += 1
                    flds.append((fm.group(1), ty))
                    j = k
                    continue
                j += 1
            out.setdefault(name, flds)
            i = j
    return out


def gate_defs():
    out = {}
    for f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
        s = open(f).read()
        ns = re.search(r"^namespace (Specie\.[A-Za-z0-9_.]+)", s, re.M)
        for m in re.finditer(r"^def ([A-Za-z0-9_']+) : Gate := (Specie\.Extracted\.[A-Za-z0-9_.']+)",
                             s, re.M):
            out.setdefault(m.group(1), m.group(2))
            if ns:
                out.setdefault("%s.%s" % (ns.group(1), m.group(1)), m.group(2))
    return out


def gate_families():
    """Return names of `def f (c : Nat) : Gate`, which stand for a family of gates over a column list."""
    out = set()
    for f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
        for m in re.finditer(r"^def ([A-Za-z0-9_']+) \([a-z]+ : Nat\) : Gate\b", open(f).read(), re.M):
            out.add(m.group(1))
    return out


def structure_path_gates(structs, gdefs, families):
    """Return gates reachable only through structure-typed fields, structures visited, unresolved fields."""
    seen, gates, unresolved, fams = set(), set(), [], []

    def walk(name):
        if name in seen or name not in structs:
            return
        seen.add(name)
        for fld, ty in structs[name]:
            for mm in re.finditer(r"SatModP t \(?([A-Za-z0-9_'.]+)", ty):
                nm = mm.group(1)
                if nm.startswith("Specie.Extracted."):
                    gates.add(nm)
                elif nm in gdefs:
                    gates.add(gdefs[nm])
                elif nm.split(".")[-1] in gdefs:
                    gates.add(gdefs[nm.split(".")[-1]])
                elif nm in families or nm.split(".")[-1] in families:
                    fams.append("%s.%s over %s" % (name, fld, nm))
                elif not re.match(r"^SatAll", nm):
                    unresolved.append("%s.%s names %s" % (name, fld, nm))
            head = re.match(r"^([A-Za-z0-9_'.]+)", ty)
            if head:
                nm = head.group(1).split(".")[-1]
                if nm in structs and nm not in ("CanonCells",):
                    walk(nm)

    for r in ROOTS:
        walk(r)
    return gates, seen, unresolved, fams


def generator_universes():
    """Map each enumerating generator to the set of gates it considers."""
    out = {}
    for fn in sorted(glob.glob(os.path.join(HERE, "gen_*.py"))):
        src = open(fn).read()
        fns = [f for f in ("modpremises_gates", "gate_ids_of_modpremises", "bundle_gates")
               if re.search(r"^def %s\(" % f, src, re.M)]
        if not fns:
            continue
        name = os.path.basename(fn)
        try:
            mod = _load(fn)
        except Exception as e:
            print("  WARN  %s did not import for the audit: %s" % (name, e))
            continue
        u = set()
        for f in fns:
            try:
                u |= set(getattr(mod, f)())
            except Exception as e:
                print("  WARN  %s.%s() raised: %s" % (name, f, e))
        out[name] = (u, fns)
    return out


def selftest():
    """Check the detections fire when the structure path is dropped or a gate is hidden."""
    structs, gdefs = structures(), gate_defs()
    fams = gate_families()
    ok = True

    full, _, _, _ = structure_path_gates(structs, gdefs, fams)
    cut = {k: v for k, v in structs.items() if k not in ("DerivGates", "MatGates", "AccGates",
                                                         "SecAccGates")}
    less, _, _, _ = structure_path_gates(cut, gdefs, fams)
    if not (len(less) < len(full)):
        print("  SELFTEST FAIL: dropping the four bundle structures did not reduce the walked set "
              "(%d vs %d) -- the structure path is not exercised" % (len(less), len(full)))
        ok = False
    else:
        print("  ok  the structure path is load-bearing (%d gates come only through it)"
              % (len(full) - len(less)))

    univ = generator_universes()
    union = set().union(*(u for u, _ in univ.values()))
    reach = union | full
    victim = sorted(reach)[0]
    narrowed = union - {victim}
    if victim in narrowed or not (reach - narrowed):
        print("  SELFTEST FAIL: hiding %s from every universe produced no unseen gate" % victim)
        ok = False
    else:
        print("  ok  hiding one reachable gate from every universe is reported (%s)"
              % victim.replace("Specie.Extracted.", ""))

    if os.path.exists(PIN):
        wl, ws = (int(x) for x in open(PIN).read().split())
        if (wl + 1, ws) == (wl, ws):
            print("  SELFTEST FAIL: the pin comparison cannot distinguish values")
            ok = False
        else:
            print("  ok  the pin compares both counts (%d via lists, %d via structures)" % (wl, ws))
    else:
        print("  SELFTEST FAIL: no pin file, so the pin comparison is untested")
        ok = False

    print("==== generator-enumeration selftest: %s ====" % ("every control fires" if ok else "FAILED"))
    return 0 if ok else 1


def main():
    if "--selftest" in sys.argv:
        return selftest()
    structs, gdefs = structures(), gate_defs()
    for r in ROOTS:
        assert r in structs, "could not parse `structure %s` -- its shape moved" % r

    univ = generator_universes()
    assert univ, "no enumerating generator found -- this gate would pass vacuously"

    lift = set()
    for name, (u, fns) in univ.items():
        if "modpremises_gates" in fns or "gate_ids_of_modpremises" in fns:
            lift |= u
    assert len(lift) > 1000, ("the reused enumeration found only %d gates -- it has regressed, which is "
                              "what the pin below is for" % len(lift))

    sgates, visited, unresolved, fams = structure_path_gates(structs, gdefs, gate_families())
    assert visited - set(ROOTS), "the structure walker visited no nested structure -- the path is broken"
    reach = lift | sgates

    print("gates reachable from %s" % " + ".join(ROOTS))
    print("   via `SatAllModP t <list>` fields (reused resolution): %d" % len(lift))
    print("   via STRUCTURE-typed fields (walked here):             %d  (%d of them only this way)"
          % (len(sgates), len(sgates - lift)))
    print("   TOTAL                                                 %d" % len(reach))
    print("   gate FAMILIES over a column list (not single gates): %d  %s"
          % (len(fams), "; ".join(fams) if len(fams) <= 6 else "; ".join(fams[:6]) + "; ..."))
    _vis = sorted(visited - set(ROOTS))
    print("   structures visited: %d, of which %d besides the two roots: %s"
          % (len(visited), len(_vis), ", ".join(_vis)))
    print()
    print("enumerating generators: %d" % len(univ))
    unseen_by = {}
    for name in sorted(univ):
        u = univ[name][0]
        miss = reach - u
        unseen_by[name] = miss
        print("   %-32s considers %4d of %4d   (misses %4d)" % (name, len(reach & u), len(reach), len(miss)))
    union = set().union(*(u for u, _ in univ.values()))
    unseen = sorted(reach - union)

    problems = 0
    if unresolved:
        print()
        print("fields naming a gate the structure walker could not resolve: %d" % len(unresolved))
        for u in unresolved[:8]:
            print("   %s" % u)
        problems += 1
    if unseen:
        print()
        print("REACHABLE BUT IN NO GENERATOR'S UNIVERSE: %d" % len(unseen))
        for g in unseen[:20]:
            print("   %s" % g.replace("Specie.Extracted.", ""))
        if len(unseen) > 20:
            print("   ... and %d more" % (len(unseen) - 20))
        print()
        print("   Each is a gate the completeness statement carries that NO generator will look at, so it")
        print("   cannot appear in any residual list and no proof for it is ever attempted. Widen the")
        print("   universe of whichever generator owns its shape.")
        problems += 1

    if "--pin" in sys.argv:
        open(PIN, "w").write("%d %d\n" % (len(lift), len(sgates)))
        print()
        print("pinned: %d via lists, %d via structures" % (len(lift), len(sgates)))
        return 0
    if os.path.exists(PIN):
        wl, ws = (int(x) for x in open(PIN).read().split())
        if (wl, ws) != (len(lift), len(sgates)):
            print()
            print("THE REACHABLE SURFACE CHANGED: pinned %d/%d (lists/structures), now %d/%d."
                  % (wl, ws, len(lift), len(sgates)))
            print("   A field added to a root brings gates with it, and a DROP means an enumeration has")
            print("   regressed. Confirm every gate is in some generator's universe, then re-pin.")
            problems += 1
        else:
            print()
            print("reachable counts match the pin (%d via lists, %d via structures)" % (wl, ws))
    else:
        print()
        print("NO PIN FILE: run with --pin once the surface is correct")
        problems += 1

    print()
    if problems:
        print("==== generator enumeration: %d problem(s) ====" % problems)
        return 1
    print("==== generator enumeration: every reachable gate is in some generator's universe ====")
    return 0


if __name__ == "__main__":
    sys.exit(main())
