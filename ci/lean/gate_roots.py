#!/usr/bin/env python3
"""Enumerate the gates that the Lean root structures name outside a lift list.

The obligation roots `ModPremises` and `Owed` name gates in three ways: through fields typed
`SatAllModP t <lift>.gates`, through fields typed as a structure of per-gate obligations
(`Owed.deriv : DerivGates t`), and through fields that name one gate directly
(`Owed.auth_path_idx`). A gate that is never a candidate is never reported as skipped, so this
module collects the last two kinds in one place shared by every generator.
`ci/lean/check_generator_enumeration.py` checks the result with its own separate walker, on purpose.

Running it prints a count and the first ten gate names.
"""
import glob
import os
import re

D = os.path.join(os.environ.get("SPECIE_ROOT",
                                os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                             "..", ".."))),
                 "formal", "Specie")

ROOTS = ["ModPremises", "Owed"]


def _structures():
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


def _gate_defs():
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


def root_gates():
    """Return the sorted extracted gates a root names via a `SatModP` field or nested structure."""
    structs, gdefs = _structures(), _gate_defs()
    for r in ROOTS:
        assert r in structs, "could not parse `structure %s` -- its shape moved" % r
    seen, gates = set(), set()

    def walk(name):
        if name in seen or name not in structs:
            return
        seen.add(name)
        for _fld, ty in structs[name]:
            for mm in re.finditer(r"SatModP t \(?([A-Za-z0-9_'.]+)", ty):
                nm = mm.group(1)
                if nm.startswith("Specie.Extracted."):
                    gates.add(nm)
                elif nm in gdefs:
                    gates.add(gdefs[nm])
                elif nm.split(".")[-1] in gdefs:
                    gates.add(gdefs[nm.split(".")[-1]])
            head = re.match(r"^([A-Za-z0-9_'.]+)", ty)
            if head:
                nm = head.group(1).split(".")[-1]
                if nm in structs:
                    walk(nm)

    for r in ROOTS:
        walk(r)
    assert gates, "no gate reachable from the roots other than through a lift list -- the walk broke"
    return sorted(gates)


if __name__ == "__main__":
    g = root_gates()
    print("%d gate(s) named by %s other than through a lift list" % (len(g), " + ".join(ROOTS)))
    for x in g[:10]:
        print("   %s" % x)
