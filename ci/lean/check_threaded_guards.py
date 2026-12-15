#!/usr/bin/env python3
"""Gate: every Lean theorem that takes a free assignment declares all the threaded hold guards.

`HoldGuardsOf` cannot prove two `HoldGuards` fields for an arbitrary free assignment, so each
completeness theorem threads them as hypotheses `hgd1` / `hgd2` (see `hold_guard_threads.py`).
Two generated Lean files (OwedOf, WitnessComplete) carry them, so each generator must build its
binders from that helper; hand edits to the output are lost on regeneration and break
`Completeness`. This check counts the declarations per file and requires generators to use it.

Usage: `check_threaded_guards.py` (gate), `check_threaded_guards.py --selftest` (negative controls).
"""
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hold_guard_threads as hgt  # noqa: E402

CARRIERS = {
    "formal/Specie/Machines/Completeness.lean": 3,
    "formal/Specie/Machines/OwedOf.lean": 2,
    "formal/Specie/Machines/WitnessComplete.lean": 3,
}
GENERATORS = {
    "ci/lean/gen_owed_of.py": "formal/Specie/Machines/OwedOf.lean",
    "ci/lean/gen_witness_complete.py": "formal/Specie/Machines/WitnessComplete.lean",
}


def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def judge(files, gens):
    """Return the violations: wrong guard counts per carrier file or a generator off the helper."""
    bad = []
    names = hgt.names()
    if not names:
        bad.append("no threaded guards derived: the helper reads nothing from `HoldGuards`")
    for rel, want in CARRIERS.items():
        for nm in names:
            got = len(re.findall(r"^    \(%s : " % re.escape(nm), files[rel], re.M))
            if got != want:
                bad.append("%s declares `%s` %d time(s), expected %d (one per free-assignment theorem)"
                           % (rel, nm, got, want))
    for gen, out in GENERATORS.items():
        if "hold_guard_threads" not in gens[gen]:
            bad.append("%s no longer builds its threaded guards from hold_guard_threads.py -- the text "
                       "that writes %s can drift from `HoldGuards` again" % (gen, out))
    return bad


def load():
    """Read the carrier Lean files and generator scripts into dicts keyed by repo-relative path."""
    return ({r: read(r) for r in CARRIERS}, {g: read(g) for g in GENERATORS})


def selftest():
    """Check the gate is clean on the repo and fires on a dropped, duplicated or unthreaded guard."""
    files, gens = load()
    assert not judge(files, gens), "baseline must be clean: %s" % judge(files, gens)
    f2 = dict(files)
    f2["formal/Specie/Machines/OwedOf.lean"] = re.sub(r"^    \(hgd2 : .*$", "", files["formal/Specie/Machines/OwedOf.lean"],
                                             count=1, flags=re.M)
    assert judge(f2, gens), "a dropped hgd2 was not caught"
    g2 = dict(gens)
    g2["ci/lean/gen_owed_of.py"] = gens["ci/lean/gen_owed_of.py"].replace("hold_guard_threads", "xx")
    assert judge(files, g2), "a generator that stopped using the helper was not caught"
    f3 = dict(files)
    f3["formal/Specie/Machines/Completeness.lean"] = files["formal/Specie/Machines/Completeness.lean"].replace(
        "    (hgd1 : ", "    (hgd1 : ", 1) + "\n    (hgd1 : x)\n"
    assert judge(f3, gens), "a duplicated hgd1 was not caught"
    print("selftest: dropped hypothesis / generator off the helper / duplicate are all caught")


def main():
    if "--selftest" in sys.argv:
        selftest()
        return 0
    bad = judge(*load())
    print("threaded guards: %s; carriers: %s" % (", ".join(hgt.names()), ", ".join(
        "%s x%d" % (os.path.basename(k), v) for k, v in CARRIERS.items())))
    if bad:
        for b in bad:
            print("  THREADED  %s" % b)
        return 1
    print("OK: every free-assignment theorem declares every threaded hold guard")
    return 0


if __name__ == "__main__":
    sys.exit(main())
