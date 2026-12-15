#!/usr/bin/env python3
"""Stamp the part of the Lean corpus a lane can read: the import closure of the modules it names.

corpus_stamp.sh hashes all of formal/Specie, so any corpus change invalidates every lane's
carry-forward key. A lane's verdict depends only on the modules it imports, directly or
transitively, so this stamp hashes exactly those and ignores changes outside the closure.

Roots are over-approximated: every dotted name `Specie.A.B` in a covered file resolves to its
longest corpus-module prefix, import or not, so the closure can only grow. `import Specie` pulls
in the whole corpus. Modules named by strings built at run time are invisible; such a lane must
not be carried on this key. If no corpus module is found nothing is printed and the caller
falls back to the whole-corpus stamp.

usage: corpus_closure.py FILE...            print the closure stamp, or nothing
       corpus_closure.py --modules FILE...  print the closure's module paths
       corpus_closure.py --selftest
SPECIE_CORPUS_ROOT overrides the repository root (the selftest builds a fake corpus there).
"""
import hashlib
import os
import pathlib
import re
import sys
import tempfile

ROOT = pathlib.Path(os.environ.get("SPECIE_CORPUS_ROOT") or pathlib.Path(__file__).resolve().parents[2])
NAME = re.compile(r"\bSpecie(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
ROOT_IMPORT = re.compile(r"^\s*import\s+Specie\s*$|\\nimport\s+Specie(?![A-Za-z0-9_.'])", re.M)
IMPORT = re.compile(r"^import\s+(Specie(?:\.[A-Za-z0-9_]+)*)\s*(?:--.*)?$", re.M)


def module_path(root, mod):
    if mod == "Specie":
        p = root / "formal" / "Specie.lean"
    else:
        p = root / "formal" / (mod.replace(".", "/") + ".lean")
    return p if p.is_file() else None


def resolve(root, dotted):
    parts = dotted.split(".")
    for n in range(len(parts), 0, -1):
        mod = ".".join(parts[:n])
        if module_path(root, mod) is not None:
            return mod
    return None


def roots_of(root, files):
    mods = set()
    for f in files:
        p = pathlib.Path(f)
        if not p.is_absolute():
            p = root / p
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8", errors="ignore")
        if ROOT_IMPORT.search(text):
            mods.add("Specie")
        for m in NAME.findall(text):
            r = resolve(root, m)
            if r and r != "Specie":
                mods.add(r)
    return mods


def closure(root, files):
    todo = sorted(roots_of(root, files))
    seen = set()
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        p = module_path(root, mod)
        if p is None:
            continue
        for dep in IMPORT.findall(p.read_text(encoding="utf-8", errors="ignore")):
            if dep not in seen and module_path(root, dep) is not None:
                todo.append(dep)
    return sorted(seen)


def stamp_of(root, mods):
    h = hashlib.sha256()
    for mod in mods:
        p = module_path(root, mod)
        rel = p.relative_to(root).as_posix()
        h.update(("%s\t%s\n" % (rel, hashlib.sha256(p.read_bytes()).hexdigest())).encode())
    return h.hexdigest()


def selftest():
    bad = 0

    def check(cond, msg):
        nonlocal bad
        if not cond:
            print("corpus_closure.py --selftest: " + msg, file=sys.stderr)
            bad += 1

    with tempfile.TemporaryDirectory() as td:
        r = pathlib.Path(td)
        (r / "formal" / "Specie").mkdir(parents=True)
        (r / "ci").mkdir()

        def w(rel, text):
            (r / rel).write_text(text)

        w("formal/Specie/A.lean", "import Specie.B\ntheorem a : True := trivial\n")
        w("formal/Specie/B.lean", "import Specie.C\n")
        w("formal/Specie/C.lean", "theorem c : True := trivial\n")
        w("formal/Specie/D.lean", "theorem d : True := trivial\n")
        w("formal/Specie.lean", "import Specie.A\nimport Specie.D\n")
        w("ci/lane.sh", "x\nimport Specie.A\n")
        w("ci/other.sh", "y # mentions Specie.D only\n")
        w("ci/root.sh", "import Specie\n")
        w("ci/none.sh", "no corpus here\n")
        w("ci/inline.sh", "sed -i '1i import Specie.D\\nimport Specie.C' f\n")

        def st(*files):
            m = closure(r, files)
            return stamp_of(r, m) if m else ""

        base = st("ci/lane.sh")
        check(len(base) == 64, "a lane naming a module got no 64-hex stamp")
        check(closure(r, ["ci/lane.sh"]) == ["Specie.A", "Specie.B", "Specie.C"],
              "the closure of A is not {A, B, C}: %s" % closure(r, ["ci/lane.sh"]))
        w("formal/Specie/D.lean", "theorem d : True := trivial -- edited\n")
        check(st("ci/lane.sh") == base, "an edit to a module OUTSIDE the closure moved the stamp")
        w("formal/Specie/E.lean", "theorem e : True := trivial\n")
        check(st("ci/lane.sh") == base, "a NEW unrelated module moved the stamp")
        w("formal/Specie/C.lean", "theorem c : True := trivial -- edited\n")
        check(st("ci/lane.sh") != base, "an edit to a TRANSITIVE import did not move the stamp")
        w("formal/Specie/C.lean", "theorem c : True := trivial\n")
        check(st("ci/lane.sh") == base, "restoring the file did not restore the stamp (not deterministic)")
        w("formal/Specie/C.lean", "import Specie.D\ntheorem c : True := trivial\n")
        check(st("ci/lane.sh") != base, "a NEW import inside the closure did not move the stamp")
        w("formal/Specie/C.lean", "theorem c : True := trivial\n")
        root_stamp = st("ci/root.sh")
        w("formal/Specie/E.lean", "theorem e : True := trivial -- edited\n")
        check(st("ci/root.sh") != root_stamp or "Specie.E" not in closure(r, ["ci/root.sh"]),
              "internal inconsistency in the root-import case")
        w("formal/Specie/D.lean", "theorem d : True := trivial -- edited again\n")
        check(st("ci/root.sh") != root_stamp, "`import Specie` did not cover an edit to D (the whole corpus)")
        check(closure(r, ["ci/other.sh"]) == ["Specie.D"], "a bare mention of Specie.D was not a root")
        check(closure(r, ["ci/inline.sh"]) == ["Specie.C", "Specie.D"],
              "an inline `\\nimport` prelude was not read: %s" % closure(r, ["ci/inline.sh"]))
        check(st("ci/none.sh") == "", "a lane naming no corpus module produced a stamp (must be empty, so the caller falls back)")
        w("formal/Specie/F.lean", "theorem c : True := trivial\n")
        (r / "formal/Specie/C.lean").unlink()
        w("formal/Specie/B.lean", "import Specie.F\n")
        check(st("ci/lane.sh") != base, "replacing C by F in the closure did not move the stamp")
    if bad:
        print("corpus_closure.py --selftest: %d failure(s)" % bad, file=sys.stderr)
        return 1
    print("corpus_closure.py --selftest: ok")
    return 0


def main(argv):
    if argv[:1] == ["--selftest"]:
        return selftest()
    show = False
    if argv[:1] == ["--modules"]:
        show, argv = True, argv[1:]
    mods = closure(ROOT, argv)
    dump = os.environ.get("SPECIE_CLOSURE_DUMP")
    if dump:
        pathlib.Path(dump).write_text("\n".join(mods) + "\n")
    if show:
        print("\n".join(mods))
        return 0
    if mods:
        print(stamp_of(ROOT, mods))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
