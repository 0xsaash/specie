#!/usr/bin/env python3
"""Stamp the part of the Lean corpus a lane can read: the import closure of the modules it names.

The stamp hashes the modules the lane imports directly or transitively.
Roots are over-approximated: every dotted name `Specie.A.B` in a covered file resolves to its
longest corpus-module prefix, import or not, so the closure can only grow. `import Specie` pulls
in the whole corpus. Modules named by strings built at run time are invisible to the scan.
If no corpus module is found, the tool prints no stamp.

usage: corpus_closure.py FILE...            print the closure stamp, or nothing
       corpus_closure.py --modules FILE...  print the closure's module paths
SPECIE_CORPUS_ROOT overrides the repository root.
"""
import hashlib
import os
import pathlib
import re
import sys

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


def main(argv):
    show = False
    if argv[:1] == ["--modules"]:
        show, argv = True, argv[1:]
    if any(arg.startswith("-") for arg in argv):
        sys.exit("usage: corpus_closure.py [--modules] FILE...")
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
