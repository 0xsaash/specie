#!/usr/bin/env python3
"""The axiom boundary: what the Lean corpus assumes rather than proves, pinned.

Two checks.
(1) Aeneas external axioms. formal/wire/** is the one tree that legitimately declares `axiom`
    (an untranslated Rust function or opaque foreign type), and it is outside the source scan. Its
    axiom inventory is pinned in ci/lean/external_axioms.pin; any addition, removal or rename fails.
(2) The trusted set (`ALLOWED_SET`) repeated in every refchain validator must be identical.

Usage: python3 ci/lean/check_axiom_boundary.py [--write-pin]
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strip_comments_scan import strip as strip_comments

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PIN = os.path.join(ROOT, "ci/lean/external_axioms.pin")
TREE = os.path.join(ROOT, "formal/wire")
MODS = r"(?:@\[[^\]]*\]\s*|private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+|scoped\s+|local\s+)*"
IDENT = r"(«[^»]+»|[^\s:({\[]+)"
AXIOM = re.compile(r"^\s*" + MODS + r"axiom\s+" + IDENT)
AXIOM_BARE = re.compile(r"^\s*" + MODS + r"axiom\s*$")
AXIOM_KEYWORD = re.compile(r"^\s*" + MODS + r"axiom\b")
ALLOWED = re.compile(r"ALLOWED_SET=(.+)$")


def inventory():
    out = {}
    for d, _, fs in os.walk(TREE):
        for f in sorted(fs):
            if not f.endswith(".lean"):
                continue
            p = os.path.join(d, f)
            names = []
            prev_bare = False
            src = strip_comments(open(p, encoding="utf-8", errors="replace").read())
            for line in src.split("\n"):
                if prev_bare:
                    nm = re.match(r"\s*([A-Za-z0-9_.']+)", line)
                    names.append(nm.group(1) if nm else "<unnamed>")
                    prev_bare = False
                    continue
                m = AXIOM.match(line)
                if m:
                    names.append(m.group(1))
                elif AXIOM_BARE.match(line):
                    prev_bare = True
                elif AXIOM_KEYWORD.match(line):
                    names.append("<UNPARSEABLE: %s>" % " ".join(line.split())[:60])
            if names:
                out[os.path.relpath(p, ROOT)] = sorted(names)
    return out


def render(inv):
    L = ["# Aeneas external axioms: the pinned axiom boundary of formal/wire/**.",
         "# Regenerate deliberately with: python3 ci/lean/check_axiom_boundary.py --write-pin",
         "# A diff here means the corpus assumes something new about Rust. That is allowed; it is not",
         "# allowed to happen unnoticed.", ""]
    for p in sorted(inv):
        for n in inv[p]:
            L.append(f"{p}\t{n}")
    return "\n".join(L) + "\n"


def parse_pin():
    if not os.path.exists(PIN):
        return None
    inv = {}
    for line in open(PIN, encoding="utf-8"):
        line = line.rstrip("\n")
        if not line or line.startswith("#"):
            continue
        p, n = line.split("\t", 1)
        inv.setdefault(p, []).append(n)
    return {k: sorted(v) for k, v in inv.items()}


def check_allowed_sets():
    seen = {}
    for d, _, fs in os.walk(os.path.join(ROOT, "ci")):
        for f in sorted(fs):
            if not (f.endswith(".sh") or f.endswith(".py")):
                continue
            p = os.path.join(d, f)
            if os.path.abspath(p) == os.path.abspath(__file__):
                continue
            for line in open(p, encoding="utf-8", errors="replace"):
                m = ALLOWED.search(line)
                if m:
                    val = m.group(1).strip().strip("'\"")
                    seen.setdefault(val, []).append(os.path.relpath(p, ROOT))
    return seen


def main():
    write = "--write-pin" in sys.argv
    inv = inventory()
    n_ax = sum(len(v) for v in inv.values())
    print(f"  axioms   formal/wire/**: {n_ax} axioms in {len(inv)} files")

    if write:
        open(PIN, "w", encoding="utf-8").write(render(inv))
        print(f"  WROTE    {os.path.relpath(PIN, ROOT)} ({n_ax} axioms) -- review this diff")
        return 0

    bad = 0
    pin = parse_pin()
    if pin is None:
        print(f"  MISSING  {os.path.relpath(PIN, ROOT)} does not exist; create it with --write-pin")
        bad = 1
    else:
        live = {(p, n) for p, ns in inv.items() for n in ns}
        want = {(p, n) for p, ns in pin.items() for n in ns}
        added, gone = sorted(live - want), sorted(want - live)
        if added or gone:
            bad = 1
            print("  AXIOMS   the external axiom boundary CHANGED -- the corpus assumes a different set:")
            for p, n in added:
                print(f"      + {p}\t{n}   (NEW assumption about Rust)")
            for p, n in gone:
                print(f"      - {p}\t{n}   (gone: a proof may now depend on nothing, or the file moved)")
            print("      If intended: python3 ci/lean/check_axiom_boundary.py --write-pin, and say why.")
        else:
            print(f"  ok       external axiom boundary matches the pin ({n_ax} axioms)")

    seen = check_allowed_sets()
    if len(seen) > 1:
        bad = 1
        print(f"  TRUSTED  lanes DISAGREE on the trusted axiom set ({len(seen)} distinct):")
        for val, files in sorted(seen.items(), key=lambda kv: -len(kv[1])):
            print(f"      {val!r}  in {len(files)} file(s): {', '.join(files[:4])}")
    elif len(seen) == 1:
        val, files = next(iter(seen.items()))
        print(f"  ok       all {len(files)} lanes trust the same set: {val!r}")
    else:
        bad = 1
        print("  TRUSTED  no ALLOWED_SET found in ci/ -- this check has lost its target")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
