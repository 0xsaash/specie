#!/usr/bin/env python3
"""Compare the theorems the audit lanes claim against a committed, independent inventory.

Lanes derive their expected theorem list by running `kat_theorems.py` over the file they audit, so
deleting a theorem shrinks both sides of the comparison and the lane still passes. The inventory
in `ci/lean/required_theorems.txt` is separate and committed, so a removed result is reported.
Presence of a name does not mean the theorem is proved; the lanes' axiom audits establish that.

    python3 ci/lean/check_required_theorems.py            # compare the tree against the inventory
    python3 ci/lean/check_required_theorems.py --write    # regenerate it; review the diff
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
INV = os.path.join(ROOT, "ci/lean/required_theorems.txt")
KAT = os.path.join(ROOT, "ci/lean/kat_theorems.py")
LANE_DIRS = ["ci/lean", "ci"]


def audited_files():
    """List the Lean files under `formal/` named by any lane that runs `kat_theorems.py`."""
    out = set()
    for d in LANE_DIRS:
        p = os.path.join(ROOT, d)
        for name in sorted(os.listdir(p)):
            if not name.endswith(".sh"):
                continue
            f = os.path.join(p, name)
            try:
                s = open(f, encoding="utf-8", errors="replace").read()
            except OSError:
                continue
            if "kat_theorems.py" not in s:
                continue
            for m in re.findall(r"formal/[A-Za-z0-9_/]+\.lean", s):
                if os.path.isfile(os.path.join(ROOT, m)):
                    out.add(m)
    return sorted(out)


class ExtractorFailed(Exception):
    """The extractor could not be trusted for a file; this is a tool fault, not an empty theorem list."""


def derived(path):
    """Return the theorems `kat_theorems.py` finds in a file, or raise ExtractorFailed."""
    r = subprocess.run(["python3", "-I", KAT, os.path.join(ROOT, path)],
                       capture_output=True, text=True)
    err = " ".join((r.stderr or "<no stderr>").split())[:160]
    if r.returncode == 0:
        return sorted(x for x in r.stdout.split() if x.strip())
    # Exit code 4 means the file has no theorems; any other nonzero code is a tool fault,
    # not an empty list, and must not be read as every theorem being deleted.
    if r.returncode == 4:
        return []
    if r.returncode == 3:
        raise ExtractorFailed("%s: kat_theorems.py did not understand a construct (exit 3), so a "
                              "theorem may be missing from the inventory: %s" % (path, err))
    raise ExtractorFailed("%s: kat_theorems.py exited %d (crash): %s" % (path, r.returncode, err))


def read_inventory():
    rows = {}
    if not os.path.exists(INV):
        return None
    for line in open(INV, encoding="utf-8"):
        line = line.rstrip("\n")
        if not line or line.startswith("#"):
            continue
        f, _, n = line.partition("\t")
        rows.setdefault(f, []).append(n)
    return {k: sorted(v) for k, v in rows.items()}


def main():
    files = audited_files()
    live, broken = {}, []
    for f in files:
        try:
            live[f] = derived(f)
        except ExtractorFailed as e:
            broken.append(str(e))
    if broken:
        print("  EXTRACTOR %d file(s) the extractor could not be trusted on; a TOOL fault, "
              "not a deletion:"
              % len(broken))
        for b in broken[:6]:
            print("      %s" % b)
        return 1
    total = sum(len(v) for v in live.values())

    if len(files) < 60 or total < 1500:
        print("  REQUIRED  only %d file(s) / %d theorem(s) found; expected 60+ / 1500+. The lane scan "
              "or kat_theorems.py has gone blind." % (len(files), total))
        return 1

    if "--write" in sys.argv:
        with open(INV, "w", encoding="utf-8") as fh:
            fh.write("# THE RESULTS THE AUDIT LANES CLAIM, one `<file>\\t<theorem>` per line.\n"
                     "#\n"
                     "# Regenerate deliberately: python3 ci/lean/check_required_theorems.py --write\n"
                     "# A line disappearing here means a claimed result was REMOVED. The lanes cannot\n"
                     "# see that themselves -- they derive their expected list from the audited file, so a\n"
                     "# deletion shrinks both sides at once.\n"
                     "#\n"
                     "# Presence is not proof. The lanes' axiom audits establish that a result holds; this\n"
                     "# file answers only whether it is still there.\n\n")
            for f in files:
                for n in live[f]:
                    fh.write("%s\t%s\n" % (f, n))
        print("  WROTE    %s (%d theorems across %d files) -- review this diff"
              % (os.path.relpath(INV, ROOT), total, len(files)))
        return 0

    inv = read_inventory()
    if inv is None:
        print("  MISSING  %s; create it with --write" % os.path.relpath(INV, ROOT))
        return 1

    bad = 0
    gone, added, newfile = [], [], []
    for f in sorted(set(inv) | set(live)):
        want, got = set(inv.get(f, [])), set(live.get(f, []))
        if f not in live:
            newfile.append(f)
            bad = 1
            continue
        for n in sorted(want - got):
            gone.append((f, n))
        for n in sorted(got - want):
            added.append((f, n))
    if gone:
        bad = 1
        print("  REQUIRED  %d claimed result(s) are GONE from the tree:" % len(gone))
        for f, n in gone[:12]:
            print("      %s\t%s" % (f, n))
        if len(gone) > 12:
            print("      ... and %d more" % (len(gone) - 12))
        print("      A lane cannot catch this: its expected list comes from the same file.")
    if newfile:
        print("  REQUIRED  %d inventoried file(s) no longer audited by any lane:" % len(newfile))
        for f in newfile[:6]:
            print("      %s" % f)
    if added:
        print("  note     %d new result(s) not yet inventoried (not a failure):" % len(added))
        for f, n in added[:6]:
            print("      %s\t%s" % (f, n))
        print("      Record them with --write when they are meant to be claimed.")
    if not bad:
        print("  ok       all %d claimed result(s) across %d audited file(s) are present"
              % (sum(len(v) for v in inv.values()), len(inv)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
