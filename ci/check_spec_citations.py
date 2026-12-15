#!/usr/bin/env python3
"""Checks that spec citations in the code and the spec's rules agree in both directions.
A citation of the form `rule:x`, `def:x` or `sec:x` (kind:label) in the code must name a real
`\\label{...}` in the spec, and every consensus rule the spec states must be cited from the
source tree and from a test. The form kind:label is character-identical to the spec's own
`\ref{}`, so the check is a plain set comparison with no normalisation. The older prose form
(`Rule x`, `Def. x`) is rejected because it is ambiguous.
The companion check_spec_refs.sh checks the other direction: that files the spec cites exist.

    python3 ci/check_spec_citations.py
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC = os.path.join(ROOT, "docs/spec/specie-data-structures-spec.tex")
TREES = ["node/", "prover/", "formal/", "ci/"]
SRC_TREES  = ["node/src/", "node/consensus/", "prover/validity/src/",
              "prover/fold/specie-fold/src/", "formal/Specie/"]
TEST_TREES = ["node/test/", "prover/validity/tests/", "prover/fold/specie-fold/tests/", "formal/kat/"]
SELF = os.path.relpath(os.path.abspath(__file__), ROOT)
# spec: rule:coinbase, rule:coinbase-typo, rule:coinbaseTypo, rule:coinbase_typo
CITE = re.compile(r"\b(rule|def|sec|ch|tab|app):([A-Za-z0-9_-]+)")

# spec: rule:mmr
RETIRED = {"mmr": "FlyClient header MMR, removed with ComputeHeaderMmrRoot"}

# spec: rule:futuretime
UNCITED_BASELINE = set()

UNTARGETED = {"Rule where": "Lean syntax (`inductive Rule where`), not a citation"}   # spec: def:mintcommit
                  # spec: def:wots


def spec_labels():
    """Return the spec's labels, the set of its rule labels, and the spec text."""
    s = open(SPEC, encoding="utf-8", errors="replace").read()
    labels = {(k, n) for k, n in re.findall(r"\\label\{([a-z]+):([^}]+)\}", s)}
    rules = {n for k, n in labels if k == "rule"}
    return labels, rules, s


def cited():
    """Count kind:label citations across the searched source trees."""
    out = subprocess.run(["grep", "-rhoE", "-I", "--exclude-dir=__pycache__", "--exclude-dir=.lake", "--exclude-dir=target", "--exclude-dir=node_modules", "--exclude=" + os.path.basename(SELF),
                          CITE.pattern] + TREES, cwd=ROOT, capture_output=True, text=True).stdout
    seen = {}
    for line in out.splitlines():
        m = CITE.search(line)
        if m:
            seen[(m.group(1), m.group(2))] = seen.get((m.group(1), m.group(2)), 0) + 1
    return seen


def old_form():
    """Find prose-form citations (`Rule x`, `Def. x`), which are not allowed."""
    out = subprocess.run(["grep", "-rnoE", "-I", "--exclude-dir=__pycache__", "--exclude-dir=.lake", "--exclude-dir=target", "--exclude-dir=node_modules", "--exclude=" + os.path.basename(SELF),
                          r"\b(Rule|Def\.)~? [a-z][a-z0-9_]*"] + TREES,
                         cwd=ROOT, capture_output=True, text=True).stdout
    hits = {}
    for line in out.splitlines():
        path, _, rest = line.partition(":")
        _, _, frag = rest.partition(":")
        phrase = " ".join(frag.split())
        hits.setdefault(phrase, []).append(path)
    return hits


def main():
    """Run all citation checks, print the result of each, and return the exit status."""
    labels, rules, s = spec_labels()
    use = cited()
    bad = 0

    total = sum(use.values())
    if total < 400:
        print("  CITATIONS only %d citation(s) found; expected 400+. The pattern has gone blind, or "
              "the convention changed." % total)
        return 1
    print("  ok       %d spec citation(s) in %d distinct label(s)" % (total, len(use)))

    unresolved = [(k, n, c) for (k, n), c in use.items()
                  if (k, n) not in labels and not (k == "rule" and n in RETIRED)]
    if unresolved:
        bad = 1
        print("  CITATIONS %d citation(s) name no \\label in the spec:" % len(unresolved))
        for k, n, c in sorted(unresolved, key=lambda x: -x[2]):
            print("      %s:%s  (%d site(s))" % (k, n, c))
    else:
        print("  ok       every citation resolves to a spec \\label")

    uncited = set(rules - {n for k, n in use if k == "rule"})
    grew = sorted(uncited - UNCITED_BASELINE)
    shrank = sorted(UNCITED_BASELINE - uncited)
    if grew:
        bad = 1
        print("  RULES    %d consensus rule(s) newly uncited by the tree:" % len(grew))
        for n in grew:
            print("      rule:%s   (unenforced, or enforced by code that does not say so)" % n)
    if shrank:
        bad = 1
        print("  RULES    %d rule(s) are now cited; drop them from UNCITED_BASELINE:" % len(shrank))
        for n in shrank:
            print("      rule:%s" % n)
    if not grew and not shrank:
        print("  ok       %d of %d consensus rules cited; the %d uncited match the pinned baseline"
              % (len(rules) - len(uncited), len(rules), len(uncited)))

    def rules_cited_in(trees):
        out = subprocess.run(["grep", "-rhoE", "-I", "--exclude-dir=__pycache__", "--exclude-dir=.lake", "--exclude-dir=target", "--exclude-dir=node_modules", "--exclude=" + os.path.basename(SELF),
                              r"\brule:[a-z0-9]+"] + trees,
                             cwd=ROOT, capture_output=True, text=True).stdout
        return {l.split(":")[1] for l in out.splitlines() if ":" in l}
    in_src, in_test = rules_cited_in(SRC_TREES), rules_cited_in(TEST_TREES)
    for half, got in (("enforcing code", in_src), ("discriminating test", in_test)):
        gap = sorted(rules - got)
        if gap:
            bad = 1
            print("  MAP      %d rule(s) with no %s cited:" % (len(gap), half))
            for n in gap:
                print("      rule:%s" % n)
        else:
            print("  ok       all %d rules have a %s cited" % (len(rules), half))

    hits = old_form()
    new = {p: f for p, f in hits.items() if p not in UNTARGETED}
    if new:
        bad = 1
        print("  FORM     %d prose-form citation(s) reintroduced; use kind:label:" % len(new))
        for p, f in sorted(new.items())[:10]:
            print("      %-40s %s" % (p[:40], f[0]))
    else:
        print("  ok       no prose-form citation outside the %d recorded untargeted one(s)"
              % len(UNTARGETED))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
