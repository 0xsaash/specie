#!/usr/bin/env python3
"""Compare a wire-attestation log's axiom report against the pin.

`verify_repo_state.sh` runs `#print axioms` on every name in `expected_theorems.txt` and emits each
result as an `AXIOMS ...` line. This compares those against
`formal/wire/integration/expected_axioms.txt`.

The axiom set is pinned per theorem rather than forbidden: Aeneas models an untranslated Rust
function as an `axiom`, and some are legitimately assumed. Any difference must be reviewed, since
growth (a proof newly depending on `parse_tx`, say) widens what the attestation rests on.

    python3 ci/lean/check_wire_axioms.py <log> [--write-pin]
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DEFAULT_PIN = "formal/wire/integration/expected_axioms.txt"


def pin_path(argv):
    """Resolve the pin file from `--pin <file>`, `--beside <dir>`, or the default location."""
    for i, a in enumerate(argv):
        if a == "--pin" and i + 1 < len(argv):
            return argv[i + 1]
        if a == "--beside" and i + 1 < len(argv):
            return os.path.join(argv[i + 1], "expected_axioms.txt")
    return os.path.join(ROOT, DEFAULT_PIN)


PIN = os.path.join(ROOT, DEFAULT_PIN)
WITH = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
WITHOUT = re.compile(r"'([^']+)' does not depend on any axioms")
STD = ("propext", "Classical.choice", "Quot.sound")


def from_log(path):
    """Parse a log into a map from theorem name to its sorted axiom list."""
    txt = open(path, encoding="utf-8", errors="replace").read()
    rows = {n: ", ".join(sorted(" ".join(a.split()).split(", "))) for n, a in WITH.findall(txt)}
    for n in WITHOUT.findall(txt):
        rows[n] = ""
    return rows


def from_pin(pin=None):
    """Read the pinned theorem-to-axioms map; empty if the pin file is missing."""
    pin = pin or PIN
    rows = {}
    if not os.path.exists(pin):
        return rows
    for line in open(pin, encoding="utf-8"):
        line = line.rstrip("\n")
        if not line or line.startswith("#"):
            continue
        n, _, ax = line.partition("\t")
        rows[n] = ax
    return rows


def beyond(ax):
    """List the axioms in a set that are not the standard Lean axioms."""
    return [a for a in ax.split(", ") if a and a not in STD]


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if not args:
        print("usage: check_wire_axioms.py <log> [--write-pin]")
        return 2
    pin_file = pin_path(sys.argv)
    live = from_log(args[0])
    if not live:
        print(f"  AXIOMS   no 'AXIOMS' report in {args[0]} -- the run printed no axiom sets, so this")
        print("           check has nothing to compare and must not pass by not looking")
        return 1
    if "--write-pin" in sys.argv:
        hdr = [l for l in open(pin_file, encoding="utf-8")] if os.path.exists(pin_file) else []
        hdr = [l for l in hdr if l.startswith("#") or not l.strip()]
        with open(pin_file, "w", encoding="utf-8") as f:
            f.writelines(hdr)
            for n in sorted(live):
                f.write(f"{n}\t{live[n]}\n")
        print(f"  WROTE    {os.path.relpath(pin_file, ROOT)} ({len(live)} theorems) -- review this diff")
        return 0

    pin = from_pin(pin_file)
    if not pin:
        print(f"  MISSING  {os.path.relpath(pin_file, ROOT)}; create it with --write-pin")
        return 1

    bad = 0
    for n in sorted(set(live) | set(pin)):
        if n not in pin:
            print(f"  AXIOMS   {n}: CLAIMED but not pinned -- add it with its axiom set")
            bad = 1
        elif n not in live:
            print(f"  AXIOMS   {n}: pinned but ABSENT from this run's report")
            bad = 1
        elif live[n] != pin[n]:
            bad = 1
            gained = sorted(set(beyond(live[n])) - set(beyond(pin[n])))
            lost = sorted(set(beyond(pin[n])) - set(beyond(live[n])))
            print(f"  AXIOMS   {n}: the axiom set CHANGED")
            for a in gained:
                print(f"      + {a}   (now assumed, and not by any premise unless one names it)")
            for a in lost:
                print(f"      - {a}")
            if not gained and not lost:
                print(f"      standard-axiom set changed: {pin[n]!r} -> {live[n]!r}")
    if bad:
        print("      If intended: python3 ci/lean/check_wire_axioms.py <log> --write-pin, and say why.")
        return 1

    tiers = {}
    for n, ax in live.items():
        tiers.setdefault(tuple(beyond(ax)), []).append(n)
    top = max(tiers, key=lambda k: len(k)) if tiers else ()
    print(f"  ok       wire axiom sets match the pin ({len(live)} theorems, {len(tiers)} tiers)")
    print(f"           widest tier: {len(tiers[top])} theorem(s) assuming {len(top)} Rust symbol(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
