#!/usr/bin/env python3
"""Name the declaration containing a given line of a Lean file.

Used by formal/kat/mutate_payload.sh's compile-rejection control: a mutation that is supposed to break a
specific proof must be shown to break THAT proof, not merely to make the module fail somehow. Without
this, an unrelated elaboration error — or a stale toolchain — would read as success.

    usage: attrib_error.py <file> <lineno>     -> prints the declaration name, or UNATTRIBUTED

Scans backwards from the line for the nearest declaration header at column 0. Deliberately simple: it is
a diagnostic attributor, not a parser, and it prints UNATTRIBUTED rather than guessing.
"""
import re
import sys

KINDS = r"(?:theorem|lemma|def|abbrev|instance|structure|noncomputable def|example)"
HEADER = re.compile(rf"^{KINDS}\s+([A-Za-z_][^\s({{\[:]*)")


def main() -> int:
    if len(sys.argv) != 3:
        print("UNATTRIBUTED")
        return 2
    path, lineno = sys.argv[1], int(sys.argv[2])
    try:
        lines = open(path, encoding="utf-8").read().splitlines()
    except OSError:
        print("UNATTRIBUTED")
        return 2
    if not (1 <= lineno <= len(lines)):
        print("UNATTRIBUTED")
        return 2
    for i in range(lineno - 1, -1, -1):
        m = HEADER.match(lines[i])
        if m:
            print(m.group(1))
            return 0
    print("UNATTRIBUTED")
    return 1


if __name__ == "__main__":
    sys.exit(main())
