#!/usr/bin/env python3
"""Check explicit spec diagnostic ordinals against the exported enum registries.

Compares the numbered RejectReason and BlockReject lists in the spec with the registries in
conformance/consensus_constants.json, and the reserved-diagnostics table with the items marked
reserved. Only plain numeric item labels are accepted; an unfamiliar list or table format fails
rather than silently skipping an entry.

Usage: check_reject_ordinals.py [--selftest]   (exit 0 = spec and export agree)
"""
import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
REGISTRIES = {
    "RejectReason": ("Per-transaction codes", "reject_reasons"),
    "BlockReject": ("Block codes", "block_rejects"),
}
ITEM = re.compile(
    r"\s*\[(\d+)\.\]"
    r"\s*\\texttt\{([A-Za-z][A-Za-z0-9]*)\}"
)
ROW = re.compile(
    r"\s*\\texttt\{(RejectReason|BlockReject)\}\s*/\s*(\d+)"
    r"\s*&\s*\\texttt\{([A-Za-z][A-Za-z0-9]*)\}\s*&"
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(source, constants):
    """Verify spec ordinals and reserved rows against the export; return (entries, reserved rows)."""
    source = re.sub(r"(?<!\\)%[^\n]*", "", source)
    exported, reserved = {}, set()
    total = 0
    for enum, (title, key) in REGISTRIES.items():
        entries = constants.get(key)
        require(isinstance(entries, list) and entries, f"{key}: missing export registry")
        expected = []
        for entry in entries:
            require(isinstance(entry, dict)
                    and type(entry.get("ordinal")) is int
                    and entry["ordinal"] >= 0
                    and isinstance(entry.get("name"), str), f"{key}: malformed export entry")
            expected.append((entry["ordinal"], entry["name"]))
        require(len({n for n, _ in expected}) == len(expected)
                and len({name for _, name in expected}) == len(expected),
                f"{key}: duplicate export ordinal or name")
        exported[enum] = dict(expected)

        heading = rf"\paragraph{{{title} (\texttt{{{enum}}}).}}"
        require(source.count(heading) == 1, f"{enum}: expected exactly one registry heading")
        match = re.search(re.escape(heading)
                          + r"\s*\\begin\{enumerate\}(?:\[[^\]\n]*\])?"
                          + r"(.*?)\\end\{enumerate\}", source, re.S)
        require(match is not None, f"{enum}: missing or malformed enumerate block")
        parts = re.split(r"\\item\b", match[1])
        require(not parts[0].strip(), f"{enum}: unexpected content before first item")
        actual = []
        for item in parts[1:]:
            parsed = ITEM.match(item)
            require(parsed is not None, f"{enum}: every item needs an explicit numeric label and name")
            ordinal, name = int(parsed[1]), parsed[2]
            require(ordinal not in {n for n, _ in actual}, f"{enum}: duplicate ordinal {ordinal}")
            require(name not in {s for _, s in actual}, f"{enum}: duplicate name {name}")
            actual.append((ordinal, name))
            if re.search(r"\breserved\b", item[parsed.end():]):
                reserved.add((enum, ordinal, name))
        require(actual == expected, f"{enum}: explicit (ordinal, name) pairs differ from {key}:"
                f"\n  spec: {actual}\n  export: {expected}")
        total += len(actual)

    marker = r"\label{tab:reserveddiagnostics}"
    require(source.count(marker) == 1, "reserved table: expected exactly one label")
    table = re.search(re.escape(marker) + r"\s*\\begin\{tabular\}(.*?)\\end\{tabular\}",
                      source, re.S)
    require(table is not None, "reserved table: missing or malformed tabular block")
    rows = set()
    for line in table[1].splitlines():
        if "&" not in line or line.strip().startswith(("Registry / ordinal &", "Separate diagnostic &")):
            continue
        parsed = ROW.match(line)
        require(parsed is not None, f"reserved table: unrecognized enum row: {line.strip()}")
        enum, ordinal, name = parsed[1], int(parsed[2]), parsed[3]
        row = (enum, ordinal, name)
        require(row not in rows, f"reserved table: duplicate row {row}")
        require(exported[enum].get(ordinal) == name,
                f"reserved table: {enum} ordinal {ordinal} does not name {name} in export")
        rows.add(row)
    require(rows == reserved, f"reserved table: rows differ from reserved enum items:"
            f"\n  missing: {sorted(reserved - rows)}\n  extra: {sorted(rows - reserved)}")
    return total, len(rows)


def selftest():
    """Apply mutations to a fixture and confirm each is rejected with the expected diagnostic."""
    constants = {
        "reject_reasons": [{"ordinal": 0, "name": "None"}, {"ordinal": 1, "name": "Retired"}],
        "block_rejects": [{"ordinal": 0, "name": "None"}, {"ordinal": 1, "name": "OldBlock"}],
    }
    source = r"""\paragraph{Per-transaction codes (\texttt{RejectReason}).}
\begin{enumerate}[nosep,leftmargin=2em]
\item[0.] \texttt{None}: success.
\item[1.] \texttt{Retired}: reserved.
\end{enumerate}
\paragraph{Block codes (\texttt{BlockReject}).}
\begin{enumerate}[nosep,leftmargin=2em]
\item[0.] \texttt{None}: success.
\item[1.] \texttt{OldBlock}: reserved.
\end{enumerate}
\label{tab:reserveddiagnostics}
\begin{tabular}{lll}
Registry / ordinal & Name & Reason \\
\texttt{RejectReason} / 1 & \texttt{Retired} & retired \\
\texttt{BlockReject} / 1 & \texttt{OldBlock} & retired \\
\end{tabular}
"""
    require(check(source, constants) == (4, 2), "selftest: valid fixture failed")
    mutations = [
        (r"\item[1.] \texttt{Retired}", r"\item[0.] \texttt{Retired}", "duplicate ordinal"),
        (r"\item[1.] \texttt{Retired}", r"\item \texttt{Retired}", "explicit numeric label"),
        (r"\item[1.] \texttt{Retired}", r"\item[2.] \texttt{Retired}", "pairs differ"),
        (r"\item[1.] \texttt{Retired}", r"\item[1.] \texttt{Other}", "pairs differ"),
        (r"\item[1.] \texttt{Retired}", r"\item[1.] \texttt{None}", "duplicate name"),
        (r"\item[1.] \texttt{Retired}: reserved.", "", "pairs differ"),
        (r"\item[1.] \texttt{Retired}", r"% \item[1.] \texttt{Retired}", "pairs differ"),
        (r"\item[1.] \texttt{OldBlock}", r"\item[2.] \texttt{OldBlock}", "pairs differ"),
        (r"\item[1.] \texttt{OldBlock}", r"\item[0.] \texttt{OldBlock}", "duplicate ordinal"),
        (r"\item[1.] \texttt{OldBlock}", r"\item[1.] \texttt{Other}", "pairs differ"),
        (r"\item[1.] \texttt{OldBlock}", r"\item[1] \texttt{OldBlock}", "explicit numeric label"),
        (r"\texttt{RejectReason} / 1", r"\texttt{RejectReason} / 0", "does not name"),
        (r"\texttt{Retired} & retired", r"\texttt{Other} & retired", "does not name"),
        (r"\texttt{RejectReason} / 1 & \texttt{Retired} & retired \\", "", "rows differ"),
    ]
    for old, new, diagnostic in mutations:
        require(source.count(old) == 1, f"selftest: mutation is not unique: {old}")
        try:
            check(source.replace(old, new, 1), constants)
        except ValueError as exc:
            require(diagnostic in str(exc), f"selftest: wrong failure for {old}: {exc}")
        else:
            raise ValueError(f"selftest: undetected mutation: {old} -> {new}")
    print(f"reject-ordinals selftest: {len(mutations) + 1}/{len(mutations) + 1} passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    try:
        if args.selftest:
            selftest()
        else:
            source = (ROOT / "docs/spec/specie-data-structures-spec.tex").read_text()
            constants = json.loads((ROOT / "conformance/consensus_constants.json").read_text())
            require(isinstance(constants, dict), "constants export must be a JSON object")
            count, reserved = check(source, constants)
            print(f"reject ordinals: {count} explicit entries and {reserved} reserved enum rows match export")
    except (OSError, ValueError) as exc:
        print(f"REJECT-ORDINALS FAILED: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
