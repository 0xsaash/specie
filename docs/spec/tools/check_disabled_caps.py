#!/usr/bin/env python3
"""Check that the two launch-disabled bridge caps stay disabled.

absent from the parameter table; the structural rule that a block holds at most `MAX_BRIDGE_PROOFS`
bridge operations replaces it. The Lean model omits the epoch cap, which is sound only while that
cap is inert.
cap, which is sound only while that cap is inert.

Fails if `RELEASE_EPOCH_CAP` stops saying UNLIMITED, if the per-block cap row or name reappears, or
if the structural rule or its `MAX_BRIDGE_PROOFS` pin disappears from the spec. It is a naming
and format heuristic, not a proof of absence: it misses renamed caps, definitions split across
lines, and comparisons with the name on the right.

Usage:  docs/spec/tools/check_disabled_caps.py        exit 0 = both caps still disabled
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPEC = ROOT / 'docs' / 'spec' / 'specie-data-structures-spec.tex'

EPOCH_CAP = ('RELEASE_EPOCH_CAP', r'RELEASE\\_EPOCH\\_CAP')
RETIRED_BLOCK_CAP = ('MAX_BRIDGE_IN_PER_BLOCK',
                     r'MAX\\_BRIDGE\\_(?:\\allowbreak\s*)?IN\\_PER\\_(?:\\allowbreak\s*)?BLOCK')

CODE_GLOBS = (
    'prover/validity/src/**/*.rs',
    'prover/fold/specie-fold/src/**/*.rs',
    'node/consensus/*.hpp',
    'node/consensus/*.cpp',
    'node/src/**/*.cpp',
    'node/src/**/*.hpp',
    'node/src/**/*.h',
    'formal/Specie/**/*.lean',
)


def strip_mentions(path: pathlib.Path, line: str) -> str:
    """Drop comments and string literals from a source line before name matching."""
    if path.suffix in ('.rs', '.cpp', '.hpp', '.h'):
        line = line.split('//')[0]
    elif path.suffix == '.lean':
        line = line.split('--')[0]
    return re.sub(r'"[^"]*"', '""', line)


def main() -> int:
    bad = 0
    spec = SPEC.read_text().splitlines()

    name, pat = EPOCH_CAP
    rows = [l for l in spec if re.search(pat, l) and '&' in l]
    if len(rows) != 1 or 'UNLIMITED' not in rows[0]:
        print(f'  ACTIVATED  expected one UNLIMITED parameter-table row for {name}')
        bad += 1
    else:
        print(f'  ok       {name}: its parameter row says UNLIMITED')

    name, pat = RETIRED_BLOCK_CAP
    rows = [l for l in spec if re.search(pat, l) and '&' in l]
    structural = any(r'at most $\texttt{MAX\_BRIDGE\_PROOFS}=\valMAXBRIDGEPROOFS$ bridge operations' in l for l in spec)
    exported = any(r'n_{\mathrm{v2}}+n_{\mathrm{v3}}+n_{\mathrm{rel}}\le\texttt{MAX\_BRIDGE\_PROOFS}' in l for l in spec)
    if rows:
        print(f'  REINTRODUCED  retired parameter-table row for {name}')
        bad += 1
    elif not structural or not exported:
        print('  MISSING  replacement structural bridge cap or MAX_BRIDGE_PROOFS pin')
        bad += 1
    else:
        print(f'  ok       {name}: retired; structural MAX_BRIDGE_PROOFS rule present')

    for name in (EPOCH_CAP[0], RETIRED_BLOCK_CAP[0]):
        hits = []
        for g in CODE_GLOBS:
            for path in ROOT.glob(g):
                rel_parts = path.relative_to(ROOT).parts
                if 'worktrees' in rel_parts or any(x.startswith('.') for x in rel_parts[:-1]):
                    continue
                for n, line in enumerate(path.read_text(errors='replace').splitlines(), 1):
                    if name not in line:
                        continue
                    code = strip_mentions(path, line)
                    if re.search(rf'(?:const|static|def|abbrev|let|pub)\s+{name}\b', code) \
                            or re.search(rf'\b{name}\b\s*(?::[^=]*)?=', code) \
                            or re.search(rf'\b{name}\b\s*[<>]=?', code):
                        hits.append(f'{path.relative_to(ROOT)}:{n}: {code.strip()[:90]}')
        if hits:
            print(f'  ENFORCED  {name} now has a definition, assignment or comparison in CODE:')
            for h in hits[:6]:
                print(f'             {h}')
            print('             If a cap is being activated, schedule the model obligations first.')
            bad += 1
        else:
            print(f'  ok       {name}: no NAMED definition/assignment/comparison matched in the code trees')

    if bad:
        print(f'DISABLED-CAPS CHECK FAILED ({bad} finding(s))')
        return 1
    print('  no activating edit DETECTED at the two watched sites (a heuristic, not a proof of absence;')
    print('  the absence of enforcement rests on the source review, not on this check)')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
