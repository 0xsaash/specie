#!/usr/bin/env python3
"""Check handwritten gate lists against the gate regions extracted from the circuit.

Every gate a list names must exist in its region. Lists declared in WHOLE_REGION must cover
their entire region; other lists may be deliberate partitions. Region gate sets are unioned
across all Lean files that declare the namespace. Also checks that every handwritten membership
simp over an auto-generated lift names all of that lift's chunks.

Usage: check_gate_lists.py [--selftest]   (exit 1 if any problem is found)
"""

import collections
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
FORMAL = os.path.join(ROOT, 'formal', 'Specie')

WHOLE_REGION = {
    'acbBindGates': ('AcbBind', frozenset()),
    'emissionGates': ('Emission', frozenset()),
}


def gnum(g):
    """Return the numeric index of a gate name `gcN` (positional) or `ogcN` (alias)."""
    return int(g[3:] if g.startswith('ogc') else g[2:])


def kind(g):
    """Return 'alias' for an identity-pinned `ogcN` gate and 'pos' for a positional `gcN` gate."""
    return 'alias' if g.startswith('ogc') else 'pos'


def regions():
    """Map each namespace tail to (gate names, files), unioned over all files declaring it."""
    gates = collections.defaultdict(set)
    files = collections.defaultdict(list)
    for fn in sorted(os.path.relpath(os.path.join(dp, f), FORMAL) for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')):
        if not (os.path.basename(fn).startswith('Extracted') and fn.endswith('.lean')):
            continue
        src = open(os.path.join(FORMAL, fn)).read()
        found = set(re.findall(r'^def (o?gc\d+) ', src, re.M))
        if not found:
            continue
        for ns in re.findall(r'namespace (Specie\.Extracted\.[\w.]+)', src):
            gates[ns.split('.')[-1]] |= found
            files[ns.split('.')[-1]].append(fn)
    return gates, files


def gate_lists():
    """Find every handwritten `def <name> : List Gate := [...]` as (file, name, {ns: gates})."""
    out = []
    for fn in sorted(os.path.relpath(os.path.join(dp, f), FORMAL) for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')):
        if not fn.endswith('.lean'):
            continue
        src = open(os.path.join(FORMAL, fn)).read()
        if src.startswith('-- AUTO-GENERATED'):
            continue
        for m in re.finditer(r'^def (\w+) : List Gate := \[(.*?)\]', src, re.M | re.S):
            named = collections.defaultdict(set)
            for ns, g in re.findall(r'(\w+)\.(o?gc\d+)\b', m.group(2)):
                named[ns].add(g)
            if named:
                out.append((fn, m.group(1), named))
    return out



def chunk_sets():
    """Check each handwritten lift `simp` names all of that lift's chunks; return (bad, lifts)."""
    chunks = {}
    for fn in sorted(os.path.relpath(os.path.join(dp, f), FORMAL) for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')):
        if not (os.path.basename(fn).startswith('Lift') and fn.endswith('.lean')):
            continue
        src = open(os.path.join(FORMAL, fn)).read()
        if not src.startswith('-- AUTO-GENERATED'):
            continue
        ns = re.search(r'namespace (Specie\.\w+)', src)
        got = sorted(int(m.group(1)) for m in re.finditer(r'^def gates(\d+) ', src, re.M))
        if ns and got:
            chunks[ns.group(1)] = got
    bad = 0
    for fn in sorted(os.path.relpath(os.path.join(dp, f), FORMAL) for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')):
        if not fn.endswith('.lean'):
            continue
        src = open(os.path.join(FORMAL, fn)).read()
        if src.startswith('-- AUTO-GENERATED'):
            continue
        for ns, want in chunks.items():
            pat = re.compile(r'simp \[' + re.escape(ns) + r'\.gates((?:,\s*' + re.escape(ns) + r'\.gates\d+)+)\]')
            seen = set()
            for m in pat.finditer(src):
                named = tuple(sorted(int(x) for x in re.findall(r'gates(\d+)', m.group(1))))
                if named != tuple(want) and named not in seen:
                    seen.add(named)
                    print(f'  {fn}: a membership simp over {ns} names chunks {list(named)} but the lift has '
                          f'{want} — anything in the missing chunks cannot be reduced')
                    bad += 1
    return bad, len(chunks)

def main():
    have, files = regions()
    lists = gate_lists()
    bad = 0
    for fn, name, named in lists:
        for ns, gs in sorted(named.items()):
            if ns not in have:
                continue
            missing = sorted(gs - have[ns], key=gnum)
            if missing:
                print(f'  {fn}:{name} over {ns} names {len(missing)} gate(s) that DO NOT EXIST '
                      f'({len(have[ns])} in {files[ns]}): {missing[:10]}')
                print(f'      the region was re-extracted and shrank, or the names are positional and moved.')
                bad += 1
            if name in WHOLE_REGION:
                want_ns, exempt = WHOLE_REGION[name]
                if ns != want_ns:
                    continue
                kinds = {kind(g) for g in gs}
                if len(kinds) > 1:
                    print(f'  {fn}:{name} over {ns} MIXES positional and alias spellings '
                          f'{sorted(kinds)} — whole-region coverage cannot be attributed; pick one.')
                    bad += 1
                    continue
                # Pop once, outside any comprehension: inside one it would re-run per element and empty the set.
                only = kinds.pop()
                pool = {g for g in have[ns] if kind(g) == only}
                uncovered = sorted(pool - gs - exempt, key=gnum)
                if uncovered:
                    print(f'  {fn}:{name} is DECLARED whole-region over {ns} but does not cover '
                          f'{len(uncovered)} gate(s): {uncovered[:10]}')
                    print(f'      a `SatAll` over it claims less than it appears to, and no proof breaks.')
                    bad += 1
    declared = {n for n, _ in ((k, v) for k, v in WHOLE_REGION.items())}
    seen = {name for _, name, _ in lists}
    for name in sorted(declared - seen):
        print(f'  `{name}` is declared whole-region but is not a gate list any more — re-point or retire '
              f'the declaration rather than leaving it describing something that moved.')
        bad += 1
    cbad, nlifts = chunk_sets()
    bad += cbad
    print(f'gate lists: {len(lists)} list(s) over {len(have)} region(s), '
          f'{len(WHOLE_REGION)} declared whole-region, {nlifts} chunked lift(s), {bad} problem(s)')
    return 1 if bad else 0


def _selftest():
    have, files = regions()
    assert have, 'no regions parsed — the union step is broken'
    for ns in ('AcbBind', 'Emission', 'Amount', 'Sig'):
        assert have.get(ns), (f'{ns} parsed EMPTY — this is the bug that made a first version report 18 '
                              f'false positives (a *Proof module reopens the namespace with no gate defs)')
    lists = gate_lists()
    assert lists, 'no gate lists parsed'
    ns, gs = 'Emission', have['Emission']
    assert f'gc{max(gnum(g) for g in gs) + 1}' not in gs, 'control gate must be absent'
    parts = [n for _, n, _ in lists if n.startswith('ap') or n.startswith('m') or n == 'occupancyGates']
    assert parts, 'expected the AuthPath / BatchMsg / Occupancy partitions among the lists'
    for p in parts:
        assert p not in WHOLE_REGION, f'{p} is a partition and must not be declared whole-region'
    print(f'gate-list control OK: {len(have)} region(s) parsed with gates (none emptied by a *Proof module '
          f'reopening its namespace), {len(parts)} partition(s) correctly undeclared')


if __name__ == '__main__':
    if '--selftest' in sys.argv:
        _selftest(); sys.exit(0)
    sys.exit(main())
