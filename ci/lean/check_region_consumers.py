#!/usr/bin/env python3
"""Inventory the consumers of extracted AIR gates and require identity-pinned references.

Extracted gates are numbered (`gcN`), so a handwritten proof that names one by position breaks
silently when the gates are renumbered. This script scans the Lean sources for qualified and
unqualified (namespace-scoped) gate references, compares handwritten positional references with
the DECLARED ledger, and flags regions that still lack identity pins.

Usage: check_region_consumers.py [--selftest | --inventory]
"""

import collections
import glob
import json
import os
import pathlib
import re
import sys

ROOT = pathlib.Path(os.path.join(os.path.dirname(__file__), '..', '..')).resolve()
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strip_comments_scan import strip as strip_comments   # noqa: E402

REF = re.compile(r'Specie\.Extracted\.(?:(\w+)\.)?(gc\d+|o(?:gc\d+|id_\w+))')
NS_DECL = re.compile(r'^namespace Specie\.Extracted(?:\.(\w+))?\s*$', re.M)
OPEN_LINE = re.compile(r'^open\b([^\n]*)', re.M)
OPEN_NS = re.compile(r'\bSpecie\.Extracted(?:\.(\w+))?\b')
BARE = re.compile(r'\bgc\d+\b')
DEFINES_GATES = re.compile(r'^def gc\d+ ', re.M)
ROOT_REGION = '(root)'

DECLARED = {
}

UNPINNED_REGIONS: set[str] = set()


def region_modules(region):
    """Return the Extracted modules that declare the region's namespace."""
    pat = (r'^namespace Specie\.Extracted\s*$' if region == ROOT_REGION
           else r'^namespace Specie\.Extracted\.' + re.escape(region) + r'\s*$')
    want = re.compile(pat, re.M)
    return [p for p in sorted((ROOT / 'formal' / 'Specie').glob('**/Extracted*.lean'))
            if want.search(p.read_text())]


def region_has_pins(region):
    """Tell whether any module of the region defines identity pins; None if the region is not found."""
    mods = region_modules(region)
    if not mods:
        return None
    pin = re.compile(r'^def o(?:gc\d+|id_\w+) ', re.M)
    return any(pin.search(m.read_text()) for m in mods)


def _bare_scope(code):
    """Return every extracted region an unqualified `gcN` in this file could refer to."""
    scope = {m or ROOT_REGION for m in NS_DECL.findall(code)}
    for line in OPEN_LINE.findall(code):
        for m in OPEN_NS.findall(line):
            scope.add(m or ROOT_REGION)
    return scope


def survey(files=None):
    """Count positional gate references per file and region, split into generated and handwritten."""
    out = {'GENERATED': collections.defaultdict(dict), 'HANDWRITTEN': collections.defaultdict(dict),
           'FILES': 0, 'PINNED': 0, 'UNRESOLVED': []}
    if files is None:
        files = sorted(ROOT.glob('formal/**/*.lean')) + sorted(ROOT.glob('ci/lean/*.lean'))
    for p in files:
        raw = p.read_text()
        src = strip_comments(raw)
        if raw.lstrip().startswith('-- AUTO-GENERATED') or DEFINES_GATES.search(src):
            continue
        hits = REF.findall(src)
        scopes = _bare_scope(src)
        bare_names = (set(BARE.findall(src)) - {n for _, n in hits}) if scopes else set()
        if bare_names and len(scopes) != 1:
            out['UNRESOLVED'].append((os.path.relpath(p, ROOT), sorted(scopes), len(bare_names)))
            bare_names = set()
        bare_region = next(iter(scopes)) if len(scopes) == 1 else None
        if not hits and not bare_names:
            continue
        out['FILES'] += 1
        out['PINNED'] += sum(1 for _, n in hits if not n.startswith('gc'))
        cls = 'GENERATED' if raw.lstrip().startswith('-- AUTO-GENERATED') else 'HANDWRITTEN'
        byreg = collections.defaultdict(set)
        for region, name in hits:
            byreg[region or ROOT_REGION].add(name)
        for name in bare_names:
            byreg[bare_region].add(name)
        rel = os.path.relpath(p, ROOT)
        for region, names in byreg.items():
            n = len([x for x in names if x.startswith('gc')])
            if n:
                out[cls][rel][region] = n
    return out


def inventory():
    """Print, per unpinned region, its positional reference count, consumers and field lift status."""
    MAP = json.load(open(ROOT / 'ci/lean/gate_identity_regions.json'))
    mapped_ns = {v['ns'] for v in MAP.values()}
    found = survey()
    hand, gen = found['HANDWRITTEN'], found['GENERATED']
    lift_for = collections.defaultdict(list)
    for p in sorted((ROOT / 'formal' / 'Specie').glob('Lift*.lean')):
        for region, _ in REF.findall(p.read_text()):
            region = region or ROOT_REGION
            if p.name not in lift_for[region]:
                lift_for[region].append(p.name)
    print('region'.ljust(12), 'hand'.rjust(5), 'files'.rjust(6), '  in-table  lift  modules')
    rows = []
    for region in sorted(UNPINNED_REGIONS):
        nhand = sum(v.get(region, 0) for v in hand.values())
        files = sorted(f for f, v in hand.items() if region in v)
        mods = [m.name for m in region_modules(region)]
        lifts = lift_for.get(region, [])
        ns = 'Specie.Extracted' if region == ROOT_REGION else f'Specie.Extracted.{region}'
        rows.append((nhand, region, files, mods, lifts, ns in mapped_ns))
    for nhand, region, files, mods, lifts, in_table in sorted(rows):
        print(f'  {region:<12} {nhand:>5} {len(files):>6}   '
              f'{"yes" if in_table else "NO ":<9} {("yes" if lifts else "NO "):<5} {", ".join(mods)}')
        for f in files:
            print(f'      consumer: {f}')
        if lifts:
            print(f'      lift:     {", ".join(lifts)}')
        else:
            print(f'      lift:     NONE — every identity would be `direct`; the region table requires '
                  f'`lift: null` WITH `no_lift_why`')
    n_nolift = sum(1 for r in rows if not r[4])
    print(f'\ninventory: {len(rows)} unpinned region(s); {n_nolift} with no field lift; '
          f'{sum(1 for r in rows if r[5])} already in the region table')
    return 0


def selftest():
    """Exercise the classifiers that decide whether a file or reference counts, in process."""
    bad = 0

    def check(name, got, want):
        nonlocal bad
        ok = got == want
        print('    %-58s %s' % (name, 'ok' if ok else f'FAIL got {got!r} want {want!r}'))
        if not ok:
            bad += 1

    commented_def = '/- example:\n  def gc999 : Nat := 0\n-/\nnamespace Specie.Extracted.Mem\ntheorem t : True := trivial\nend Specie.Extracted.Mem\n'
    check('a commented `def gc999` does not make a file gate-DEFINING',
          bool(DEFINES_GATES.search(strip_comments(commented_def))), False)
    check('a real `def gc0` does',
          bool(DEFINES_GATES.search(strip_comments('def gc0 (l n lp np pub_ : Row) : Int := 0\n'))), True)

    prose = 'namespace Specie.Extracted.Mem\n-- gc0 holds FIRST · TXEND\nend Specie.Extracted.Mem\n'
    check('a bare `gcN` in a comment is not a reference',
          BARE.findall(strip_comments(prose)), [])
    code = 'namespace Specie.Extracted.Mem\ntheorem t := by exact h gc7\nend Specie.Extracted.Mem\n'
    check('a bare `gcN` in code is', BARE.findall(strip_comments(code)), ['gc7'])

    check('a namespace declaration resolves the scope',
          _bare_scope('namespace Specie.Extracted.Mem\n'), {'Mem'})
    check('a multi-namespace `open` line is read',
          _bare_scope('open Specie.Trace Specie.Protocol Specie.Extracted.Mint\n'), {'Mint'})
    check('no extracted scope resolves to nothing',
          _bare_scope('namespace Specie.Block.Foo\n'), set())
    check('TWO scopes do not collapse to a pass',
          len(_bare_scope('namespace Specie.Extracted.Mem\nnamespace Specie.Extracted.Other\n')), 2)

    hits = REF.findall('Specie.Extracted.Mem.gc3 and Specie.Extracted.Mem.ogc1')
    check('the qualified pattern still reads both kinds',
          sorted(n for _, n in hits), ['gc3', 'ogc1'])

    import tempfile
    with tempfile.TemporaryDirectory() as td:
        a = pathlib.Path(td) / 'CommentedDefProof.lean'
        a.write_text('/- example:\ndef gc999 : Nat := 0\n-/\n'
                     'namespace Specie.Extracted.Mem\n'
                     'theorem t : True := by exact h gc7\n'
                     'end Specie.Extracted.Mem\n')
        got = survey(files=[a])
        counted = sum(sum(r.values()) for r in got['HANDWRITTEN'].values())
        check('SCANNER: a commented `def gc999` does not exclude the file', counted, 1)

        b = pathlib.Path(td) / 'TwoScopes.lean'
        b.write_text('namespace Specie.Extracted.Mem\n'
                     'theorem t : True := by exact h gc7\n'
                     'end Specie.Extracted.Mem\n'
                     'namespace Specie.Extracted.Other\n'
                     'end Specie.Extracted.Other\n')
        got = survey(files=[b])
        check('SCANNER: two scopes are REPORTED, not skipped',
              [(n, len(sc)) for _, sc, n in got['UNRESOLVED']], [(1, 2)])
        check('SCANNER: and such a file contributes no counted reference',
              sum(sum(r.values()) for r in got['HANDWRITTEN'].values()), 0)

        c = pathlib.Path(td) / 'ProseOnly.lean'
        c.write_text('namespace Specie.Extracted.Mem\n-- gc0 holds FIRST · TXEND\n'
                     'end Specie.Extracted.Mem\n')
        got = survey(files=[c])
        check('SCANNER: a prose-only mention counts nothing',
              (sum(sum(r.values()) for r in got['HANDWRITTEN'].values()), got['UNRESOLVED']), (0, []))

        d = pathlib.Path(td) / 'RealDefs.lean'
        d.write_text('namespace Specie.Extracted.Mem\n'
                     'def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := 0\n'
                     'end Specie.Extracted.Mem\n')
        got = survey(files=[d])
        check('SCANNER: a gate-DEFINING module is still excluded',
              (sum(sum(r.values()) for r in got['HANDWRITTEN'].values()), got['UNRESOLVED']), (0, []))

    print('    selftest: %s' % ('all controls hold' if not bad else f'{bad} FAILED'))
    return 1 if bad else 0


def main():
    if '--selftest' in sys.argv:
        return selftest()
    if '--inventory' in sys.argv:
        return inventory()
    bad = 0

    def err(msg):
        nonlocal bad
        print(f'  CONSUMERS  {msg}')
        bad += 1

    found = survey()
    hand, gen = found['HANDWRITTEN'], found['GENERATED']
    files_read, pinned_n = found['FILES'], found['PINNED']

    probe = ('  have h := Specie.Extracted.Floor.gc3 ... Specie.Extracted.Cons.ogc2 ... '
             'Specie.Extracted.MsgLane.oid_msg_lane ... Specie.Extracted.gc26\n')
    hitsp = REF.findall(probe)
    kinds = {n.startswith('gc') for _, n in hitsp}
    if kinds != {True, False}:
        err('the reference pattern no longer matches its own control text (positional and pinned must '
            'both be found) — every count below is over empty sets')
        return 1
    if ('', 'gc26') not in hitsp:
        err('the reference pattern no longer reads a BARE `Specie.Extracted.gcN` — the region segment is '
            'optional for exactly one region and dropping it made this gate blind to it')
        return 1
    if len([r for r, _ in hitsp if r]) != 3:
        err(f'the control text holds 3 nested references and the pattern read '
            f'{len([r for r, _ in hitsp if r])} — the optional segment is swallowing or losing one')
        return 1
    if pinned_n < 500 or files_read < 50:
        err(f'the scan read {files_read} file(s) and found {pinned_n} identity reference(s) — far below '
            f'the live surface. The scan is blind, so "no positional references" below means nothing.')
        return 1

    for rel, scopes, n in found['UNRESOLVED']:
        err(f'{rel} names {n} unqualified `gcN` but sits in {len(scopes)} extracted scope(s) '
            f'{scopes} — which region they mean cannot be decided, so this is not a pass. Qualify '
            f'the references, or narrow the file to one extracted namespace.')

    for rel in sorted(set(hand) | set(DECLARED)):
        got, want = hand.get(rel, {}), DECLARED.get(rel, {})
        for region in sorted(set(got) | set(want)):
            g, w = got.get(region, 0), want.get(region, 0)
            if g > w:
                err(f'{rel} names {g} positional gate(s) of `{region}`, declared {w}. A handwritten `gcN` '
                    f'is POSITIONAL: a renumber re-points it at a different constraint and the build stays '
                    f'green. Pin the region and use the aliases, or raise the count here deliberately.')
            elif g < w and g > 0:
                print(f'  ..         {rel}: `{region}` is down to {g} from {w} — lower the declared count')
            elif g == 0 and w:
                print(f'  ..         {rel}: `{region}` has NO positional reference left — remove the entry')

    if DECLARED:
        live = sum(1 for rel, regs in DECLARED.items()
                   for region in regs if hand.get(rel, {}).get(region, 0) > 0)
        if live == 0:
            err(f'all {sum(len(v) for v in DECLARED.values())} declared (file, region) pair(s) report '
                f'ZERO positional references at once. A migration happens a region at a time; this is '
                f'the detector having gone blind -- most likely the unqualified-reference scan or the '
                f'comment stripper.')

    for region in sorted(UNPINNED_REGIONS):
        pins = region_has_pins(region)
        if pins is None:
            err(f'`{region}` is in UNPINNED_REGIONS but NO Extracted module declares '
                f'`namespace Specie.Extracted.{region}` — it was renamed or removed; re-point this ledger.')
        elif pins:
            who = sorted(f for f in DECLARED if region in DECLARED[f])
            err(f'`{region}` now HAS identity pins, so its {len(who)} handwritten consumer(s) can stop '
                f'naming positions: {who}. Migrate them to the aliases and drop the region from '
                f'UNPINNED_REGIONS — or say why not.')

    gen_n = sum(sum(r.values()) for r in gen.values())
    hand_n = sum(sum(r.values()) for r in hand.values())
    print(f'  ok         GENERATED: {gen_n} positional reference(s) in {len(gen)} lift module(s)')

    if not bad:
        print(f'  ok         HANDWRITTEN: {hand_n} positional reference(s) across '
              f'{sum(len(v) for v in hand.values())} (file, region) pair(s), exactly as declared')
        if UNPINNED_REGIONS:
            print(f'region consumers: {len(UNPINNED_REGIONS)} consumed region(s) lack identity '
                  f'goldens: {", ".join(sorted(UNPINNED_REGIONS))}')
        else:
            print(f'region consumers: no handwritten positional references; {pinned_n} identity '
                  f'reference(s) across {files_read} file(s)')
        return 0
    print(f'region consumers: {bad} problem(s)')
    return 1


if __name__ == '__main__':
    sys.exit(main())
