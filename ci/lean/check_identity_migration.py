#!/usr/bin/env python3
"""Check that migrating consumers to gate aliases preserves the expressions they name.

A gate is a generated Lean definition of an expression over a trace row; consumers refer to gates
by alias names inside a region (a `Specie.Extracted` namespace). Renaming or regrouping aliases
must move names only: every consumer file must still name the same set of gate expressions.

Usage:
  check_identity_migration.py --snapshot FILE REGION...   record, per region, the expressions each
                                                          consumer file names
  check_identity_migration.py --verify FILE [OLD=NEW ...] re-measure and compare with the snapshot;
                                                          OLD=NEW remaps a renamed region
Use the region `(root)` for the bare `Specie.Extracted` namespace.
"""

import json, os, pathlib, re, sys

ROOT = pathlib.Path(os.path.join(os.path.dirname(__file__), '..', '..')).resolve()
# Must list every alias spelling the extractor emits: a missing spelling resolves to nothing and
# silently shrinks the snapshot.
DEF = re.compile(r'^def ((?:o|pin_)?gc\d+|oid_[a-z0-9_]+) \(l n lp np pub_ : Row\) '
                 r'\(FIRST LAST TRANS : Int\) : Int := (.*)$', re.M)
NAME = r'(?:(?:o|pin_)?gc\d+|oid_[a-z0-9_]+)'
ROOT_REGION = '(root)'


def region_ns(region):
    """The Lean namespace a region label denotes."""
    return 'Specie.Extracted' if region == ROOT_REGION else f'Specie.Extracted.{region}'


def region_bodies(region):
    """Map each gate alias of a region, across all modules declaring it, to its expression."""
    want = re.compile(r'^namespace ' + re.escape(region_ns(region)) + r'\s*$', re.M)
    out = {}
    for p in sorted((ROOT / 'formal' / 'Specie').glob('**/Extracted*.lean')):
        t = p.read_text()
        if want.search(t):
            out.update({m.group(1): m.group(2).strip() for m in DEF.finditer(t)})
    return out


def consumer_files():
    out = sorted(ROOT.glob('formal/**/*.lean')) + sorted(ROOT.glob('ci/lean/*.lean'))
    return [p for p in out if 'Extracted' not in p.name]


def mapping(regions):
    """Map each region to the sorted expressions each consumer file names, lift files included."""
    out = {}
    for region in regions:
        bodies = region_bodies(region)
        if not bodies:
            raise SystemExit(f'{region}: no Extracted module declares namespace {region_ns(region)}')
        per = {}
        for p in consumer_files():
            t = p.read_text()
            code = re.sub(r'--[^\n]*', '', re.sub(r'/-[\s\S]*?-/', '', t))
            names = set(re.findall(re.escape(region_ns(region)) + r'\.(' + NAME + r')\b', code))
            opens = re.findall(r'\bopen\s+([\w.\s]+)', code)
            scopes = {m for o in opens for m in re.findall(r'Specie\.Extracted\.(\w+)', o)}
            scopes |= set(re.findall(r'^namespace Specie\.Extracted\.(\w+)', code, re.M))
            if region == ROOT_REGION:
                bare = (any(re.search(r'(?<![\w.])Specie\.Extracted(?![\w.])', o) for o in opens)
                        or bool(re.search(r'^namespace Specie\.Extracted\s*$', code, re.M)))
                if bare and not scopes:
                    names |= set(re.findall(r'(?<![\w.])(' + NAME + r')\b', code))
            else:
                names |= set(re.findall(r'(?<![\w.])' + re.escape(region) + r'\.(' + NAME + r')\b', code))
                if scopes == {region}:
                    names |= set(re.findall(r'(?<![\w.])(' + NAME + r')\b', code))
            if not names:
                continue
            unknown = sorted(n for n in names if n not in bodies)
            if unknown:
                raise SystemExit(f'{region}: {p.relative_to(ROOT)} names {unknown} which this region does '
                                 f'not define — wrong namespace attribution, or a stale reference')
            per[str(p.relative_to(ROOT))] = sorted(bodies[n] for n in names)
        out[region] = per
    return out


def main():
    if '--snapshot' in sys.argv:
        i = sys.argv.index('--snapshot')
        path, regions = sys.argv[i + 1], sys.argv[i + 2:]
        if not regions:
            raise SystemExit('--snapshot needs at least one region')
        m = mapping(regions)
        json.dump(m, open(path, 'w'), indent=1, sort_keys=True)
        n = sum(len(v) for v in m.values())
        tot = sum(len(e) for v in m.values() for e in v.values())
        print(f'  snapshot: {len(m)} region(s), {n} consumer(s), {tot} expression reference(s) -> {path}')
        return 0
    if '--verify' in sys.argv:
        i = sys.argv.index('--verify')
        path, rest = sys.argv[i + 1], sys.argv[i + 2:]
        want = json.load(open(path))
        for spec in rest:
            if '=' not in spec:
                raise SystemExit(f'--verify takes <Old>=<New> remaps, not {spec!r}')
            old, new = spec.split('=', 1)
            if old not in want:
                raise SystemExit(f'--verify {spec}: the snapshot holds no region {old!r} '
                                 f'(it holds {sorted(want)})')
            want[new] = want.pop(old)
            print(f'  remapped snapshot region {old} -> {new}')
        got = mapping(sorted(want))
        bad = 0
        for region in sorted(want):
            w, g = want[region], got.get(region, {})
            for consumer in sorted(set(w) | set(g)):
                a, b = w.get(consumer), g.get(consumer)
                if a is None:
                    print(f'  MIGRATION {region}: {consumer} names this region now and did NOT before'); bad += 1
                elif b is None:
                    print(f'  MIGRATION {region}: {consumer} named {len(a)} gate(s) before and names NONE '
                          f'now — the migration dropped every reference in this file'); bad += 1
                elif a != b:
                    lost = [x for x in a if x not in b]
                    added = [x for x in b if x not in a]
                    print(f'  MIGRATION {region}: {consumer} named {len(a)} expression(s) before and '
                          f'{len(b)} now; {len(lost)} lost, {len(added)} new')
                    for x in lost[:3]:   print(f'      LOST  {x[:110]}')
                    for x in added[:3]:  print(f'      NEW   {x[:110]}')
                    bad += 1
        tot = sum(len(e) for v in want.values() for e in v.values())
        if bad:
            print(f'identity migration: {bad} consumer(s) changed what they name')
            return 1
        print(f'  ok   identity migration: every consumer names the SAME gate expressions as before '
              f'({len(want)} region(s), {tot} reference(s)) — the rename moved names, not subjects')
        return 0
    raise SystemExit(__doc__)


if __name__ == '__main__':
    sys.exit(main())
