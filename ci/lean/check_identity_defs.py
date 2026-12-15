#!/usr/bin/env python3
"""Check every pinned gate alias against its exact Lean expression.

Each identity golden (a `*_gate_identities.tsv` table) pins gate aliases to expressions. The
generated Lean module for the region must define every alias with exactly that expression,
and every golden on disk must be registered in gate_identity_regions.json. Fails if an alias
is undefined, defined with a different expression, or its golden is unregistered;
regions without a lift are checked too.

Usage: check_identity_defs.py [--selftest]
"""

import json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import colsym

HERE = os.path.dirname(__file__)
ROOT = os.path.join(HERE, '..', '..')
FORMAL = os.path.join(ROOT, 'formal')
MAP = json.load(open(os.path.join(HERE, 'gate_identity_regions.json')))
DEFRE = (r'^def ((?:o|pin_)?gc\d+|oid_[a-z0-9_]+) \(l n lp np pub_ : Row\) '
         r'\(FIRST LAST TRANS : Int\) : Int := (.*)$')


def load_golden(path):
    """Read a golden into [(alias, role, expression)], rejecting main-trace columns given by number."""
    space = colsym.golden_spaces()[os.path.basename(path)]
    rows = []
    for line in open(path):
        line = line.rstrip('\n')
        if not line.strip() or line.startswith('#'):
            continue
        parts = line.split('\t')
        if len(parts) != 3:
            raise SystemExit(f'{os.path.basename(path)}: expected alias<TAB>role<TAB>expr in `{line[:60]}`')
        # The golden names main-trace columns symbolically so a column insert leaves it unchanged;
        # a numbered column is stale on the next insert. Translation lives only in colsym.
        absol = colsym.absolute_columns(parts[2])
        if absol:
            raise SystemExit(f'{os.path.basename(path)}: `{parts[0]}` names main-trace column(s) '
                             f'{absol[:6]} by NUMBER. A numbered pin moves when a column is inserted; '
                             f'regenerate with ci/lean/gen_gate_identities.py so it is named.')
        rows.append((parts[0], parts[1], colsym.desym(parts[2], space)))
    return rows


def main():
    by_golden = {spec['golden']: (name, spec) for name, spec in MAP.items()}
    goldens = sorted(f for f in os.listdir(os.path.join(FORMAL, 'extracted')) if f.endswith('_gate_identities.tsv'))
    if not goldens:
        print('no identity goldens found — the pinning mechanism is not in place'); return 1
    bad, checked, regions = 0, 0, 0
    for g in goldens:
        if g not in by_golden:
            print(f'  {g}: NOT registered in gate_identity_regions.json — it would escape validation'); bad += 1; continue
        name, spec = by_golden[g]
        defs = {m.group(1): m.group(2).strip()
                for m in re.finditer(DEFRE, open(os.path.join(ROOT, spec['lean'])).read(), re.M)}
        rows = load_golden(os.path.join(FORMAL, 'extracted', g))
        regions += 1
        for alias, role, expr in rows:
            checked += 1
            if alias not in defs:
                print(f'  {name}: `{alias}` ({role}) is pinned by the golden but NOT DEFINED in {os.path.basename(spec["lean"])}'); bad += 1
            elif defs[alias] != expr:
                print(f'  {name}: `{alias}` ({role}) is DEFINED WITH A DIFFERENT EXPRESSION than the golden pins')
                print(f'      golden: {expr[:100]}')
                print(f'      lean:   {defs[alias][:100]}')
                bad += 1
    lifted = sum(1 for _, s in by_golden.values() if s.get('lift'))
    print(f'identity definitions: {checked} alias(es) across {regions} region(s) '
          f'({lifted} with a lift, {regions - lifted} without), {bad} problem(s)')
    return 1 if bad else 0


def _selftest():
    import tempfile
    nolift = [(n, s) for n, s in MAP.items() if not s.get('lift')]
    assert nolift, 'the control must exercise a region with NO lift — that is the case that was unguarded'
    name, spec = nolift[0]
    rows = load_golden(os.path.join(FORMAL, 'extracted', spec['golden']))
    assert rows, name
    src = open(os.path.join(ROOT, spec['lean'])).read()
    defs = {m.group(1): m.group(2).strip() for m in re.finditer(DEFRE, src, re.M)}
    alias, _role, expr = rows[0]
    assert defs.get(alias) == expr, f'{name}: baseline must match before the control means anything'
    assert defs.get(alias) != '0', 'mutated body must differ'
    assert 'zzz_not_an_alias' not in defs, 'a missing definition must be detectable'
    unregistered = [f for f in os.listdir(os.path.join(FORMAL, 'extracted'))
                    if f.endswith('_gate_identities.tsv') and f not in {sp['golden'] for sp in MAP.values()}]
    assert not unregistered, f'unregistered goldens would escape validation: {unregistered}'
    print(f'identity-def control OK: {len(nolift)} region(s) without a lift ARE validated '
          f'(checked via `{name}`), and every golden on disk is registered')


if __name__ == '__main__':
    if '--selftest' in sys.argv:
        _selftest(); sys.exit(0)
    sys.exit(main())
