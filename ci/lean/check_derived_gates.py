#!/usr/bin/env python3
"""Every hand-written gate premise must name a gate of the deployed AIR, in one of two forms.

Literal form: a `-- GOLDEN: <text>` line whose text is a line of
formal/extracted/block_tx24_all_small_gates.txt, followed by a `def g_<name> : Gate` whose body is
the translation (by ci/lean/lift_gen.py) of that text. It holds column numbers, so a circuit change
that moves a column invalidates it and it is repaired by hand.
Identity form (preferred, no column numbers): `-- IDENTITY: <region> <alias>` followed by
`def g_<name> : Gate := <Namespace>.<alias>`. The alias is pinned to its expression by the region's
identity golden. The check requires the line to agree with the body, the alias to be in the golden
and match exactly one gate of the region, and the region to be on the block trace, because aliases
into another trace would compile but name different columns.
Coverage: every `def g* : Gate :=` in the listed files must carry one of the two markers.
A `simp only` that unfolds an aliased gate must also name its alias.

Usage: check_derived_gates.py [--selftest]. Exit 1 on any miss.
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lift_gen import parse, lean
import colsym

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')
FORMAL = os.path.join(ROOT, 'formal')
EX = os.path.join(FORMAL, 'extracted')

FILES = ['Specie/Machines/DerivedRanges.lean', 'Specie/Machines/TxEconomics.lean', 'Specie/Machines/MaturationGates.lean',
         'Specie/Machines/CoinbaseLink.lean', 'Specie/Machines/AccumulatorRanges.lean']

REGIONS = json.load(open(os.path.join(HERE, 'gate_identity_regions.json')))
SPACES = os.path.join(HERE, 'extracted_air_spaces.tsv')

ALIAS_MODULE = {i['ns']: i['lean'].replace('formal/', '').replace('/', '.')[:-len('.lean')]
                for i in REGIONS.values() if i.get('ns') and i.get('lean')}

DECL = re.compile(r'^def (g_?[A-Za-z0-9_]*) : Gate :=')
DECL_FAM = re.compile(r'^def (g[A-Za-z0-9_]*) \(c : Nat\) : Gate :=')
LIT_BODY = re.compile(r'^def (g_?\w+) : Gate := fun l n lp np pub_ FIRST LAST TRANS => (.*)$')
ALIAS_BODY = re.compile(r'^def (g_?\w+) : Gate := ([A-Za-z_][A-Za-z0-9_.]*)$')
IDENT_LINE = re.compile(r'^-- IDENTITY: (\S+) (\S+)$')

gold = set(l.strip() for l in open(os.path.join(EX, 'block_tx24_all_small_gates.txt'))
           if l.startswith('('))

mod_space = {}
for l in open(SPACES):
    if l.startswith('#') or not l.strip():
        continue
    p = l.rstrip('\n').split('\t')
    mod_space[p[0]] = p[2]

_gcache = {}


_BY_GOLDEN = {v['golden']: (k, v) for k, v in REGIONS.items()}


def region_info(region):
    """Looks up a region's entry in gate_identity_regions.json from its golden file name."""
    return _BY_GOLDEN.get(region + '_gate_identities.tsv', (None, None))


def golden_rows(path):
    """Returns the alias-to-expression map of an identity golden file, with symbols resolved."""
    if path not in _gcache:
        space = colsym.golden_spaces()[path]
        m = {}
        for l in open(os.path.join(EX, path)):
            if l.startswith('#') or not l.strip():
                continue
            p = l.rstrip('\n').split('\t')
            if len(p) >= 3:
                m[p[0]] = colsym.desym(p[2], space)
        _gcache[path] = m
    return _gcache[path]


def region_exprs(region):
    """Returns how many times each translated gate expression occurs in a region's constraints."""
    k = 'R:' + region
    if k not in _gcache:
        p = os.path.join(EX, region + '_constraints.txt')
        out = {}
        if os.path.exists(p):
            for l in open(p):
                if l.startswith('('):
                    e = lean(parse(l.strip()))
                    out[e] = out.get(e, 0) + 1
        _gcache[k] = out
    return _gcache[k]


def _import_graph():
    d = os.path.join(FORMAL, 'Specie')
    g = {}
    for dp, _, fns in os.walk(d):
        for fn in sorted(fns):
            if fn.endswith('.lean'):
                rel = os.path.relpath(os.path.join(dp, fn), d).replace('/', '.')[:-len('.lean')]
                g['Specie.' + rel] = set(
                    re.findall(r'^import (\S+)', open(os.path.join(dp, fn), encoding='utf-8').read(), re.M))
    return g


_GRAPH = None
_REACH = {}


def reachable_imports(mod):
    """Returns every module imported by a Lean module, directly or transitively."""
    global _GRAPH
    if _GRAPH is None:
        _GRAPH = _import_graph()
    if mod not in _REACH:
        seen, stack = set(), [mod]
        while stack:
            for i in _GRAPH.get(stack.pop(), ()):
                if i not in seen:
                    seen.add(i)
                    stack.append(i)
        _REACH[mod] = seen
    return _REACH[mod]


SIMP = re.compile(r'simp only \[([^]]*)\]')


def check_simp_unfolding(aliased):
    """Counts `simp only` sets that unfold an aliased gate without naming its alias."""
    bad = 0
    d = os.path.join(FORMAL, 'Specie')
    for dp, _, fns in os.walk(d):
        for fname in sorted(fns):
            if not fname.endswith('.lean'):
                continue
            src = open(os.path.join(dp, fname), encoding='utf-8').read()
            if src.startswith('-- AUTO-GENERATED'):
                continue
            mod = 'Specie.' + os.path.relpath(os.path.join(dp, fname), d).replace('/', '.')[:-len('.lean')]
            for m in SIMP.finditer(src):
                inner = m.group(1)
                line = src[:m.start()].count('\n') + 1
                for g, full in sorted(aliased.items()):
                    if not re.search(r'(?<![\w.])(?:[A-Za-z]\w*\.)?' + re.escape(g) + r'(?![\w])', inner):
                        continue
                    if full not in inner:
                        print(f'Specie/{fname}:{line}: `simp only` unfolds `{g}`, whose declaration is the '
                              f'bare alias `{full}`, without naming that alias -- unfolding stops at an '
                              f'opaque def and omega keeps it as an atom'); bad += 1
                    elif full.rsplit('.', 1)[0] not in ('',):
                        want_mod = ALIAS_MODULE.get(full.rsplit('.', 1)[0])
                        if want_mod and want_mod not in reachable_imports(mod):
                            print(f'Specie/{fname}:{line}: names `{full}` but does not import {want_mod}, '
                                  f'directly or transitively'); bad += 1
    return bad


def run():
    """Checks every gate declaration in the listed files and returns the process exit code."""
    bad = 0
    n_lit = n_id = n_fam = 0
    aliased = {}

    for f in FILES:
        lines = open(os.path.join(FORMAL, f)).read().split('\n')
        for i, raw in enumerate(lines):
            s = raw.strip()

            if s.startswith('-- GOLDEN-FAMILY: '):
                m = re.match(r'-- GOLDEN-FAMILY: (.*) for c in (\w+)$', s)
                if not m:
                    print(f'{f}:{i+1}: malformed GOLDEN-FAMILY line'); bad += 1; continue
                tmpl, lst = m.group(1), m.group(2)
                core = open(os.path.join(FORMAL, 'Specie/Machines/LiftCore.lean')).read()
                lm = re.search(r'def ' + lst + r' : List Nat := (.*)$', core, re.M)
                if not lm:
                    print(f'{f}:{i+1}: no `def {lst} : List Nat` in LiftCore'); bad += 1; continue
                cols = []
                for a, b in re.findall(r'\(List\.range (\d+)\)\.map \((\d+) \+ ·\)', lm.group(1)):
                    cols += [int(b) + k for k in range(int(a))]
                if not cols:
                    print(f'{f}:{i+1}: {lst} expanded to no columns'); bad += 1; continue
                for c in cols:
                    g = tmpl.replace('{c}', str(c))
                    n_fam += 1
                    if g not in gold:
                        print(f'{f}:{i+1}: NOT an AIR gate (family instance c={c}): {g[:100]}'); bad += 1
                m2 = DECL_FAM.match(lines[i + 1].strip())
                if not m2:
                    print(f'{f}:{i+2}: no `def g* (c : Nat) : Gate` after the GOLDEN-FAMILY line'); bad += 1; continue
                body = lines[i + 1].strip().split(':=', 1)[1].strip()
                want = lean(parse(tmpl.replace('{c}', '999999'))).replace('999999', 'c')
                if body.startswith('fun l n lp np pub_ FIRST LAST TRANS =>'):
                    body = body.split('=>', 1)[1].strip()
                if body != want:
                    print(f'{f}:{i+2}: {m2.group(1)} is not the translation of its GOLDEN-FAMILY template'); bad += 1
                continue

            md = DECL.match(s)
            if not md:
                continue
            name = md.group(1)
            prev = lines[i - 1].strip() if i else ''

            if prev.startswith('-- GOLDEN: '):
                n_lit += 1
                g = prev[len('-- GOLDEN: '):].strip()
                if g not in gold:
                    print(f'{f}:{i}: NOT an AIR gate: {g[:100]}'); bad += 1; continue
                mb = LIT_BODY.match(s)
                if not mb:
                    print(f'{f}:{i+1}: {name} has a GOLDEN line but is not the literal `fun ... =>` form'); bad += 1; continue
                if mb.group(2) != lean(parse(g)):
                    print(f'{f}:{i+1}: {name} is not the translation of its GOLDEN text'); bad += 1
                continue

            mi = IDENT_LINE.match(prev)
            if mi:
                n_id += 1
                region, alias = mi.group(1), mi.group(2)
                key, info = region_info(region)
                if not info:
                    print(f'{f}:{i}: {name} names region `{region}`, which has no entry in '
                          f'gate_identity_regions.json'); bad += 1; continue
                mb = ALIAS_BODY.match(s)
                if not mb:
                    print(f'{f}:{i+1}: {name} has an IDENTITY line but its body is not a bare '
                          f'`<Namespace>.<alias>` reference'); bad += 1; continue
                want = f"{info['ns']}.{alias}"
                if mb.group(2) != want:
                    print(f'{f}:{i+1}: {name} body is `{mb.group(2)}` but its IDENTITY line says '
                          f'`{want}`'); bad += 1; continue
                aliased[name] = want
                want_mod = info['lean'].replace('formal/', '').replace('/', '.')[:-len('.lean')]
                if want_mod not in reachable_imports(f.replace('/', '.')[:-len('.lean')]):
                    print(f'{f}:{i+1}: {name} aliases `{want}`, but {f} does not import {want_mod}, '
                          f'directly or transitively, so the name does not resolve'); bad += 1; continue
                rows = golden_rows(info['golden'])
                if alias not in rows:
                    print(f'{f}:{i}: {name} names alias `{alias}`, absent from {info["golden"]}'); bad += 1; continue
                expr = rows[alias]
                cnt = region_exprs(region).get(expr, 0)
                if cnt != 1:
                    print(f'{f}:{i}: {name} alias `{alias}` resolves to {cnt} gate(s) of region '
                          f'{region} (must be exactly 1)'); bad += 1; continue
                mod = os.path.basename(info['lean'])
                space = mod_space.get(mod)
                if space != 'block':
                    print(f'{f}:{i}: {name} aliases into {mod}, whose trace is '
                          f'`{space}` -- a hand gate here is a block_tx24 gate, and that region numbers '
                          f'its columns independently'); bad += 1; continue
                back = None
                for l in open(os.path.join(EX, region + '_constraints.txt')):
                    if l.startswith('(') and lean(parse(l.strip())) == expr:
                        back = l.strip(); break
                if back is None or back not in gold:
                    print(f'{f}:{i}: {name} alias `{alias}` is not a line of '
                          f'block_tx24_all_small_gates.txt'); bad += 1
                continue

            print(f'{f}:{i+1}: {name} carries neither a `-- GOLDEN:` nor an `-- IDENTITY:` line, so '
                  f'nothing ties it to a gate of the deployed AIR'); bad += 1

    bad += check_simp_unfolding(aliased)
    print(f'derived-gate lint: {n_id} identity-pinned + {n_lit} literal + {n_fam} family instance(s) '
              f'checked, {len(aliased)} alias(es) unfolded consistently, {bad} bad')
    return 1 if bad else 0



def _first_alias(golden):
    for l in open(os.path.join(EX, golden), encoding='utf-8'):
        if l.strip() and not l.startswith('#'):
            return l.split('\t')[0]
    raise SystemExit(f'{golden} has no alias to build a control from')


CONTROLS = [
    ('alias and body disagree',
     'formal/Specie/Machines/TxEconomics.lean',
     '-- IDENTITY: block_tx24_tx_sums ogc0\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     '-- IDENTITY: block_tx24_tx_sums ogc1\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     'but its IDENTITY line says'),
    ('alias absent from the golden',
     'formal/Specie/Machines/TxEconomics.lean',
     '-- IDENTITY: block_tx24_tx_sums ogc0\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     '-- IDENTITY: block_tx24_tx_sums ogc9999\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc9999',
     'absent from'),
    ('a gate with no marker at all',
     'formal/Specie/Machines/TxEconomics.lean',
     '-- IDENTITY: block_tx24_tx_sums ogc0\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     'def g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     'carries neither'),
    ('an unknown region',
     'formal/Specie/Machines/TxEconomics.lean',
     '-- IDENTITY: block_tx24_tx_sums ogc0',
     '-- IDENTITY: block_tx24_not_a_region ogc0',
     'no entry in gate_identity_regions.json'),
    ("a golden's space moved, so its own column symbols stop resolving",
     'ci/lean/extracted_air_spaces.tsv',
     'ExtractedTxSums.lean\tBlockAir\tblock',
     'ExtractedTxSums.lean\tWork24Air\tWork24Air',
     'is not a column symbol of the'),
    ('a hand gate aliases into a region on another trace',
     'formal/Specie/Machines/TxEconomics.lean',
     ('import Specie.Gen.ExtractedTxSums\n',
      '-- IDENTITY: block_tx24_tx_sums ogc0\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0'),
     ('import Specie.Gen.ExtractedTxSums\nimport Specie.Gen.ExtractedWork\n',
      '-- IDENTITY: work24 ogc79\ndef g_lock_nout : Gate := Specie.Extracted.Work.ogc79'),
     'whose trace is'),
    ('a simp set unfolds an aliased gate without naming the alias',
     'formal/Specie/Machines/TxEconomics.lean',
     'simp only [g_lock_nout, Specie.Extracted.TxSums.ogc0, hend, hslk, n2]',
     'simp only [g_lock_nout, hend, hslk, n2]',
     'without naming that alias'),
    ('the module defining a hand gate\'s alias is not imported',
     'formal/Specie/Machines/TxEconomics.lean',
     '-- IDENTITY: block_tx24_tx_sums ogc0\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     f'-- IDENTITY: block_tx24_expiry {_first_alias("block_tx24_expiry_gate_identities.tsv")}\n'
     f'def g_lock_nout : Gate := Specie.Extracted.Expiry.'
     f'{_first_alias("block_tx24_expiry_gate_identities.tsv")}',
     'does not import Specie.Gen.ExtractedExpiry'),
    ('a GOLDEN line that is not a gate of the deployed AIR',
     'formal/Specie/Machines/TxEconomics.lean',
     '-- IDENTITY: block_tx24_tx_sums ogc0\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     '-- GOLDEN: (0 - 0)\ndef g_lock_nout : Gate := fun l n lp np pub_ FIRST LAST TRANS => (0 - 0)',
     'NOT an AIR gate'),
    ('a GOLDEN gate whose body is not the literal form',
     'formal/Specie/Machines/TxEconomics.lean',
     '-- IDENTITY: block_tx24_tx_sums ogc0\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     '-- GOLDEN: (LAST * l[5422])\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     'is not the literal `fun ... =>` form'),
    ('a GOLDEN gate whose body is a DIFFERENT expression',
     'formal/Specie/Machines/TxEconomics.lean',
     '-- IDENTITY: block_tx24_tx_sums ogc0\ndef g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0',
     '-- GOLDEN: (LAST * l[5422])\ndef g_lock_nout : Gate := fun l n lp np pub_ FIRST LAST TRANS => (0 - 0)',
     'is not the translation of its GOLDEN text'),
    ("the golden's expression no longer matches a gate of the region",
     'formal/extracted/block_tx24_tx_sums_gate_identities.tsv',
     'ogc0\t',
     'ogc0\tdirect\t(0 - 0)\t#DISARMED\t',
     'resolves to 0 gate(s)'),
]


def selftest():
    """Applies each mutation control to the tree and checks the lint fails with the expected message."""
    import subprocess
    import shutil
    import hashlib
    import tempfile

    if run() != 0:
        print('SELFTEST ABORTED: the tree does not pass before any mutation')
        return 1
    tmp = tempfile.mkdtemp(prefix='derivedgatectl.')
    failed = 0
    for i, (label, rel, old, new, needle) in enumerate(CONTROLS):
        path = os.path.join(ROOT, rel)
        orig = open(path, 'rb').read()
        digest = hashlib.sha256(orig).hexdigest()
        backup = os.path.join(tmp, f'{i}.{os.path.basename(rel)}')
        shutil.copyfile(path, backup)
        text = orig.decode()
        pairs = list(zip(old, new)) if isinstance(old, tuple) else [(old, new)]
        counts = [text.count(o) for o, _ in pairs]
        if any(c != 1 for c in counts):
            print(f'  CONTROL {i} "{label}": anchor occurrences {counts}, each must be 1 '
                  f'-- the control is DISARMED, not passing')
            failed += 1
            continue
        mutated = text
        for o, n in pairs:
            mutated = mutated.replace(o, n, 1)
        try:
            open(path, 'w').write(mutated)
            r = subprocess.run([sys.executable, os.path.abspath(__file__)],
                               capture_output=True, text=True)
            ok = r.returncode != 0 and needle in (r.stdout + r.stderr)
            if not ok:
                print(f'  CONTROL {i} "{label}": rc={r.returncode}, expected a failure naming '
                      f'"{needle}"')
                failed += 1
        finally:
            shutil.copyfile(backup, path)
            if hashlib.sha256(open(path, 'rb').read()).hexdigest() != digest:
                print(f'  CONTROL {i} "{label}": RESTORE FAILED -- {rel} is not as it was')
                failed += 1
    shutil.rmtree(tmp, ignore_errors=True)
    print(f'derived-gate lint controls: {len(CONTROLS) - failed}/{len(CONTROLS)} passed')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(selftest() if '--selftest' in sys.argv else run())
