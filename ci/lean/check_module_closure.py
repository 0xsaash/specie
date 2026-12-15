#!/usr/bin/env python3
"""Check that every formal/Specie Lean module is reachable from formal/Specie.lean.

Lake builds and the axiom audit only see the root's transitive imports. This check reports
unimported files and imports with no corresponding file.

Usage: check_module_closure.py [--selftest]
"""

import os, re, sys, glob, tempfile, shutil

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from strip_comments_scan import strip

ROOT = os.path.normpath(os.path.join(os.path.dirname(__file__), '..', '..'))
FORMAL = os.path.join(ROOT, 'formal')
IMPORT = re.compile(r'^\s*import\s+(Specie(?:\.[A-Za-z0-9_\']+)*)\s*$')


def imports_in(text):
    """Returns the Specie.* modules that `text` imports, with comments removed first."""
    return [m.group(1) for m in (IMPORT.match(l) for l in strip(text).splitlines()) if m]


def read_tree(formal=FORMAL):
    """Maps each module name to its imported Specie.* modules, for the root and every file."""
    tree = {}

    def imports_of(path):
        with open(path, encoding='utf-8') as f:
            return imports_in(f.read())

    root = os.path.join(formal, 'Specie.lean')
    if not os.path.exists(root):
        raise SystemExit(f'check_module_closure: no {root}')
    tree['Specie'] = imports_of(root)
    for path in glob.glob(os.path.join(formal, 'Specie', '**', '*.lean'), recursive=True):
        rel = os.path.relpath(path, formal)[:-len('.lean')]
        tree[rel.replace(os.sep, '.')] = imports_of(path)
    return tree


def closure(tree, root='Specie'):
    """Returns the modules reachable from the root, including imports that have no file."""
    seen, stack = set(), [root]
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(tree.get(m, ()))
    return seen


def check(tree):
    """Returns sorted (unimported, missing) module lists; both empty means the check passes."""
    reach = closure(tree)
    on_disk = set(tree)
    unimported = sorted(on_disk - reach)
    missing = sorted(reach - on_disk)
    return unimported, missing


def importers_of(tree, module):
    return sorted(k for k, v in tree.items() if module in v)


def run_gate():
    tree = read_tree()
    unimported, missing = check(tree)
    reach = closure(tree)
    if not unimported and not missing:
        print(f'module closure: {len(tree) - 1} files under Specie/, all reachable from Specie.lean '
              f'({len(reach)} modules in the closure incl. the root); 0 unimported, 0 missing')
        return 0
    for m in unimported:
        print(f'  UNIMPORTED  {m} — no file imports it, so lake never elaborates it and the axiom audit '
              f'never sees it (add `import {m}` to formal/Specie.lean)')
    for m in missing:
        print(f'  MISSING     {m} — imported by {", ".join(importers_of(tree, m)) or "?"} but no such file')
    return 1



def selftest():
    bad = 0

    def expect(name, tree, want_unimported, want_missing):
        nonlocal bad
        u, m = check(tree)
        if u != want_unimported or m != want_missing:
            print(f'  CONTROL FAILED  {name}: got unimported={u} missing={m}, '
                  f'want unimported={want_unimported} missing={want_missing}')
            bad += 1
        else:
            print(f'  ok  control {name}: unimported={u} missing={m}')

    expect('A positive (all reachable)',
           {'Specie': ['Specie.A'], 'Specie.A': ['Specie.B'], 'Specie.B': []}, [], [])

    expect('B unimported module rejected',
           {'Specie': ['Specie.A'], 'Specie.A': [], 'Specie.B': []}, ['Specie.B'], [])

    expect('C missing imported file rejected',
           {'Specie': ['Specie.A', 'Specie.Gone'], 'Specie.A': []}, [], ['Specie.Gone'])

    tree_d = {'Specie': ['Specie.A', 'Specie.Gone'], 'Specie.A': [], 'Specie.B': []}
    on_disk_n = len(tree_d) - 1
    reach_n = len(closure(tree_d)) - 1
    if on_disk_n != reach_n:
        print(f'  CONTROL MALFORMED  D is meant to have equal cardinality, got {on_disk_n} vs {reach_n}')
        bad += 1
    expect('D substitution at EQUAL counts rejected', tree_d, ['Specie.B'], ['Specie.Gone'])

    e_bad = 0
    for text, want in [
            ('import Specie.Real\n', ['Specie.Real']),
            ('-- import Specie.Ghost\n', []),
            ('/-\nimport Specie.Ghost\n-/\n', []),
            ('/- a /- b\nimport Specie.Ghost\n-/ still /- c -/ -/\n', []),
            ('/-- doc\nimport Specie.Ghost\n-/\n', []),
            ('open Specie.Ghost\n', []),
            ('import Specie.Ghost extra\n', []),
            ('import Specie.A -- note\n', ['Specie.A']),
            ('import Specie.B /- note -/\n', ['Specie.B']),
            ('import Specie.C\n/-\nimport Specie.Ghost\n-/\nimport Specie.D\n',
             ['Specie.C', 'Specie.D'])]:
        got = imports_in(text)
        if got != want:
            print(f'  CONTROL FAILED  E: imports_in({text!r}) = {got}, want {want}')
            e_bad += 1
    bad += e_bad
    if e_bad == 0:
        print('  ok  control E: the reader accepts real imports (trailing comments included) and ignores '
              'line / block / nested / docstring ones')

    live = read_tree()
    if len(live) < 100 or 'Specie' not in live or not live['Specie']:
        print(f'  CONTROL FAILED  F: read_tree returned {len(live)} modules / root imports '
              f'{len(live.get("Specie", []))}')
        bad += 1
    else:
        print(f'  ok  control F: read_tree sees {len(live)} modules, root imports {len(live["Specie"])}')

    victim = next((m for m in live['Specie']
                   if m in live and importers_of(live, m) == ['Specie']), None)
    if victim is None:
        print('  CONTROL MALFORMED  G: no module is imported by the root alone')
        bad += 1
    else:
        mutated = dict(live)
        mutated['Specie'] = [m for m in live['Specie'] if m != victim]
        u, m_ = check(mutated)
        if victim not in u:
            print(f'  CONTROL FAILED  G: dropping `import {victim}` was not detected (got {u[:5]})')
            bad += 1
        else:
            print(f'  ok  control G: dropping the live `import {victim}` is detected by name')

    ghost = 'Specie.__ControlUnimportedGhost'
    mutated = dict(live)
    mutated[ghost] = []
    u, m_ = check(mutated)
    if u != [ghost] or m_:
        print(f'  CONTROL FAILED  H: an unimported new file was not named (unimported={u} missing={m_})')
        bad += 1
    else:
        print(f'  ok  control H: an unimported new file in the live corpus is named ({ghost})')

    d = tempfile.mkdtemp(prefix='closure_control_')
    try:
        os.makedirs(os.path.join(d, 'Specie'))
        with open(os.path.join(d, 'Specie.lean'), 'w', encoding='utf-8') as f:
            f.write('import Specie.Real\n'
                    'import Specie.Trailing -- kept\n'
                    'import Specie.TrailBlock /- kept -/\n'
                    '-- import Specie.LineGhost\n'
                    '/-\nimport Specie.BlockGhost\n-/\n'
                    '/- outer /- inner\nimport Specie.NestedGhost\n-/ still /- x -/ -/\n'
                    '/-- doc\nimport Specie.DocGhost\n-/\n'
                    'import Specie.AbsentReal\n')
        with open(os.path.join(d, 'Specie', 'Real.lean'), 'w', encoding='utf-8') as f:
            f.write('/-- a docstring mentioning\nimport Specie.DeepGhost\n-/\nimport Specie.Chained\n')
        for leaf in ['Trailing', 'TrailBlock', 'Chained',
                     'LineGhost', 'BlockGhost', 'NestedGhost', 'DocGhost', 'DeepGhost']:
            open(os.path.join(d, 'Specie', leaf + '.lean'), 'w', encoding='utf-8').close()
        u, m = check(read_tree(d))
        want_u = ['Specie.BlockGhost', 'Specie.DeepGhost', 'Specie.DocGhost',
                  'Specie.LineGhost', 'Specie.NestedGhost']
        want_m = ['Specie.AbsentReal']
        if u != want_u or m != want_m:
            print(f'  CONTROL FAILED  I (end to end on files): unimported={u} missing={m}, '
                  f'want unimported={want_u} missing={want_m}')
            bad += 1
        else:
            print('  ok  control I: read_tree over real files — 5 commented-out imports leave their '
                  'modules UNIMPORTED, 3 real imports with trailing comments are kept, 1 absent file '
                  'reported MISSING')
    finally:
        shutil.rmtree(d, ignore_errors=True)

    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(selftest() if '--selftest' in sys.argv else run_gate())
