#!/usr/bin/env python3
"""Work out what ci/change.sh runs for BASE..HEAD, from ci/test_map.txt.

Usage: change_plan.py BASE [--explain]
       change_plan.py --check [MAP]     fail if the map has gone stale (default ci/test_map.txt)
       change_plan.py --selftest        check that --check catches each kind of staleness
Prints one line per action: 'unit <suite:suite:...>', 'ctest <regex>', 'ctestdir <dir>',
'functional <script> ...', 'cmd <name> <command>' or 'circuit <paths>'. With --explain, also
prints which changed path selected which target, as comments.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
KINDS = {'unit', 'ctest', 'ctestdir', 'functional', 'cmd', 'circuit', 'none'}
# Every tracked file under these roots must match a map line; unmatched code would silently
# fall back to the fast gates.
COVERED_ROOTS = ('node/src/', 'node/consensus/', 'wallet/', 'relayer/', 'prover/validity/src/')
SUITE = re.compile(r'^\s*BOOST_(?:AUTO|FIXTURE)_TEST_SUITE\(\s*([A-Za-z0-9_]+)([^\n]*)', re.M)


def load_map(path=None):
    rules, cmds = [], {}
    for line in Path(path or ROOT / 'ci/test_map.txt').read_text().splitlines():
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        if line.startswith('@cmd '):
            _, name, command = line.split(None, 2)
            cmds[name] = command
        else:
            prefix, *targets = line.split()
            rules.append((prefix, targets))
    return rules, cmds


def suites_in(path):
    """Boost suite names declared in a test file, skipping suites declared disabled."""
    text = (ROOT / path).read_text(errors='replace')
    return [m[1] for m in SUITE.finditer(text) if 'disabled' not in m[2]]


def registered_tests():
    names = set()
    for cml in ROOT.glob('**/CMakeLists.txt'):
        if 'third_party' in cml.parts or 'target' in cml.parts:
            continue
        names.update(re.findall(r'add_test\(\s*NAME\s+([A-Za-z0-9_]+)', cml.read_text(errors='replace')))
    return names


def unit_suites(arg):
    return [s for f in sorted((ROOT / 'node/test/unit' / arg).glob('*.cpp'))
            for s in suites_in(f.relative_to(ROOT))]


def functional_scripts(arg):
    scripts = sorted((ROOT / 'node/test/functional').glob(arg))
    return [f.name for f in scripts if not f.name.endswith('_soak.py')]


def dir_tests(arg):
    cml = ROOT / arg / 'CMakeLists.txt'
    # Counts add_test calls, including ones that register names from a loop variable.
    return re.findall(r'\badd_test\(', cml.read_text(errors='replace')) if cml.exists() else []


def check(map_path=None):
    """Problems that make the map select fewer tests than it claims; empty when the map is sound."""
    rules, cmds = load_map(map_path)
    registered = registered_tests()
    tracked = subprocess.check_output(['git', 'ls-files'], cwd=ROOT, text=True).splitlines()
    problems = []
    for prefix, targets in rules:
        if not any(f.startswith(prefix) for f in tracked):
            problems.append('%s: matches no tracked file' % prefix)
        if not targets:
            problems.append('%s: no target' % prefix)
        for t in targets:
            kind, _, arg = t.partition(':')
            if kind not in KINDS:
                problems.append('%s: unknown target kind %r' % (prefix, t))
            elif kind == 'unit' and not unit_suites(arg):
                problems.append('%s: %s declares no unit suites' % (prefix, t))
            elif kind == 'ctest' and arg not in registered:
                problems.append('%s: %s is not registered with add_test' % (prefix, t))
            elif kind == 'ctestdir' and not dir_tests(arg):
                problems.append('%s: %s registers no tests' % (prefix, t))
            elif kind == 'functional' and not functional_scripts(arg):
                problems.append('%s: %s matches no functional script' % (prefix, t))
            elif kind == 'cmd' and arg not in cmds:
                problems.append('%s: %s is not defined by an @cmd line' % (prefix, t))
    uncovered = sorted({f for f in tracked if f.startswith(COVERED_ROOTS)
                        and not any(f.startswith(p) for p, _ in rules)})
    for f in uncovered:
        problems.append('%s: no map line covers it' % f)
    reached = {t.split(':', 1)[1] for _, ts in rules for t in ts if t.startswith('unit:')}
    unit_dirs = {f.split('/')[3] for f in tracked if f.startswith('node/test/unit/') and f.count('/') >= 4}
    for d in sorted(unit_dirs):
        if d not in reached and unit_suites(d):
            problems.append('node/test/unit/%s: no map line runs its suites' % d)
    return problems


def selftest():
    """Each kind of staleness, written into a copy of the real map, must be reported."""
    real = (ROOT / 'ci/test_map.txt').read_text()
    assert not check(), 'the real map must pass: %s' % check()
    cases = {
        'dead prefix': real + '\nnode/src/no_such_dir/ unit:util\n',
        'empty unit dir': real.replace('unit:anchor', 'unit:no_such_dir'),
        'unregistered ctest': real.replace('ctest:wallet_signer_kat_test', 'ctest:no_such_test'),
        'empty ctestdir': real.replace('ctestdir:wallet/indexer', 'ctestdir:docs'),
        'empty functional glob': real.replace('functional:p2p_*.py', 'functional:no_such_*.py'),
        'unknown kind': real.replace('unit:anchor', 'unti:anchor'),
        'undefined cmd': real.replace('cmd:relayer', 'cmd:no_such_cmd'),
        'uncovered code': real.replace('node/src/anchor/', 'node/src/anchor_renamed/'),
        'unreached unit dir': real.replace(' unit:anchor', ' none'),
    }
    for name, text in cases.items():
        assert text != real, 'selftest case %r did not change the map' % name
        with tempfile.NamedTemporaryFile('w', suffix='.txt') as f:
            f.write(text)
            f.flush()
            assert check(f.name), 'check missed: %s' % name
    print('change_plan selftest: %d negative controls caught, real map clean' % len(cases))


def main():
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    if sys.argv[1] == '--selftest':
        return selftest()
    if sys.argv[1] == '--check':
        problems = check(sys.argv[2] if len(sys.argv) > 2 else None)
        for p in problems:
            print('test_map: ' + p)
        if problems:
            raise SystemExit('ci/test_map.txt is stale: fix the lines above (docs/changes.md)')
        print('test_map: OK')
        return
    base, explain = sys.argv[1], '--explain' in sys.argv
    out = subprocess.check_output(['git', 'diff', '--name-only', base + '...HEAD'], cwd=ROOT, text=True)
    changed = [p for p in out.splitlines() if p]
    rules, cmds = load_map()
    registered = registered_tests()
    suites, ctests, ctestdirs, functional, run_cmds, circuit, notes = [], [], [], [], [], [], []

    def add(lst, item):
        if item not in lst:
            lst.append(item)

    for path in changed:
        targets = next((t for prefix, t in rules if path.startswith(prefix)), ['cmd:fallback'])
        if path.startswith('node/test/unit/') and path.endswith('.cpp') and (ROOT / path).exists():
            for s in suites_in(path):
                add(suites, s)
        elif path.startswith('node/test/') and path.endswith('.cpp') and Path(path).stem in registered:
            add(ctests, Path(path).stem)
        elif path.startswith('node/test/functional/') and path.endswith('.py') and (ROOT / path).exists():
            if Path(path).name != 'test_runner.py' and not Path(path).parent.name == 'test_framework':
                add(functional, Path(path).name)
        for t in targets:
            kind, _, arg = t.partition(':')
            if kind not in KINDS:
                raise SystemExit('ci/test_map.txt: unknown target %r (see change_plan.py --check)' % t)
            if kind == 'unit':
                for s in unit_suites(arg):
                    add(suites, s)
            elif kind == 'ctest':
                add(ctests, arg)
            elif kind == 'ctestdir':
                add(ctestdirs, arg)
            elif kind == 'functional':
                for name in functional_scripts(arg):
                    add(functional, name)
            elif kind == 'cmd':
                add(run_cmds, arg)
            elif kind == 'circuit':
                add(circuit, path)
        if explain:
            notes.append('# %s -> %s' % (path, ' '.join(targets)))

    for n in notes:
        print(n)
    if circuit:
        print('circuit ' + ' '.join(circuit))
    if suites:
        print('unit ' + ':'.join(suites))
    for c in ctests:
        print('ctest ^%s$' % c)
    for d in ctestdirs:
        print('ctestdir ' + d)
    if functional:
        print('functional ' + ' '.join(functional))
    for c in run_cmds:
        print('cmd %s %s' % (c, cmds[c]))


if __name__ == '__main__':
    main()
