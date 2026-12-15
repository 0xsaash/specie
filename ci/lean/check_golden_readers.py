#!/usr/bin/env python3
"""Check that every tool reading an identity golden translates its symbolic columns.

An identity golden is a table of gate identities whose expressions name columns symbolically
(`c_NAME` / `w_NAME`). Tools that compare those expressions against numbered data must translate
them first, or every comparison resolves nothing. This check enumerates the tools in this directory
that can reach a golden, requires each to be declared in READERS with the fields it reads, and
for each tool that reads the expression, loads two goldens (one per column space) and fails if
a symbolic column survives.
The selftest mutates the tree (an undeclared reader, a reader that stops translating) and
checks each mutation is caught, restoring files byte-exact.

Usage: check_golden_readers.py [--selftest]
"""

import importlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
EX = os.path.join(ROOT, 'formal', 'extracted')
sys.path.insert(0, HERE)

REACHES = re.compile(r"gate_identities|\['golden'\]|\[\"golden\"\]|\.get\('golden'\)")

LEFTOVER = re.compile(r"\(\s*[ln]\s+[cw]_[A-Za-z0-9_]+\s*\)")

SAMPLE = 'block_tx24_tx_sums_gate_identities.tsv'
WORK = 'work24_gate_identities.tsv'

READERS = {
    'check_derived_gates.py': ('expression', 'golden_rows',
        'resolves each alias against the region constraint dump and the hand-gate text'),
    'check_identity_defs.py': ('expression', 'load_golden',
        'checks the generated `ogcN` definitions against the golden, and REFUSES a row that still '
        'names a main-trace column by number'),
    'gen_gate_identities.py': ('expression', 'existing_identities',
        'carries aliases forward by matching the committed expression; a miss REFUSES to write, so '
        'an untranslated read reports every alias as a vanished constraint'),
    'reconcile_gate_identities.py': ('expression', 'load_golden',
        'reads a column out of the expression to anchor a new definition'),
    'lift_regions.py': ('expression', 'load_identities',
        'selects the gates a generated lift must cover, by expression'),
    'premise_transpose_control.py': ('expression', 'golden_rows',
        'simulates a transpose: resolves the golden against the module gate bodies it rewrites'),
    'check_premise_obligations.py': ('alias-only', None,
        'reads alias and ROLE from the op_selectors golden; never the expression'),
    'rename_to_identities.py': ('alias-only', None,
        'maps alias spellings onto consumers; reads field 0 only'),
    'check_no_positional_refs.py': ('prose only', None,
        'names a golden in its advice text; reads none'),
    'colsym.py': ('is the translation', None,
        'derives each golden SPACE and holds desym/symize; the one place the mapping lives'),
    'check_golden_readers.py': ('is this gate', None,
        'names the golden it probes each loader with; an enumerator that omitted itself would be '
        'reporting on a set it is not in'),
}


def enumerated():
    out = set()
    for fn in sorted(os.listdir(HERE)):
        if not fn.endswith('.py'):
            continue
        if REACHES.search(open(os.path.join(HERE, fn), encoding='utf-8').read()):
            out.add(fn)
    return out


def call_loader(fn, loader, golden):
    """Try each known golden-path convention on a tool's loader and return (rows, error)."""
    mod = importlib.import_module(fn[:-3])
    f = getattr(mod, loader, None)
    if f is None:
        return None, f'declares loader `{loader}`, which the module does not define'
    import colsym
    space = colsym.golden_spaces()[golden]
    for args in ((golden,), (os.path.join(EX, golden),), (golden, space),
                 (os.path.join(EX, golden), space)):
        try:
            rows = f(*args)
        # A loader given a basename where it wants a full path returns empty instead of raising,
        # so an empty result means a wrong convention, never an answer.
        except (TypeError, FileNotFoundError, KeyError):
            continue
        if texts(rows):
            return rows, None
    return None, (f'loader `{loader}` returned nothing under every known golden-path convention, '
                  f'so this gate cannot see what it reads')


def texts(rows):
    """Extract the expression strings from whatever shape a loader returns."""
    if isinstance(rows, dict):
        vals = list(rows.values())
    else:
        vals = list(rows)
    out = []
    for v in vals:
        if isinstance(v, str):
            out.append(v)
        elif isinstance(v, (tuple, list)):
            out += [x for x in v if isinstance(x, str)]
    return out


def run():
    bad = 0
    found = enumerated()
    declared = set(READERS)
    for fn in sorted(found - declared):
        print(f'  {fn} can reach an identity golden but is not declared in '
              f'ci/lean/check_golden_readers.py -- say which fields it reads'); bad += 1
    for fn in sorted(declared - found):
        print(f'  {fn} is declared a golden reader but no longer names one; drop the entry'); bad += 1

    n_expr = 0
    for fn in sorted(declared & found):
        role, loader, _ = READERS[fn]
        if role != 'expression':
            continue
        n_expr += 1
        for golden in (SAMPLE, WORK):
            rows, err = call_loader(fn, loader, golden)
            if err:
                print(f'  {fn}: {err}'); bad += 1; break
            left = [t for t in texts(rows) if LEFTOVER.search(t)]
            if left:
                print(f'  {fn}: {loader}({golden}) returns {len(left)} expression(s) still naming a '
                      f'column symbol, e.g. {LEFTOVER.search(left[0]).group(0)} -- it does not '
                      f'translate, so every comparison against numbered data resolves nothing')
                bad += 1
                break
            if not texts(rows):
                print(f'  {fn}: {loader}({golden}) returned no expression at all'); bad += 1; break

    print(f'golden readers: {len(found)} tool(s) can reach an identity golden, {n_expr} read the '
          f'expression and translate it, {bad} bad')
    return 1 if bad else 0


CONTROLS = [
    ('a new reader is not declared', 'ci/lean/_ctl_new_reader.py',
     None, "GOLDEN = 'block_tx24_tx_sums_gate_identities.tsv'\n", 'is not declared'),
    ('a declared reader stops translating', 'ci/lean/lift_regions.py',
     'if role is None or r == role: out[alias] = colsym.desym(expr, space)',
     'if role is None or r == role: out[alias] = expr', 'does not translate'),
]


def selftest():
    import hashlib, shutil, tempfile
    if run() != 0:
        print('SELFTEST ABORTED: the tree does not pass before any mutation')
        return 1
    tmp = tempfile.mkdtemp(prefix='goldenreaderctl.')
    failed = 0
    for i, (label, rel, old, new, needle) in enumerate(CONTROLS):
        path = os.path.join(ROOT, rel)
        fresh = old is None
        if fresh:
            if os.path.exists(path):
                print(f'  CONTROL {i} "{label}": {rel} already exists; the control would clobber it')
                failed += 1
                continue
            orig, digest, backup = None, None, None
        else:
            orig = open(path, 'rb').read()
            digest = hashlib.sha256(orig).hexdigest()
            backup = os.path.join(tmp, f'{i}.{os.path.basename(rel)}')
            shutil.copyfile(path, backup)
            text = orig.decode()
            if text.count(old) != 1:
                print(f'  CONTROL {i} "{label}": anchor occurs {text.count(old)} time(s), expected 1 '
                      f'-- the control is DISARMED, not passing')
                failed += 1
                continue
        try:
            open(path, 'w').write(new if fresh else text.replace(old, new))
            r = subprocess.run([sys.executable, os.path.abspath(__file__)],
                               capture_output=True, text=True)
            if not (r.returncode != 0 and needle in (r.stdout + r.stderr)):
                print(f'  CONTROL {i} "{label}": rc={r.returncode}, expected a failure naming '
                      f'"{needle}"')
                failed += 1
        finally:
            if fresh:
                os.remove(path)
            else:
                shutil.copyfile(backup, path)
                if hashlib.sha256(open(path, 'rb').read()).hexdigest() != digest:
                    print(f'  CONTROL {i} "{label}": RESTORE WAS NOT BYTE-EXACT for {rel}')
                    failed += 1
    print(f'golden-reader controls: {len(CONTROLS)-failed}/{len(CONTROLS)} passed')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(selftest() if '--selftest' in sys.argv else run())
