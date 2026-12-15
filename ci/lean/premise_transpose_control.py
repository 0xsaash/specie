#!/usr/bin/env python3
"""Check that gate identity pins survive reordering and reject changed expressions.

Reordering an extracted region must preserve each alias's expression even when its
position changes. Changing a consumed expression must break identity resolution.
Control A rotates the gate bodies of the floor region and expects every identity to still
resolve to one gate with all checks green. B1 perturbs one expression and expects its
identity to become unresolvable. B2 alters an alias definition and expects identity_defs red.
Files are restored after each step. Exit status is 1 if any assertion fails.
"""

import json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')
sys.path.insert(0, HERE)
import colsym

CHECKS = [
    ('lifts_fresh',   ['python3', 'ci/lean/check_lifts_fresh.py']),
    ('derived_gates', ['python3', 'ci/lean/check_derived_gates.py']),
    ('bool_cols',     ['python3', 'ci/lean/gen_bool_cols.py', '--check']),
    ('gate_lists',    ['python3', 'ci/lean/check_gate_lists.py']),
    ('identity_defs', ['python3', 'ci/lean/check_identity_defs.py']),
    ('no_positional', ['python3', 'ci/lean/check_no_positional_refs.py']),
]
GATE_DEF = re.compile(r'^def (gc\d+) (\(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := )(.*)$', re.M)
ALIAS_DEF = re.compile(r'^def (ogc\d+) (\(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := )(.*)$', re.M)
MAP = json.load(open(os.path.join(HERE, 'gate_identity_regions.json')))


def region_files(region):
    """Returns the extracted module, golden file and golden text paths for a region."""
    import lift_regions
    spec = MAP[region]
    txt = lift_regions.REGIONS[region][0]
    return (os.path.join(ROOT, spec['lean']),
            os.path.join(ROOT, 'formal', 'extracted', spec['golden']),
            os.path.join(ROOT, 'formal', 'extracted', txt))


def golden_rows(path):
    """Reads (alias, role, expression) rows from a golden, with column names desymbolized."""
    space = colsym.golden_spaces()[os.path.basename(path)]
    out = []
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        alias, role, expr = line.rstrip('\n').split('\t')
        out.append((alias, role, colsym.desym(expr, space)))
    return out


def gate_bodies(lean_path):
    """Maps each gcN gate name in a Lean module to its body expression."""
    return {m.group(1): m.group(3) for m in GATE_DEF.finditer(open(lean_path).read())}


def resolve(expr, bodies):
    """Returns the gates whose body is exactly the given expression."""
    return sorted(g for g, b in bodies.items() if b == expr)


def writable_set():
    """Paths of the generated lift files that a check run may rewrite."""
    d = os.path.join(ROOT, 'formal', 'Specie')
    return [os.path.join(d, f) for f in os.listdir(d) if f.startswith('Lift') and f.endswith('.lean')]


def run_checks():
    """Runs every check and maps its name to (GREEN, RED or CRASH, output lines)."""
    out = {}
    for name, cmd in CHECKS:
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=1800)
        lines = (r.stdout + r.stderr).strip().splitlines()
        crashed = r.returncode not in (0, 1) or any('Traceback' in l for l in lines)
        out[name] = ('CRASH' if crashed else ('GREEN' if r.returncode == 0 else 'RED'), lines)
    return out


def rewrite_text_bodies(txt_path, fn):
    """Applies fn to the ordered gate lines of a region golden text."""
    lines = open(txt_path).read().split('\n')
    gi = [i for i, l in enumerate(lines) if l.startswith('(')]
    for i, b in zip(gi, fn([lines[i] for i in gi])):
        lines[i] = b
    open(txt_path, 'w').write('\n'.join(lines))


def rewrite_bodies(lean_path, fn):
    """Applies fn to the ordered gate bodies, keeping each gcN header in place."""
    src = open(lean_path).read()
    ms = list(GATE_DEF.finditer(src))
    new = fn([m.group(3) for m in ms])
    assert len(new) == len(ms)
    for m, b in zip(reversed(ms), reversed(new)):
        src = src[:m.start()] + f'def {m.group(1)} {m.group(2)}{b}' + src[m.end():]
    open(lean_path, 'w').write(src)


def main(argv):
    """Runs controls A, B1 and B2 against the floor region; returns 1 on any failure."""
    REGION = 'floor'
    LEAN, GOLDEN, TXT = region_files(REGION)
    snap = {p: open(p, 'rb').read() for p in [LEAN, TXT] + writable_set()}
    bak = tempfile.mkdtemp(prefix='premise_identity_')
    for p in snap:
        shutil.copy2(p, os.path.join(bak, os.path.basename(p)))
    print(f'backups: {bak}')

    def restore():
        changed = []
        for p, blob in snap.items():
            if open(p, 'rb').read() != blob:
                open(p, 'wb').write(blob)
                changed.append(os.path.basename(p))
        return changed

    rows = golden_rows(GOLDEN)
    base_bodies = gate_bodies(LEAN)
    base = run_checks()
    red = [n for n, (v, _) in base.items() if v != 'GREEN']
    if red:
        print(f'BASELINE NOT GREEN ({red}) — refusing'); return 1
    print(f'baseline: all 6 checks green; {REGION} has {len(rows)} pinned identities over '
          f'{len(base_bodies)} gates\n')

    pre = {a: resolve(e, base_bodies) for a, _r, e in rows}
    if any(len(v) != 1 for v in pre.values()):
        print(f'BASELINE identities do not resolve uniquely: '
              f'{ {a: v for a, v in pre.items() if len(v) != 1} } — refusing')
        return 1

    failures = 0

    rot = lambda bs: [bs[-1]] + bs[:-1]
    try:
        rewrite_bodies(LEAN, rot)
        rewrite_text_bodies(TXT, rot)
        rot_bodies = gate_bodies(LEAN)
        post = {a: resolve(e, rot_bodies) for a, _r, e in rows}
        run_checks()
        res = run_checks()
    finally:
        left = restore()
    unresolved = {a: v for a, v in post.items() if len(v) != 1}
    moved = [a for a in pre if pre[a] != post.get(a)]
    got_red = sorted(n for n, (v, _) in res.items() if v == 'RED')
    crashed = sorted(n for n, (v, _) in res.items() if v == 'CRASH')
    okA = not unresolved and len(moved) == len(rows) and not got_red and not crashed
    failures += 0 if okA else 1
    print(f'[{"PASS" if okA else "FAIL"}] A. reordering preserves every alias\'s expression')
    print(f'        all {len(rows)} identities still resolve to exactly one gate: '
          f'{"yes" if not unresolved else f"NO — {unresolved}"}')
    print(f'        positions moved for {len(moved)} of {len(rows)} (a rotation moves every one)')
    print(f'        gate checks RED {got_red or "NONE"}, CRASH {crashed or "NONE"} '
          f'(green is correct: the consumed name is the expression, not the slot)')
    if left:
        print(f'        restored: {left}')
    print()

    victim = rows[0][0]
    try:
        tgt = pre[victim][0]
        rewrite_bodies(LEAN, lambda bs: [
            (b.replace('(1)', '(2)', 1) if g == tgt else b)
            for g, b in zip(sorted(gate_bodies(LEAN), key=lambda s: int(s[2:])), bs)])
        bad_bodies = gate_bodies(LEAN)
        after = resolve(dict((a, e) for a, _r, e in rows)[victim], bad_bodies)
    finally:
        restore()
    okB1 = after == []
    failures += 0 if okB1 else 1
    print(f'[{"PASS" if okB1 else "FAIL"}] B1. a changed EXPRESSION makes its identity unresolvable')
    print(f'        {victim} resolved to {pre[victim]} before; after the edit: {after or "NOTHING"} '
          f'(the extractor fails closed on exactly this)')
    print()

    try:
        src = open(LEAN).read()
        m = ALIAS_DEF.search(src)
        assert m, 'no `def ogcN` in the pinned module'
        open(LEAN, 'w').write(src[:m.start()] +
                              f'def {m.group(1)} {m.group(2)}{m.group(3).replace("(1)", "(2)", 1)}' +
                              src[m.end():])
        resB = run_checks()
    finally:
        restore()
    redB = sorted(n for n, (v, _) in resB.items() if v == 'RED')
    okB2 = 'identity_defs' in redB
    failures += 0 if okB2 else 1
    print(f'[{"PASS" if okB2 else "FAIL"}] B2. a changed ALIAS DEFINITION is caught')
    print(f'        mutated {m.group(1)}; expected identity_defs RED, got RED {redB or "NONE"}')
    if okB2:
        line = next((l for l in resB['identity_defs'][1] if l.strip()), '')
        print(f'        identity_defs said: {line[:140]}')
    print()

    print(f'premise identity controls: 3 assertions, {failures} failing')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
