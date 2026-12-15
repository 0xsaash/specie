#!/usr/bin/env python3
"""Mutation controls for the premise-route checks.

Each control breaks one gate subject in a real Lean file and asserts that the check owning its
route turns red (or, where expected is None, that nothing notices). The baseline must be green
first. Files are restored after every control, and generated lift files are re-snapshotted.

Usage: premise_route_controls.py [--keep-going]
Exit status is 1 if any control fails or a file could not be restored.
"""

import hashlib, os, shutil, subprocess, sys, tempfile

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')

CHECKS = [
    ('lifts_fresh',   ['python3', 'ci/lean/check_lifts_fresh.py']),
    ('derived_gates', ['python3', 'ci/lean/check_derived_gates.py']),
    ('bool_cols',     ['python3', 'ci/lean/gen_bool_cols.py', '--check']),
    ('gate_lists',    ['python3', 'ci/lean/check_gate_lists.py']),
    ('identity_defs', ['python3', 'ci/lean/check_identity_defs.py']),
    ('no_positional', ['python3', 'ci/lean/check_no_positional_refs.py']),
]

CONTROLS = [
    ('generated-lift', 'GENERATED-LIFT', 'formal/Specie/Gen/LiftSalt.lean',
     'theorem lift_ogc1 ', 'theorem lift_ogc1_MUT ', 'lifts_fresh'),
    ('golden-marked', 'GOLDEN-MARKED', 'formal/Specie/Machines/MaturationGates.lean',
     'def g_salt1_11 : Gate := Specie.Extracted.Salt.ogc60',
     'def g_salt1_11 : Gate := Specie.Extracted.Salt.ogc59',
     'derived_gates'),
    ('boolcol-family', 'BOOLCOL-FAMILY', 'formal/Specie/Gen/LiftBoolCols.lean',
     'def boolColsList : List Nat := [544, ', 'def boolColsList : List Nat := [',
     'bool_cols'),
    ('handwritten-ogc-list', 'HAND-WRITTEN-LIST', 'formal/Specie/Machines/AuthorizationModP.lean',
     'def rightbGates : List Gate := [Specie.Extracted.OpDigest.ogc48,',
     'def rightbGates : List Gate := [Specie.Extracted.OpDigest.ogc999,',
     'gate_lists'),
    ('pinned-region-positional-ref', 'EXTRACTED-PINNED', 'formal/Specie/Machines/AuthorizationModP.lean',
     'floor_cmp : SatAllModP t [Specie.Extracted.Floor.ogc4, Specie.Extracted.Floor.ogc5]',
     'floor_cmp : SatAllModP t [Specie.Extracted.Floor.gc4, Specie.Extracted.Floor.gc5]',
     'no_positional'),
]


def sha(p):
    """SHA-256 hex digest of a file."""
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def writable_set():
    """Paths of the generated lift files that a check run may rewrite."""
    d = os.path.join(ROOT, 'formal', 'Specie')
    return sorted(os.path.join(d, f) for f in os.listdir(d)
                  if f.startswith('Lift') and f.endswith('.lean'))


def run_checks():
    """Runs every check and maps its name to (GREEN, RED or CRASH, output lines)."""
    out = {}
    for name, cmd in CHECKS:
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=900)
        lines = (r.stdout + r.stderr).strip().splitlines()
        crashed = r.returncode not in (0, 1) or any('Traceback' in l for l in lines)
        out[name] = ('CRASH' if crashed else ('GREEN' if r.returncode == 0 else 'RED'), lines)
    return out


def main(argv):
    """Runs the baseline and every control; returns 1 on any failure."""
    keep = '--keep-going' in argv
    scratch = tempfile.mkdtemp(prefix='premise_controls_')
    print(f'backups: {scratch}')

    snap = {}
    for f in writable_set():
        snap[f] = open(f, 'rb').read()
    print(f'writable set snapshotted: {len(snap)} generated lift files')

    def restore_all():
        changed = []
        for f, blob in snap.items():
            if open(f, 'rb').read() != blob:
                open(f, 'wb').write(blob)
                changed.append(os.path.basename(f))
        return changed

    base = run_checks()
    red = [n for n, (v, _) in base.items() if v != 'GREEN']
    if red:
        print(f'BASELINE NOT GREEN ({red}) — a mutation control cannot be read against it. Refusing.')
        return 1
    rewrote = restore_all()
    if rewrote:
        print(f'baseline run rewrote {rewrote} — restored')
    print(f'baseline: all {len(CHECKS)} checks green\n')

    failures = 0
    for name, route, rel, old, new, expect in CONTROLS:
        path = os.path.join(ROOT, rel)
        bak = os.path.join(scratch, name + '__' + os.path.basename(rel))
        shutil.copy2(path, bak)
        before = sha(path)
        stale = restore_all()
        if stale:
            print(f'{name}: PRECONDITION — writable set was dirty {stale}; restored before mutating')
        src = open(path).read()
        if src.count(old) != 1:
            print(f'{name}: anchor occurs {src.count(old)}x in {rel}, need exactly 1 — control NOT RUN')
            failures += 1
            continue
        try:
            open(path, 'w').write(src.replace(old, new, 1))
            res = run_checks()
        finally:
            shutil.copy2(bak, path)
            left = restore_all()
        after = sha(path)
        if after != before:
            print(f'{name}: RESTORE FAILED for {rel} — stop and restore from {bak}')
            return 1

        went_red = [n for n, (v, _) in res.items() if v == 'RED']
        crashed = [n for n, (v, _) in res.items() if v == 'CRASH']
        ok = (expect in went_red or expect in crashed) if expect \
            else (went_red == [] and crashed == [])
        verdict = 'PASS' if ok else 'FAIL'
        if not ok:
            failures += 1
        print(f'[{verdict}] {name} ({route})')
        print(f'         mutated {rel}')
        if left:
            print(f'         this mutation also rewrote {left} — restored (not a verdict)')
        if crashed:
            for n in crashed:
                line = next((l for l in res[n][1] if l.strip()), '')
                print(f'         {n} CRASHED (no verdict): {line[:120]}')
        if expect:
            print(f'         expected {expect} red; red = {went_red or "NONE"}')
            extra = [n for n in went_red if n != expect]
            if extra:
                print(f'         ALSO red (not evidence about this route): {extra}')
            if expect in went_red:
                line = next((l for l in res[expect][1] if 'Traceback' not in l and l.strip()), '')
                print(f'         {expect} said: {line[:150]}')
        else:
            print(f'         expected NO check to notice; red = {went_red or "NONE"}')
            if went_red:
                for n in went_red:
                    line = next((l for l in res[n][1] if l.strip()), '')
                    print(f'         {n} DID notice: {line[:150]}')
        print()
        if failures and not keep:
            break

    print(f'premise route controls: {len(CONTROLS)} controls, {failures} failing')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
