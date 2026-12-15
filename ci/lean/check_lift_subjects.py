#!/usr/bin/env python3
"""Compare generated field-lift subject sets with the committed ledger.

Each region of lift_regions.py generates a Lean lift module with one `theorem lift_<gate>` per
subject gate. The ledger lift_subjects.tsv records the distinct subject count per region. A lower
count means the lift narrowed (it still compiles but proves less); a higher count must be reviewed.
Lift modules outside the region registry must be declared in NOT_A_REGION_LIFT.

Usage: check_lift_subjects.py [--root DIR] [--ledger FILE] [--selftest | --update]
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LEDGER = os.path.join(HERE, 'lift_subjects.tsv')

# Aggregating theorems such as `lift_chunk0` and `lift_all` deliberately do not match.
SUBJECT = re.compile(r'^theorem lift_((?:o|pin_)?gc\d+|oid_[a-z0-9_]+) ', re.M)

NOT_A_REGION_LIFT = {
    'Machines/LiftCore.lean':      'handwritten lift infrastructure (`mul_liftable`, `bounded_liftable`, `Canon`/`Bools`), imported by every generated lift; it has no region and no subjects',
    'Machines/LiftRailSeeds.lean': 'handwritten: the rail seed lifts, proved directly rather than generated from a region',
    'Gen/LiftBoolCols.lean':  'generated, but it is the BOOLEAN COLUMN table the lifts consume, not a lift of a region',
}


def regions(root):
    """Map each region to its lift module path relative to formal/."""
    sys.path.insert(0, os.path.join(root, 'ci', 'lean'))
    for m in ('lift_regions',):
        if m in sys.modules:
            del sys.modules[m]
    import lift_regions
    sys.path.pop(0)
    return {r: spec[3] for r, spec in lift_regions.REGIONS.items()}


def subjects(path):
    with open(path) as fh:
        return set(SUBJECT.findall(fh.read()))


def measure(root):
    """Count subjects per region's lift module and list the Lift*.lean files present."""
    out = {}
    for r, lf in regions(root).items():
        p = os.path.join(root, 'formal', lf)
        out[r] = (lf, len(subjects(p)) if os.path.exists(p) else None)
    present = {f for dp, _, fns in os.walk(os.path.join(root, 'formal', 'Specie'))
               for f in fns if f.startswith('Lift') and f.endswith('.lean')}
    return out, present


def read_ledger(path):
    rows = {}
    with open(path) as fh:
        for line in fh:
            if line.startswith('#') or not line.strip():
                continue
            r, lf, n = line.rstrip('\n').split('\t')
            rows[r] = (lf, int(n))
    return rows


def write_ledger(path, meas):
    with open(path, 'w') as fh:
        fh.write('# DISTINCT LIFT SUBJECTS PER REGION, held by ci/lean/check_lift_subjects.py.\n'
                 '# A DECREASE is a narrowing: the lift still generates and still compiles while proving\n'
                 '# strictly less. Regenerate with --update only when the change is intended.\n'
                 '# columns: region\tlift module (under formal/)\tdistinct subjects\n')
        for r in sorted(meas):
            lf, n = meas[r]
            fh.write(f'{r}\t{lf}\t{n}\n')


def check(root, ledger_path):
    meas, present = measure(root)
    want = read_ledger(ledger_path)
    bad = 0
    total = 0
    for r in sorted(set(want) | set(meas)):
        if r not in meas:
            print(f'  FAIL  {r}: ledgered but no longer a region in lift_regions.py — a lift cannot be '
                  f'deleted into green')
            bad += 1
            continue
        lf, got = meas[r]
        if r not in want:
            print(f'  FAIL  {r} ({lf}): a region with no ledger row — run --update deliberately, after '
                  f'checking the count is the one you meant')
            bad += 1
            continue
        wlf, wn = want[r]
        if got is None:
            print(f'  FAIL  {r}: {lf} does not exist, but the ledger holds {wn} subject(s) for it')
            bad += 1
            continue
        total += got
        if lf != wlf:
            print(f'  FAIL  {r}: lift module moved {wlf} -> {lf}; the ledger row names a different file')
            bad += 1
        elif got < wn:
            print(f'  FAIL  {r}: {lf} proves {got} subject(s), ledger says {wn} — THE LIFT NARROWED. '
                  f'{wn - got} gate(s) that this region used to lift over ℤ are no longer lifted. This is '
                  f'the LiftAuthPath 266->95 failure: it regenerates cleanly and reports success.')
            bad += 1
        elif got > wn:
            print(f'  FAIL  {r}: {lf} proves {got} subject(s), ledger says {wn}. More is not automatically '
                  f'better — the set may differ, not just grow. Raise it with --update once checked.')
            bad += 1
    unaccounted = present - {os.path.basename(lf) for lf, _ in meas.values()} - {os.path.basename(k) for k in NOT_A_REGION_LIFT}
    for f in sorted(unaccounted):
        print(f'  FAIL  formal/Specie/{f}: a Lift module in neither the region registry nor '
              f'NOT_A_REGION_LIFT — declare it, with the reason')
        bad += 1
    if total == 0:
        print('  FAIL  VACUOUS: 0 subjects counted across every region — the theorem spelling changed and '
              'this gate is comparing nothing')
        bad += 1
    print(f'lift subjects: {len(meas)} region(s), {total} subject(s), {bad} problem(s)')
    return 1 if bad else 0


def selftest(root):
    """Plant one defect at a time in a copy of the tree and require the gate to fail on each."""
    rc = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = os.path.join(tmp, 'tree')
        os.makedirs(work)
        for sub in ('ci/lean', 'formal/Specie'):
            os.makedirs(os.path.join(work, sub), exist_ok=True)
        for f in os.listdir(os.path.join(root, 'ci', 'lean')):
            if f.endswith('.py') or f.endswith('.json') or f.endswith('.tsv'):
                shutil.copy2(os.path.join(root, 'ci', 'lean', f), os.path.join(work, 'ci', 'lean', f))
        for dp, _, fns in os.walk(os.path.join(root, 'formal', 'Specie')):
            for f in fns:
                if f.startswith('Lift') and f.endswith('.lean'):
                    rel = os.path.relpath(os.path.join(dp, f), os.path.join(root, 'formal', 'Specie'))
                    os.makedirs(os.path.dirname(os.path.join(work, 'formal', 'Specie', rel)), exist_ok=True)
                    shutil.copy2(os.path.join(dp, f), os.path.join(work, 'formal', 'Specie', rel))
        led = os.path.join(work, 'ci', 'lean', 'lift_subjects.tsv')

        def run():
            p = subprocess.run([sys.executable, os.path.abspath(__file__), '--root', work,
                                '--ledger', led], capture_output=True, text=True)
            return p.returncode, p.stdout

        base, out = run()
        if base != 0:
            print(f'  SELFTEST-FAILED the untouched copy is already RED:\n{out}')
            return 1
        print('  ok   the untouched copy passes')

        victim = os.path.join(work, 'formal', 'Specie', 'Gen/LiftAuthPath.lean')
        orig = open(victim).read()

        cut = re.sub(r'^theorem lift_((?:o|pin_)?gc\d+|oid_[a-z0-9_]+) ', 'theorem liftX_\\1 ', orig,
                     count=1, flags=re.M)
        open(victim, 'w').write(cut)
        rc1, out1 = run()
        ok1 = rc1 == 1 and 'THE LIFT NARROWED' in out1
        print(f'  {"ok  " if ok1 else "FAIL"} a narrowed lift is rejected AS a narrowing: rc={rc1}')
        rc += 0 if ok1 else 1

        open(victim, 'w').write(orig + '\ntheorem lift_ogc99999 : True := trivial\n')
        rc2, out2 = run()
        ok2 = rc2 == 1 and 'More is not automatically better' in out2
        print(f'  {"ok  " if ok2 else "FAIL"} an unledgered ADDITION is rejected too: rc={rc2}')
        rc += 0 if ok2 else 1

        open(victim, 'w').write(orig)
        os.rename(victim, victim + '.hidden')
        rc3, out3 = run()
        ok3 = rc3 == 1 and 'does not exist' in out3
        print(f'  {"ok  " if ok3 else "FAIL"} a DELETED lift module is rejected: rc={rc3}')
        rc += 0 if ok3 else 1
        os.rename(victim + '.hidden', victim)

        newf = os.path.join(work, 'formal', 'Specie', 'LiftBrandNew.lean')
        open(newf, 'w').write('-- a new lift nobody ledgered\n')
        rc4, out4 = run()
        ok4 = rc4 == 1 and 'NOT_A_REGION_LIFT' in out4
        print(f'  {"ok  " if ok4 else "FAIL"} an UNDECLARED new Lift module is rejected: rc={rc4}')
        rc += 0 if ok4 else 1
        os.remove(newf)

        back, outb = run()
        ok5 = back == 0
        print(f'  {"ok  " if ok5 else "FAIL"} the copy is green again once every control is undone: rc={back}')
        rc += 0 if ok5 else 1
        digest = subprocess.run(['sha256sum', victim], capture_output=True, text=True).stdout.split()[0]
        orig_digest = subprocess.run(['sha256sum', os.path.join(root, 'formal', 'Specie',
                                                                'Gen/LiftAuthPath.lean')],
                                     capture_output=True, text=True).stdout.split()[0]
        ok6 = digest == orig_digest
        print(f'  {"ok  " if ok6 else "FAIL"} the mutated module was restored byte-identically: {ok6}')
        rc += 0 if ok6 else 1
    return 1 if rc else 0


def main():
    argv = sys.argv[1:]
    root = os.path.abspath(os.path.join(HERE, '..', '..'))
    ledger = LEDGER
    if '--root' in argv:
        root = os.path.abspath(argv[argv.index('--root') + 1])
    if '--ledger' in argv:
        ledger = os.path.abspath(argv[argv.index('--ledger') + 1])
    if '--selftest' in argv:
        return selftest(root)
    if '--update' in argv:
        meas, _ = measure(root)
        for r, (lf, n) in meas.items():
            if n is None:
                print(f'refusing to write a ledger while {lf} ({r}) does not exist')
                return 2
        write_ledger(ledger, meas)
        print(f'lift subject ledger written: {len(meas)} region(s), {sum(n for _, n in meas.values())} subject(s)')
        return 0
    return check(root, ledger)


if __name__ == '__main__':
    sys.exit(main())
