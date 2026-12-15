#!/usr/bin/env python3
"""Check that the committed column builder is what the generator emits today, byte for byte.

formal/Specie/Machines/ColBuilder.lean holds absolute column numbers and positional gate bodies,
which is safe only while the file is regenerated from the AIR. If it drifts, the numbers name
columns that have moved and the faithfulness theorems compare against gates that do not exist,
yet everything still compiles. Regenerate-and-compare is the check that notices.

A difference means either the AIR changed and the builder must be regenerated and its proofs
re-checked, or the committed file was edited by hand, which it must never be.
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
COMMITTED = os.path.join(ROOT, 'formal', 'Specie', 'Machines/ColBuilder.lean')
GEN = os.path.join(HERE, 'gen_col_builder.py')

if not os.path.exists(COMMITTED):
    sys.exit(f'col-builder freshness: {COMMITTED} is missing — the generator has output nothing to compare')

with tempfile.TemporaryDirectory() as d:
    fresh = os.path.join(d, 'Machines/ColBuilder.lean')
    os.makedirs(os.path.dirname(fresh), exist_ok=True)
    r = subprocess.run([sys.executable, GEN, '--out', fresh], capture_output=True, text=True, cwd=ROOT)
    if r.returncode != 0:
        sys.exit(f'col-builder freshness: the generator FAILED, so nothing was compared\n{r.stdout}\n{r.stderr}')
    a = open(COMMITTED, encoding='utf-8').read()
    b = open(fresh, encoding='utf-8').read()

if a != b:
    la, lb = a.splitlines(), b.splitlines()
    first = next((i for i in range(min(len(la), len(lb))) if la[i] != lb[i]), min(len(la), len(lb)))
    print('col-builder freshness: the committed module is NOT what the generator emits')
    print(f'  committed {len(la)} line(s), regenerated {len(lb)} line(s); first difference at line {first + 1}')
    print(f'  committed: {la[first][:140] if first < len(la) else "(end of file)"}')
    print(f'  regenerated: {lb[first][:140] if first < len(lb) else "(end of file)"}')
    print('  Regenerate with ci/lean/gen_col_builder.py and re-check the proofs; never edit the module.')
    sys.exit(1)

n = sum(1 for l in a.splitlines() if l.startswith('def c') and not l.startswith('def col'))
d = sum(1 for l in a.splitlines() if l.startswith('theorem decomp_c'))
t = sum(1 for l in a.splitlines() if l.startswith('theorem sat_c'))
print(f'col-builder freshness: regenerates byte-identical — {n} column definition(s), '
      f'{d} faithfulness theorem(s), {t} satisfaction theorem(s), 0 problem(s)')
