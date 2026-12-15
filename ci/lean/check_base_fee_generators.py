#!/usr/bin/env python3
"""Check that the generated base-fee Lean modules match their generators.

Regenerates the three base-fee next-field modules in a scratch tree and compares them byte for byte
with the committed files. It also counts, per module, the columns named by symbol and the gate
references resolved by identity, and holds those counts in ci/lean/base_fee_generator_ledger.tsv so
that a generator that proves less fails as a narrowing, not as an ordinary diff.
A numbered column (`l <N>`) or a positional gate name (`gcN`) in generated code is an error.

Usage: check_base_fee_generators.py [--update] [--selftest]
  --update    accept a grown subject count into the ledger
  --selftest  run the negative controls of the patterns
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
LEDGER = os.path.join(ROOT, 'ci', 'lean', 'base_fee_generator_ledger.tsv')
DRIVER = 'formal/tools/gen_base_fee_next_field_proof.py'
OUTPUTS = [
    'formal/Specie/Block/ExtractedBaseFeeNextProof.lean',
    'formal/Specie/Block/BaseFeeNextSeam.lean',
    'formal/Specie/Block/ExtractedBaseFeeNextFieldProof.lean',
]
READONLY_SPECIE = ['formal/Specie/Gen/AirColumnSymbols.lean']

NUM_COL = re.compile(r'(?<![A-Za-z0-9_])(l|hcanon)\s+(\d+)(?![0-9])')
SYM_COL = re.compile(r'(?<![A-Za-z0-9_])(l|hcanon)\s+(c_[A-Za-z0-9_]+)')
# The lookbehind must reject `o`, or every identity gate `ogcN` would count as a positional `gcN`.
POS_GATE = re.compile(r'(?<![A-Za-z0-9_o])gc(\d+)(?![0-9])')
ID_GATE = re.compile(r'(?<![A-Za-z0-9_])ogc(\d+)(?![0-9])')


def code_lines(text):
    """Returns the lines of a Lean file that are not `--` comment lines."""
    return [ln for ln in text.split('\n') if not ln.lstrip().startswith('--')]


def counts(text):
    """Counts numbered columns, symbol columns, positional gates and identity gates in code."""
    code = '\n'.join(code_lines(text))
    return {
        'numbered_cols': len(NUM_COL.findall(code)),
        'symbol_cols': len(SYM_COL.findall(code)),
        'positional_gates': len(POS_GATE.findall(code)),
        'identity_gates': len(ID_GATE.findall(code)),
    }


PROBE = """
-- gc999 in a comment is the gate map talking, not a reference
  have h0 : ogc0 l n lp np pub_ = 0 := by unfold ogc0; exact lift_bool _ (hcanon c_BFN_BB) m0
  have b : x = l c_BFN_BB_7 := rfl
  have c : w = l c_BFN_BB_9 := rfl
  have stale : y = l 5060 := rfl
  have older : z = hcanon 5061 := rfl
  have worst : gc17 l n lp 8 pub_ 90 = 0 := rfl
"""


def parse_control():
    """Returns problems if the patterns fail to read their own probe text as expected."""
    c = counts(PROBE)
    want = {'numbered_cols': 2, 'symbol_cols': 3, 'positional_gates': 1, 'identity_gates': 2}
    bad = [f'{k}: read {c[k]}, probe holds {v}' for k, v in want.items() if c[k] != v]
    if bad:
        return ['PARSE CONTROL: the patterns no longer read this gate\'s own probe text — ' + '; '.join(bad)]
    return []


def read_ledger():
    def base(k):
        k = os.path.basename(k)
        if k.endswith('.lean') and '.' in k[:-5]:
            k = k.split('.')[-2] + '.lean'
        return k
    rows = {}
    if not os.path.exists(LEDGER):
        return rows
    for line in open(LEDGER, encoding='utf-8'):
        line = line.rstrip('\n')
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split('\t')
        rows[base(f[0])] = {'symbol_cols': int(f[1]), 'identity_gates': int(f[2])}
    return rows


def write_ledger(now):
    with open(LEDGER, 'w', encoding='utf-8') as fh:
        fh.write('# The SUBJECT COUNTS of the generator-written base-fee modules: how many columns each one\n'
                 '# names by symbol and how many gate references each one resolves by identity. Held so that a\n'
                 '# generator change which proves LESS fails as a NARROWING instead of arriving as a byte diff\n'
                 '# that reads "regenerate and commit it". Fail-closed both ways: a decrease fails outright, an\n'
                 '# increase needs `--update` because a bigger set may be a DIFFERENT set plus extras.\n'
                 '# file\tsymbol_cols\tidentity_gates\n')
        path_of = {os.path.basename(r): r for r in OUTPUTS}
        for k in sorted(now):
            fh.write(f'{path_of.get(k, k)}\t{now[k]["symbol_cols"]}\t{now[k]["identity_gates"]}\n')


def regenerate():
    """Runs the generators in a scratch tree and returns each output module's text."""
    tmp = tempfile.mkdtemp(prefix='bfn-regen-')
    try:
        os.makedirs(os.path.join(tmp, 'formal', 'Specie'))
        for rel in ('formal/extracted', 'formal/tools', 'ci'):
            os.symlink(os.path.join(ROOT, rel), os.path.join(tmp, rel))
        for rel in READONLY_SPECIE:
            os.makedirs(os.path.dirname(os.path.join(tmp, rel)), exist_ok=True)
            os.symlink(os.path.join(ROOT, rel), os.path.join(tmp, rel))
        for rel in OUTPUTS:
            os.makedirs(os.path.dirname(os.path.join(tmp, rel)), exist_ok=True)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
        p = subprocess.run([sys.executable, DRIVER], cwd=tmp, env=env,
                           capture_output=True, text=True)
        if p.returncode != 0:
            tail = (p.stderr or p.stdout).strip().split('\n')[-6:]
            raise RuntimeError(f'the generators failed (rc {p.returncode}):\n    ' + '\n    '.join(tail))
        out = {}
        for rel in OUTPUTS:
            path = os.path.join(tmp, rel)
            if not os.path.exists(path):
                raise RuntimeError(f'the generators wrote no {rel}')
            out[rel] = open(path, encoding='utf-8').read()
        return out
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument('--update', action='store_true', help='accept a GROWN subject count into the ledger')
    ap.add_argument('--selftest', action='store_true')
    args = ap.parse_args(argv)

    if args.selftest:
        return selftest()

    probs = list(parse_control())

    try:
        produced = regenerate()
    except RuntimeError as e:
        print(f'base-fee generators: {e}')
        return 1

    now = {}
    for rel, text in produced.items():
        base = os.path.basename(rel)
        committed_path = os.path.join(ROOT, rel)
        committed = open(committed_path, encoding='utf-8').read() if os.path.exists(committed_path) else None
        c = counts(text)
        now[base] = c

        if committed is None:
            probs.append(f'{base}: the committed module is MISSING')
        elif committed != text:
            probs.append(f'{base}: the committed text is NOT what its generator produces — regeneration '
                         f'differs. Check whether the generator NARROWED before committing the diff '
                         f'(committed {len(committed)} bytes, generated {len(text)})')
        if c['numbered_cols']:
            probs.append(f'{base}: {c["numbered_cols"]} column(s) still NUMBERED (`l <N>` / `hcanon <N>`); '
                         f'the generator must emit the symbol')
        if c['positional_gates']:
            probs.append(f'{base}: {c["positional_gates"]} POSITIONAL gate name(s) (`gcN`) in code; positional gate pinned '
                         f'these to `ogcN` and the generator must emit that')

    ledger = read_ledger()
    if args.update:
        write_ledger(now)
        print(f'base-fee generators: ledger updated for {len(now)} module(s)')
        return 0
    for base, c in sorted(now.items()):
        was = ledger.get(base)
        if was is None:
            probs.append(f'{base}: no ledger row — add it with --update after reading the counts '
                         f'({c["symbol_cols"]} symbol column(s), {c["identity_gates"]} identity gate ref(s))')
            continue
        for key, what in (('symbol_cols', 'symbol column reference(s)'),
                          ('identity_gates', 'identity gate reference(s)')):
            if c[key] < was[key]:
                probs.append(f'{base}: NARROWED — {c[key]} {what}, down from the ledgered {was[key]}. The '
                             f'generator proves LESS than it did; this is not a refresh')
            elif c[key] > was[key]:
                probs.append(f'{base}: {c[key]} {what}, up from the ledgered {was[key]} — deliberate? '
                             f're-run with --update (a bigger set may be a DIFFERENT set plus extras)')
    for base in sorted(set(ledger) - set(now)):
        probs.append(f'{base}: ledgered but no longer produced by the generators')

    for p in probs:
        print(f'  BAD  {p}')
    total_sym = sum(c['symbol_cols'] for c in now.values())
    total_id = sum(c['identity_gates'] for c in now.values())
    print(f'base-fee generators: {len(now)} module(s) regenerate byte-identical, '
          f'{total_sym} column(s) named by symbol, {total_id} gate ref(s) resolved by identity, '
          f'0 numbered, 0 positional — {len(probs)} problem(s)' if not probs else
          f'base-fee generators: {len(probs)} problem(s)')
    return 1 if probs else 0


def selftest():
    """Runs negative controls showing the patterns and the parse control catch blind patterns."""
    bad = 0

    def ck(name, got, want):
        nonlocal bad
        if got == want:
            print(f'  ok   {name}')
        else:
            print(f'  FAIL {name}: got {got!r}, want {want!r}')
            bad += 1

    ck('the probe parses as written', parse_control(), [])
    ck('a comment\'s gc is not a reference', counts('-- gc1 gc2 gc3')['positional_gates'], 0)
    ck('a code gc IS a reference', counts('  exact gc1 l n')['positional_gates'], 1)
    ck('ogc is never read as gc', counts('  exact ogc7 l n')['positional_gates'], 0)
    ck('  and ogc is read as identity', counts('  exact ogc7 l n')['identity_gates'], 1)
    ck('`l 5060` is a numbered column', counts('  x = l 5060')['numbered_cols'], 1)
    ck('`hcanon 5060` is too', counts('  exact hcanon 5060')['numbered_cols'], 1)
    ck('`lp 8` is not a column', counts('  have h : lp 8 = 1')['numbered_cols'], 0)
    ck('`pub_ 90` is not a column', counts('  x = pub_ 90')['numbered_cols'], 0)
    ck('a symbol is not numbered', counts('  x = l c_BFN_BB')['numbered_cols'], 0)
    ck('  and counts as a symbol', counts('  x = l c_BFN_BB')['symbol_cols'], 1)
    ck('`hcanon c_X` counts too', counts('  exact hcanon c_BFN_BB')['symbol_cols'], 1)
    saved = globals()['NUM_COL']
    try:
        globals()['NUM_COL'] = re.compile(r'(?!x)x')
        ck('a blind column pattern fails the control', len(parse_control()), 1)
    finally:
        globals()['NUM_COL'] = saved
    saved = globals()['POS_GATE']
    try:
        globals()['POS_GATE'] = re.compile(r'(?!x)x')
        ck('a blind gate pattern fails the control', len(parse_control()), 1)
    finally:
        globals()['POS_GATE'] = saved
    print(f'selftest: {bad} failure(s)')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
