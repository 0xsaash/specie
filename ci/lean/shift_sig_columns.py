#!/usr/bin/env python3
"""Usage: shift_sig_columns.py <delta> [--apply --from=<old block_tx24::WIDTH>]
                              [--exclude=File.lean,...] | --selftest

Shift handwritten WOTS column references in formal/Specie/*.lean by <delta> when the block trace
width changes. Default is a dry run; --apply rewrites files and updates the stamp
formal/extracted/sig_column_base.txt. --apply refuses unless --from matches the stamp, because the
shift is not idempotent. Only literals in column-read positions move; comments, byte lengths and
options do not, and in-range literals left unmoved are reported for review. Files that begin with
an auto-generated marker are skipped: regenerate them instead.
"""

import os, re, sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
STAMP = os.path.join(ROOT, 'formal', 'extracted', 'sig_column_base.txt')
SPECIE = os.path.join(ROOT, 'formal', 'Specie')
def _floor():
    try: return int(open(STAMP).read().split()[0])
    except Exception: return 5425
CEIL = 20_000
FLOOR = 5425

ACCESSORS = {'word': 2, 't.main': 1, 't.pp': 1, 'l': 0, 'n': 0, 'lp': 0, 'np': 0, 'boolColPos': 0}
CAP_MAIN = re.compile(r'\b[A-Z]\.(?:main|pp)\b')
FIELD_FORMS = [r'\b[A-Z]\.b(?P<col>\d{4,6})\b', r'\bb(?P<col>\d{4,6})\s*:', r'\bgb(?P<col>\d{4,6})\b',
               r'\bcellK\s+t\s+r\)\s+(?P<col>\d{4,6})\b']
KNOWN_NON_COLUMN = [r'\bmaxRecDepth\s+\d{4,6}\b', r'carryG\s+l\s+k\s*≤\s*\d{4,6}\b']


def comment_mask(text):
    """Returns a byte mask that is 1 at every index of Lean code and 0 inside comments."""
    m = bytearray(b'\x01') * len(text)
    i, depth = 0, 0
    while i < len(text):
        if depth == 0 and text.startswith('--', i):
            j = text.find('\n', i)
            j = len(text) if j < 0 else j
            for k in range(i, j): m[k] = 0
            i = j
        elif text.startswith('/-', i):
            depth += 1
            m[i] = 0
            if i + 1 < len(text): m[i + 1] = 0
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            m[i] = 0
            if i + 1 < len(text): m[i + 1] = 0
            i += 2
        else:
            if depth: m[i] = 0
            i += 1
    return m


def _arg_end(text, i, mask):
    """Returns the end index of one argument starting at i, or None if there is none."""
    while i < len(text) and text[i] in ' \t': i += 1
    if i >= len(text) or not mask[i] or text[i] in ',:=\n': return None
    if text[i] == '(':
        d = 0
        while i < len(text):
            if text[i] == '(': d += 1
            elif text[i] == ')':
                d -= 1
                if d == 0: return i + 1
            i += 1
        return None
    j = i
    while j < len(text) and text[j] not in ' \t\n()': j += 1
    return j


def plan(text, delta):
    """Returns the column-literal edits shifted by delta, plus in-range literals left for review."""
    mask = comment_mask(text)
    edits, taken = [], set()

    def consider(pos, nargs):
        i = pos
        for _ in range(nargs + 1):
            e = _arg_end(text, i, mask)
            if e is None: return
            prev, i = i, e
        mo = re.search(r'\d{4,6}', text[prev:i])
        if mo is None: return
        cs, ce = prev + mo.start(), prev + mo.end()
        if not mask[cs] or cs in taken: return
        v = int(text[cs:ce])
        if not (FLOOR <= v < CEIL): return
        taken.add(cs)
        edits.append((cs, ce, v, v + delta))

    for tok, nargs in ACCESSORS.items():
        for mo in re.finditer(r'(?<![\w.])' + re.escape(tok) + r'(?![\w.])', text):
            if mask[mo.start()]: consider(mo.end(), nargs)
    for mo in CAP_MAIN.finditer(text):
        if mask[mo.start()]: consider(mo.end(), 1)
    for pat in FIELD_FORMS:
        for mo in re.finditer(pat, text):
            cs, ce = mo.span('col')
            if not mask[cs] or cs in taken: continue
            v = int(mo.group('col'))
            if not (FLOOR <= v < CEIL): continue
            taken.add(cs)
            edits.append((cs, ce, v, v + delta))

    excused = set()
    for pat in KNOWN_NON_COLUMN:
        for mo in re.finditer(pat, text):
            for mo2 in re.finditer(r'\d{4,6}', mo.group(0)):
                excused.add(mo.start() + mo2.start())
    leftover = []
    for mo in re.finditer(r'\b(\d{4,6})\b', text):
        cs = mo.start(1)
        if not mask[cs] or cs in taken or cs in excused: continue
        if FLOOR <= int(mo.group(1)) < CEIL:
            leftover.append((int(mo.group(1)), re.sub(r'\s+', ' ', text[max(0, cs - 30):cs + 8])))
    return sorted(edits), leftover


def apply(text, edits):
    """Applies the planned edits to the text and returns the result."""
    for s, e, _, new in sorted(edits, reverse=True):
        text = text[:s] + str(new) + text[e:]
    return text


def _selftest():
    src = ('-- the 7192-byte sig blob and 6404-byte prefix\n'
           'def f (t : Trace) : Int := word t r 7227 + t.main r 7252 + l 7227 + lp 44\n'
           'def g (t : Trace) (base j m i : Nat) : Int :=\n'
           '  t.main (base + 8 * j + m) (6558 + i) + word t base 6558 + C.main base (6558 + i)\n'
           'structure S where\n  b7227 : True\n  gb7252 : True\n'
           'def u (S : Facts) : Int := S.b7227\n'
           'theorem bytes : sigBytes = 7192 := rfl\n'
           'set_option maxRecDepth 8000\n'
           'def h : Prop := carryG l k ≤ 6404\n')
    edits, leftover = plan(src, 341)
    out = apply(src, edits)
    for want in ['word t r 7568', 't.main r 7593', 'l 7568', '(6899 + i)', 'word t base 6899',
                 'b7568 : True', 'gb7593 : True', 'S.b7568']:
        assert want in out, f'missing {want!r} in:\n{out}'
    assert 'lp 44' in out, 'a small preprocessed column must not move'
    assert '7192-byte sig blob and 6404-byte prefix' in out, 'a COMMENT must not be rewritten'
    assert 'sigBytes = 7192' in out, 'a byte LENGTH in code must not be rewritten'
    assert 'maxRecDepth 8000' in out, 'a compiler option must not be rewritten'
    assert 'carryG l k ≤ 6404' in out, 'an accumulator bound must not be rewritten'
    assert any(v == 7192 for v, _ in leftover), f'an unmatched in-range code literal must be REPORTED: {leftover}'
    nested = '/- outer /- inner word t r 7227 -/ -/\ndef z (t : Trace) : Int := word t r 7227\n'
    e2, _ = plan(nested, 341)
    assert len(e2) == 1, f'only the code occurrence may move, got {len(e2)}'
    print('shift control OK: every column-read shape moves (plain, expression-row, offset-column, field '
          'name); comments, byte lengths, options, bounds and small pp columns do not; unmatched in-range '
          'code literals are reported')


def main():
    if '--selftest' in sys.argv:
        _selftest(); return 0
    nums = [a for a in sys.argv[1:] if not a.startswith('-')]
    if len(nums) != 1: raise SystemExit(__doc__)
    global FLOOR
    delta, do = int(nums[0]), '--apply' in sys.argv
    FLOOR = _floor()
    print(f'floor: a column at or above {FLOOR} is a block_wots24 column (from the stamp)')
    frm = next((int(a.split('=', 1)[1]) for a in sys.argv[1:] if a.startswith('--from=')), None)
    if do:
        have = int(open(STAMP).read().split()[0]) if os.path.exists(STAMP) else None
        if frm is None:
            raise SystemExit(f'--apply needs --from=<old block_tx24::WIDTH>; the stamp records {have}')
        if have is not None and frm != have:
            raise SystemExit(f'REFUSING: --from={frm} but the stamp records {have}. The corpus is already '
                             f'at {have}; shifting again would double-move every column.')
    excl = set()
    for a in sys.argv[1:]:
        if a.startswith('--exclude='): excl |= {x.strip() for x in a[len('--exclude='):].split(',') if x.strip()}
    if excl: print(f'excluded (already reference post-append block_tx24 columns): {sorted(excl)}')
    total, files, all_left = 0, 0, []
    for fn in sorted(os.listdir(SPECIE)):
        if not fn.endswith('.lean'): continue
        p = os.path.join(SPECIE, fn)
        text = open(p).read()
        if text.startswith('-- AUTO-GENERATED'): continue
        if fn in excl: continue
        edits, leftover = plan(text, delta)
        if leftover: all_left.append((fn, leftover))
        if not edits: continue
        files += 1; total += len(edits)
        print(f'  {fn}: {len(edits)} column reference(s) {"shifted" if do else "would shift"}')
        if do: open(p, 'w').write(apply(text, edits))
    print(f'{total} column reference(s) in {files} hand-written file(s){"" if do else " (dry run)"}')
    if do:
        open(STAMP, 'w').write(f'{frm + delta}\n# block_tx24::WIDTH the hand-written Lean column references '
                               f'are expressed in. Written by ci/lean/shift_sig_columns.py, which refuses to '
                               f'run unless --from matches it — the shift is not idempotent.\n')
        print(f'stamp: hand-written Lean columns are now expressed at WIDTH {frm + delta}')
    if all_left:
        print('\nIN-RANGE CODE LITERALS NOT IN A COLUMN POSITION — review each, do NOT assume:')
        for fn, ls in all_left:
            for v, ctx in ls: print(f'  {fn}: {v}  ...{ctx!r}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
