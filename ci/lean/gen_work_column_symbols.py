#!/usr/bin/env python3
"""Generate Gen/WorkColumnSymbols.lean: the work24 main-trace columns the hand-written corpus names.

work24 and block_tx24 number their columns from 0 in separate spaces, and 319 numbers are shared.
A block symbol used in a Work-trace proof would name a cell of the wrong trace yet still compile,
so work symbols carry the prefix `w_`. Notations reserve a global token whatever namespace declares
them, so the prefix is also what keeps the two symbol sets apart; `--check` fails on any collision
with a block symbol.

Usage: gen_work_column_symbols.py [--check]
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')
sys.path.insert(0, HERE)
import gen_column_symbols as G

TABLE = os.path.join(ROOT, 'formal', 'extracted', 'work24_column_table.txt')
OUT = os.path.join(ROOT, 'formal', 'Specie', 'Gen/WorkColumnSymbols.lean')
PREFIX = 'w_'

FILES = ['Specie/Machines/WorkLift.lean']
ACCESSOR = re.compile(r't\.main\s+[A-Za-z_][A-Za-z0-9_]*\s+(\d+|w_[A-Za-z0-9_]+)')


def load():
    """Reads the (name, column) rows of the work24 column table."""
    rows = []
    for line in open(TABLE, encoding='utf-8'):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        name, col = line.split('\t')
        rows.append((name, int(col)))
    return rows


def used(smap):
    """Returns the set of columns the declared Lean files access through t.main."""
    sym_to_col = {name: c for c, (name, _b, _o) in smap.items()}
    out, unknown = set(), set()
    for f in FILES:
        src = open(os.path.join(ROOT, 'formal', f), encoding='utf-8').read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        for m in ACCESSOR.finditer(src):
            tok = m.group(1)
            if tok.isdigit():
                out.add(int(tok))
            elif tok in sym_to_col:
                out.add(sym_to_col[tok])
            else:
                unknown.add(tok)
    if unknown:
        print(f'  Work-trace accessor names {sorted(unknown)}, which is neither a column number nor a '
              f'symbol of this table')
    return out


def render(smap, width, cols):
    """Renders the Lean notation file for the given columns."""
    syms = sorted(((smap[c][0], c, smap[c][1], smap[c][2]) for c in cols if c in smap),
                  key=lambda s: s[1])
    L = [
        f'-- {G.MARKER} by ci/lean/gen_work_column_symbols.py from '
        f'formal/extracted/work24_column_table.txt. DO NOT EDIT.',
        '-- Regenerate: python3 ci/lean/gen_work_column_symbols.py',
        '/-!',
        '# The `work24` main-trace columns the hand-written corpus names',
        '',
        '`work24` and `block_tx24` use separate column spaces with overlapping numbers.',
        'The `w_` prefix distinguishes work columns because notation tokens are global.',
        '',
        'These are notations because `omega` does not unfold abbreviations when',
        'matching handwritten references against generated numeric gate references.',
        '-/',
        '',
        'namespace Specie.WorkCol',
        '',
    ]
    for name, col, bname, off in syms:
        where = bname if off == 0 else f'{bname} + {off}'
        L.append(f'/-- `work24` column {col} (`{where}`). -/')
        L.append(f'notation:max "{name}" => ({col} : Nat)')
    L += ['', "/-- `work24::WIDTH` — the end of the Work trace's chain. -/",
          f'notation:max "w_WIDTH" => ({width} : Nat)', '', 'end Specie.WorkCol']
    return '\n'.join(L) + '\n'


def main(argv):
    """Writes the file, or with --check verifies it is current; returns the exit status."""
    rows = load()
    G.PREFIX = PREFIX
    smap, width = G.build(rows)
    cols = used(smap)
    missing = sorted(c for c in cols if c not in smap)
    if missing:
        print(f'  columns named by {FILES} with no symbol in the table: {missing}')
        return 1
    text = render(smap, width, cols)

    blk = os.path.join(ROOT, 'formal', 'Specie', 'Gen/AirColumnSymbols.lean')
    if os.path.exists(blk):
        btok = set(re.findall(r'notation:max "([^"]+)"', open(blk, encoding='utf-8').read()))
        wtok = set(re.findall(r'notation:max "([^"]+)"', text))
        clash = sorted(btok & wtok)
        if clash:
            print(f'  {len(clash)} symbol(s) collide with the block trace\'s: {clash[:8]}')
            return 1

    bad = [a for a in argv if a.startswith('-') and a != '--check']
    if bad:
        print(f'  unknown option(s) {bad}; this tool takes --check or no argument')
        return 2
    if '--check' in argv:
        cur = open(OUT, encoding='utf-8').read() if os.path.exists(OUT) else None
        if cur != text:
            print('  Gen/WorkColumnSymbols.lean is STALE — regenerate: '
                  'python3 ci/lean/gen_work_column_symbols.py')
            return 1
        n = text.count('notation:max')
        print(f'work24 column symbols current: {n} symbol(s) for {len(FILES)} declared file(s)')
        return 0
    open(OUT, 'w', encoding='utf-8').write(text)
    print(f'wrote {OUT}: {text.count("notation:max")} symbol(s) for columns {sorted(cols)}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
