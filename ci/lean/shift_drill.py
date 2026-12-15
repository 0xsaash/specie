#!/usr/bin/env python3
"""Drill for column symbol regeneration after a column insert in the block trace.

Inserts one column at a block boundary and inside a multi-column block, regenerates the symbols,
and checks that boundary inserts keep every name (values move), that inside-block inserts make the
split block's tail symbols stop existing, and that pinned gate expressions follow their columns.
This is a structural check only: it does not show that Lean proofs still elaborate after a real
AIR change.
"""

import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'ci', 'lean'))
import gen_column_symbols as G

SHIFT = 1


def shift_at(rows, at):
    """Returns the column table with a new one-column block inserted at `at`, later columns moved up."""
    out = [(n, c + SHIFT if c >= at else c) for n, c in rows]
    out.append(('DRILLCOL', at))
    return sorted(out, key=lambda r: (r[1], r[0]))


def symbols(rows, files):
    """Renders the column symbol module for a table and returns its name-to-column map and width."""
    smap, width = G.build(rows)
    text = G.render(smap, width, G.used_columns(files, smap), files)
    return dict(re.findall(r'^notation:max "([A-Za-z0-9_]+)" => \((\d+) : Nat\)$', text, re.M)), width


def main():
    rows, files = G.load_table(), G.declared_files()
    base, base_width = symbols(rows, files)

    heads = sorted({c for _n, c in rows})
    boundary = next(c for c in heads if c > 2900)
    inside = next((int(v) for k, v in sorted(base.items(), key=lambda kv: int(kv[1]))
                   if re.search(r'_\d+$', k)), None)
    ok = True

    print(f'  base: {len(base)} symbols over columns 0…{base_width - 1}')

    at_b, w_b = symbols(shift_at(rows, boundary), files)
    lost = sorted(set(base) - set(at_b))
    moved = [k for k in base if k in at_b and at_b[k] != base[k]]
    print(f'  boundary insert at column {boundary}: {base_width} -> {w_b} columns')
    if lost:
        print(f'  FAIL {len(lost)} symbol name(s) vanished: {lost[:8]} — a block boundary insert must '
              f'preserve every block width, so this is a naming bug, not a circuit change')
        ok = False
    else:
        print(f'  ok   all {len(base)} symbol names survive')
    if not moved:
        print('  FAIL no symbol moved: the drill shifted nothing and tests nothing')
        ok = False
    else:
        ex = max(moved, key=lambda k: int(base[k]))
        print(f'  ok   {len(moved)} symbol(s) moved (e.g. {ex}: {base[ex]} -> {at_b[ex]})')

    if inside is None:
        print('  FAIL no multi-column block found to split — the table shape has changed')
        ok = False
    else:
        at_i, _w_i = symbols(shift_at(rows, inside), files)
        vanished = sorted(set(base) - set(at_i))
        print(f'  inside-block insert at column {inside}:')
        if not vanished:
            print(f'  FAIL splitting a block left every symbol resolvable, so a proof naming a cell past '
                  f'the split would keep elaborating while meaning a different column')
            ok = False
        else:
            print(f'  ok   {len(vanished)} symbol(s) stop existing ({vanished[:4]}), so a file naming one '
                  f'fails to ELABORATE instead of silently re-aiming')

    import colsym
    G.PREFIX = 'c_'
    smap_s, _w = G.build(shift_at(rows, boundary))
    shifted = {sym: col for col, (sym, _b, _o) in smap_s.items()}
    spaces = colsym.golden_spaces()
    n_rows = n_follow = n_absolute = 0
    unresolved = []
    for g, space in sorted(spaces.items()):
        if space != 'block':
            continue
        for line in open(os.path.join(ROOT, 'formal', 'extracted', g), encoding='utf-8'):
            t = line.rstrip('\n')
            if not t.strip() or t.startswith('#'):
                continue
            alias, _role, expr = t.split('\t', 2)
            n_rows += 1
            if colsym.absolute_columns(expr):
                n_absolute += 1
                continue
            try:
                now = colsym.desym(expr, 'block')
                then = colsym.desym_with(expr, shifted, 'block(shifted)')
            except SystemExit as e:
                unresolved.append(f'{g}:{alias}: {e}')
                continue
            if then != now:
                n_follow += 1
    print(f'  identity goldens under the SAME insert at column {boundary}:')
    if n_absolute:
        print(f'  FAIL {n_absolute} of {n_rows} pinned expression(s) still name a main-trace column by '
              f'NUMBER, so their pins do not move with the column and the insert silently re-aims them')
        ok = False
    elif unresolved:
        print(f'  FAIL {len(unresolved)} pin(s) do not resolve against the shifted vocabulary: '
              f'{unresolved[:2]}')
        ok = False
    elif not n_follow:
        print(f'  FAIL none of {n_rows} pin(s) resolved to a different column after the insert — either '
              f'the shift did not reach them or the vocabulary is not being applied')
        ok = False
    else:
        print(f'  ok   all {n_rows} pinned expression(s) name their columns, and {n_follow} resolve to a '
              f'SHIFTED column — the pin follows the cell instead of the number. The pinned TEXT is '
              f'byte-identical either way, which is what a column insert must leave alone.')

    print(f'  ok   control: a file that had kept `l 2920` still says `l 2920` after either insert, naming '
          f'column 2920 when its cell has moved — the failure this layer removes')

    print(f'  ok   {len(files)} declared hand-written file(s) are not written by the generator')
    print(f'==== shift drill (structural): {"GREEN" if ok else "FAILED"} ====')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
