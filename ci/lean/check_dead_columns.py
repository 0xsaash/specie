#!/usr/bin/env python3
"""Reject handwritten Lean references to columns that the corresponding trace does not constrain.

A column that no gate constrains is dead: a premise or reference to it assumes something about a
cell the AIR does not pin. The constrained set is the columns of the extracted region gates plus
those of handwritten gates with checked golden expressions. Each file's references are checked
against the trace space it names (the block trace unless declared otherwise).
It also checks the premise tables in LiftCore.lean for entries on unconstrained columns, and
fails if its own scan finds implausibly little, since an empty scan would report all green.

Usage: check_dead_columns.py [--selftest]
"""

import collections
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
FORMAL = os.path.join(ROOT, 'formal', 'Specie')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_column_symbols import load_table as _load_table, build as _build_symbols
import gen_extracted_air_spaces as _air_spaces

FILE_SPACE = {
    'Machines/WorkGates.lean': 'Work24Air',
    'Machines/WorkLift.lean': 'Work24Air',
    'Machines/WorkScan.lean': 'Work24Air',
}

_SMAP, _COLWIDTH = _build_symbols(_load_table())
_SYM_TO_COL = {name: col for col, (name, _b, _o) in _SMAP.items()}
LO, HI = 0, 10 ** 9

STALE_OWED = {}




COLUMN_TABLES = ['derivedRangeTable', 'gatedRangeTable', 'derived01Cols', 'gatedBoolTable']


def table_columns(name):
    """Returns the column numbers listed in a named premise table of LiftCore.lean, or None."""
    src = open(os.path.join(FORMAL, 'Machines/LiftCore.lean')).read()
    m = re.search(r'def ' + name + r'[^\n]*:=\s*(\[[^\]]*\])', src, re.S)
    if m is None:
        return None
    body = m.group(1)
    rows = re.findall(r'\(([^)]*)\)', body)
    if rows:
        return [int(re.findall(r'-?\d+', r)[0]) for r in rows if re.findall(r'-?\d+', r)]
    return [int(x) for x in re.findall(r'-?\d+', body)]

def constrained(space='block'):
    """Returns the set of columns constrained by some gate in the given trace space."""
    return _air_spaces.constrained(space)


REF = re.compile(r'(?:t\.main \w+|fin|tr \w+) (\d+|[A-Za-z_][A-Za-z0-9_]*)')


def references():
    """Maps each handwritten Lean file to the set of columns it references."""
    out = collections.defaultdict(set)
    for fn in sorted(os.path.relpath(os.path.join(dp, f), FORMAL) for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')):
        if not fn.endswith('.lean'):
            continue
        src = open(os.path.join(FORMAL, fn)).read()
        if src.startswith('-- AUTO-GENERATED'):
            continue
        for m in REF.finditer(src):
            tok = m.group(1)
            c = int(tok) if tok.isdigit() else _SYM_TO_COL.get(tok)
            if c is not None and LO <= c <= HI:
                out[fn].add(c)
    return out


def main():
    probe = 't.main r 2919 and fin c_CDLO and tr r 4825\n'
    got = REF.findall(probe)
    if got != ['2919', 'c_CDLO', '4825']:
        print(f'  the reference pattern no longer reads its own control text (got {got}); it must match a '
              f'numeral AND a `c_`-prefixed column symbol in the anchored position')
        return 1
    if _SYM_TO_COL.get('c_CDLO') != 2919:
        print(f'  the control symbol c_CDLO resolves to {_SYM_TO_COL.get("c_CDLO")}, not 2919 — the pattern '
              f'matches a spelling that the symbol map cannot turn into a column, so every symbol reference '
              f'would be silently dropped')
        return 1
    _by_base = {f: os.path.join(dp, f)
                for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')}
    _ns_by_space = {}
    for _fn, _sp in _air_spaces.load().items():
        _p = _by_base.get(_fn)
        if _p and os.path.isfile(_p):
            _m = re.search(r'^namespace (\S+)', open(_p).read(), re.M)
            if _m:
                _ns_by_space.setdefault(_sp, set()).add(_m.group(1))
    for _fn, _sp in sorted(FILE_SPACE.items()):
        _p = os.path.join(FORMAL, _fn)
        if not os.path.isfile(_p):
            print(f'  {_fn} is declared as naming the {_sp} trace but does not exist')
            return 1
        _src = open(_p).read()
        if not any(re.search(r'(?<![A-Za-z0-9_.])' + re.escape(_ns) + r'(?![A-Za-z0-9_])', _src)
                   for _ns in _ns_by_space.get(_sp, ())):
            print(f'  {_fn} is declared as naming the {_sp} trace but refers to none of that AIR\'s '
                  f'extracted namespaces ({sorted(_ns_by_space.get(_sp, ()))}) — the declaration is not '
                  f'supported by the file')
            return 1
    live = constrained()
    if len(live) < 1000:
        print(f'  only {len(live)} constrained columns parsed — the extraction or the GOLDEN scan is '
              f'broken, and a scan with no baseline would call everything dead')
        return 1
    _refs = references()
    _n = sum(len(v) for v in _refs.values())
    if _n < 200:
        print(f'  only {_n} hand-written column reference(s) found across {len(_refs)} file(s). The corpus '
              f'names hundreds; a count this low means this scan is reading neither numerals nor symbols '
              f'and would report GREEN over every dead column.')
        return 1
    bad = 0
    for name in COLUMN_TABLES:
        cols = table_columns(name)
        if cols is None:
            print(f'  LiftCore.{name} NOT FOUND — it is one of the premise tables this gate speaks for, so '
                  f're-point the name rather than dropping it from COLUMN_TABLES')
            bad += 1
            continue
        dead = sorted(c for c in cols if c not in live)
        if dead:
            print(f'  LiftCore.{name} names {len(dead)} column(s) that NO gate constrains: {dead[:10]}')
            print(f'      a premise table entry for a retired column assumes a range on a cell the AIR no '
                  f'longer has. Remove it, or extract the region that constrains it.')
            bad += 1
    refs = references()
    live_for = {'block': live}
    for sp in sorted(set(FILE_SPACE.values())):
        live_for[sp] = constrained(sp)
        if not live_for[sp]:
            print(f'  the {sp} trace constrains NO column — a file declared against it would have every '
                  f'reference reported, and an empty baseline means the space ledger lost that AIR')
            return 1
    for fn, reason in sorted(STALE_OWED.items()):
        if fn not in refs or all(c in live for c in refs[fn]):
            print(f'  `{fn}` is declared STALE_OWED but names no unconstrained column any more — it was '
                  f're-based. Remove the declaration; leaving it makes this list a record of a corpus that '
                  f'has moved on.')
            bad += 1
    for fn, cols in sorted(refs.items()):
        if fn in STALE_OWED:
            continue
        here = live_for[FILE_SPACE.get(fn, 'block')]
        dead = sorted(c for c in cols if c not in here)
        if dead:
            print(f'  {fn}: names {len(dead)} main column(s) that NO gate constrains: '
                  f'{dead[:14]}{"..." if len(dead) > 14 else ""}')
            print(f'      EITHER the column is retired and this reference is stale (re-aim or delete it),')
            print(f'      OR it is live in the AIR and its constraints reached no extraction region — the')
            print(f'      ASEC / CBK2 shape, where the fix is a new region and not a re-aim.')
            bad += 1
    print(f'dead columns: {len(live)} constrained on the BLOCK trace, {len(refs)} handwritten file(s) '
          f'scanned, {len(FILE_SPACE)} declared against another trace, '
          f'{len(COLUMN_TABLES)} premise table(s) enumerated, '
          f'{len(STALE_OWED)} declared stale-and-owed, {bad} problem(s)')
    if not bad:
        for fn in sorted(STALE_OWED):
            print(f'  OWED  {fn}')
    return 1 if bad else 0


def _selftest():
    live = constrained()
    assert len(live) > 1500, f'baseline too small ({len(live)}) — the scan would call live columns dead'
    w = constrained('Work24Air')
    assert len(w) > 1500, f'the work24 baseline is {len(w)} columns — the space ledger lost that AIR'
    assert w - live, ('every work24 column is also in the block baseline, so the split is doing nothing — '
                      'either the ledger collapsed to one space or the modules were re-attributed')
    assert len(w - live) > 1000, (f'only {len(w - live)} work24 columns are outside the block baseline; the '
                                  f'measured figure when the split was introduced was 1448, and a collapse '
                                  f'towards zero means the union is back')
    assert 'ExtractedWork.lean' in _air_spaces.load(), 'the space ledger does not cover ExtractedWork.lean'
    refs = references()
    assert refs, 'no handwritten column references parsed'
    assert _air_spaces.golden_cols('-- GOLDEN: (FIRST * l[999999])') == {999999}, \
        'the GOLDEN route does not parse a column out of a GOLDEN line'
    assert _air_spaces.golden_cols('-- GOLDEN: (TRANS * ((1 - lp[3]) * (n[4373] - l[4373])))') == {4373}, \
        'the GOLDEN route does not read the `n[c]` next-row form'
    assert _air_spaces.golden_cols('-- IDENTITY: block_tx24_grouping ogc0') == set(), \
        'the GOLDEN route reads an IDENTITY line, which names no column at all'
    _gold_live = set()
    _ext = set()
    for fn in sorted(os.path.relpath(os.path.join(dp, f), FORMAL) for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')):
        if not fn.endswith('.lean'):
            continue
        s = open(os.path.join(FORMAL, fn)).read()
        if s.startswith('-- AUTO-GENERATED'):
            _ext |= {int(m.group(1)) for m in re.finditer(r'\((?:l|n) (\d+)\)', s)}
        else:
            _gold_live |= _air_spaces.golden_cols(s)
    assert _gold_live <= _ext, (
        f'a handwritten GOLDEN gate names block column(s) {sorted(_gold_live - _ext)} that no extracted '
        f'region covers. That is no longer expected: every hand gate but the two grouping ones is '
        f'identity-pinned, so this route should add nothing. Either a region lost a column or a new '
        f'literal gate was added — decide which before re-pinning this')
    assert 4958 not in live, 'col 4958 is the retired emission block and must read as unconstrained'
    _base = {sp: constrained(sp) for sp in set(FILE_SPACE.values())}
    _base['block'] = live
    _pairs = [(fn, c) for fn, cols in refs.items() for c in cols]
    high = {c for fn, c in _pairs if c > 6100}
    assert high, ('no reference above the old 6100 ceiling is parsed any more — either AuthPathFold stopped '
                  'naming 7880..7882 or the scan has re-acquired a band; without one of these the band '
                  'removal is untested')
    _hbad = sorted({c for fn, c in _pairs if c > 6100 and c not in _base[FILE_SPACE.get(fn, 'block')]})
    assert not _hbad, f'a column above the old ceiling is unconstrained: {_hbad}'
    low = {c for fn, c in _pairs if c < 2000}
    assert low, 'no reference below the old 2000 floor is parsed any more — same concern as above'
    _lbad = sorted({c for fn, c in _pairs if c < 2000 and c not in _base[FILE_SPACE.get(fn, 'block')]})
    assert not _lbad, f'a column below the old floor is unconstrained: {_lbad}'
    assert {255, 256} - live, ('work24 columns 255/256 are in the block baseline, so the per-file space '
                               'declaration no longer discriminates')
    assert {255, 256} <= _base['Work24Air'], 'work24 columns 255/256 are not in the work24 baseline'
    for name in COLUMN_TABLES:
        cols = table_columns(name)
        assert cols, f'LiftCore.{name} parsed empty — this half of the gate would check nothing'
        assert all(c in live for c in cols), (f'{name} names an unconstrained column; the baseline must be '
                                              f'clean before the control means anything')
    print(f'dead-column control OK: {len(live)} constrained columns, the GOLDEN route parses and adds '
          f'nothing live ({len(_gold_live)} column(s), all covered by a region), and the retired block '
          f'(4958) reads unconstrained')


if __name__ == '__main__':
    if '--selftest' in sys.argv:
        _selftest(); sys.exit(0)
    sys.exit(main())
