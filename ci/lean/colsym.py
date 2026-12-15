#!/usr/bin/env python3
"""Map symbolic column names to numeric positions across the published trace spaces.

Each trace space (the block trace and the auxiliary AIRs) has a published bijection between
column symbols and column numbers, read from `formal/extracted/*_column_symbols.tsv`. This module
rewrites `(l N)` / `(n N)` accessors in gate expressions between the numeric and symbolic forms,
and derives which space each golden gate-identity file belongs to.
Running the file as a script executes the selftest.
"""

import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
EXTRACTED = os.path.join(ROOT, 'formal', 'extracted')
EXTRACTOR = os.path.join(ROOT, 'prover', 'validity', 'tests', 'pq_w24_constraint_extract.rs')

TABLES = {
    'block': 'block_tx24_column_symbols.tsv',
    'Work24Air': 'work24_column_symbols.tsv',
    'BalanceWeld24Air': 'balance_weld24_column_symbols.tsv',
    'MonoAdvance24Air': 'mono_advance24_column_symbols.tsv',
    'WordCmp24Air': 'word_cmp24_column_symbols.tsv',
    'NonmemOrder24Air': 'nonmem_order24_column_symbols.tsv',
    'Membership24Air': 'membership24_column_symbols.tsv',
    'MintCommitment24Air': 'mint_commitment24_column_symbols.tsv',
    'ChainIdFold24Air': 'chain_id_fold24_column_symbols.tsv',
    'MultiWotsBatchAir': 'multi_wots_batch24_column_symbols.tsv',
}
ACC = re.compile(r'\(([ln]) ([A-Za-z_][A-Za-z0-9_]*|\d+)\)')
_cache = {}


def vocab(space):
    """Return the (symbol to column, column to symbol) maps of a space, validated as a bijection."""
    if space in _cache:
        return _cache[space]
    if space not in TABLES:
        raise SystemExit(f'no column vocabulary is published for the space `{space}` — '
                         f'ci/lean/gen_symbol_tables.py publishes {sorted(TABLES)}')
    fwd, rev = {}, {}
    p = os.path.join(EXTRACTED, TABLES[space])
    for line in open(p, encoding='utf-8'):
        line = line.rstrip('\n')
        if not line.strip() or line.startswith('#'):
            continue
        sym, col, _head = line.split('\t')
        col = int(col)
        if sym in fwd or col in rev:
            raise SystemExit(f'{TABLES[space]}: `{sym}`/{col} is not a bijection')
        fwd[sym], rev[col] = col, sym
    if not fwd:
        raise SystemExit(f'{TABLES[space]}: no rows — regenerate with ci/lean/gen_symbol_tables.py')
    _cache[space] = (fwd, rev)
    return _cache[space]


def desym(expr, space):
    """Replace column symbols in an expression with their numbers for the given space."""
    return desym_with(expr, vocab(space)[0], space)


def desym_with(expr, fwd, space='<given>'):
    """Replace column symbols using an explicit symbol-to-column map."""
    def one(m):
        acc, tok = m.group(1), m.group(2)
        if tok.isdigit():
            return m.group(0)
        if tok not in fwd:
            raise SystemExit(f'`{tok}` in an `{acc}` position is not a column symbol of the `{space}` '
                             f'space — a golden written against another vocabulary, or a retired column')
        return f'({acc} {fwd[tok]})'
    return ACC.sub(one, expr)


def symize(expr, space):
    """Replace numeric column accessors in an expression with their symbols."""
    _fwd, rev = vocab(space)

    def one(m):
        acc, tok = m.group(1), m.group(2)
        if not tok.isdigit():
            return m.group(0)
        col = int(tok)
        if col not in rev:
            raise SystemExit(f'`{acc} {col}` names no column of the `{space}` space — its vocabulary '
                             f'covers 0..{max(rev)}, so this expression cannot be pinned by name')
        return f'({acc} {rev[col]})'
    return ACC.sub(one, expr)


def absolute_columns(expr):
    """Return the sorted column numbers an expression still refers to numerically."""
    return sorted({int(t) for a, t in ACC.findall(expr) if t.isdigit()})


def _region_blocks(src):
    out = []
    for m in re.finditer(r'Region\s*\{', src):
        i = src.index('{', m.start())
        depth = 0
        for j in range(i, len(src)):
            c = src[j]
            if c == '{':
                depth += 1
            elif c == '}':
                depth -= 1
                if depth == 0:
                    out.append(src[i + 1:j])
                    break
    return out


def golden_spaces():
    """Map each golden identity file emitted by a Region to its trace space."""
    src = open(EXTRACTOR, encoding='utf-8').read()
    space = {}
    for line in open(os.path.join(HERE, 'extracted_air_spaces.tsv'), encoding='utf-8'):
        if line.startswith('#') or not line.strip():
            continue
        f = line.rstrip('\n').split('\t')
        space[f[0]] = f[2]
    out = {}
    for b in _region_blocks(src):
        idt = re.search(r'identities:\s*Some\(\s*(?:concat!\()?[^)]*?extracted/([a-z0-9_]+\.tsv)', b)
        lp = re.search(r'lean_path:.*formal/Specie/(?:[A-Za-z0-9]+/)*([A-Za-z0-9]+)\.lean', b)
        if not idt:
            continue
        if not lp:
            raise SystemExit(f'a Region with identities {idt.group(1)} declares no lean_path, so its '
                             f'space cannot be derived')
        mod = lp.group(1) + '.lean'
        if mod not in space:
            raise SystemExit(f'{mod} is absent from ci/lean/extracted_air_spaces.tsv, so the space of '
                             f'{idt.group(1)} cannot be derived — regenerate the table')
        out[idt.group(1)] = space[mod]
    return out


def selftest():
    """Check vocabularies, round trips and the golden-to-space table; return nonzero on failure."""
    bad = 0

    def ck(name, got, want):
        nonlocal bad
        if got == want:
            print(f'  ok   {name}')
        else:
            print(f'  FAIL {name}: got {got!r}, want {want!r}')
            bad += 1

    fwd, rev = vocab('block')
    wfwd, _ = vocab('Work24Air')
    ck('the block vocabulary is a full trace', len(fwd) > 8000, True)
    ck('c_INO is block column 0', fwd.get('c_INO'), 0)
    ck('w_RBIT is work column 256', wfwd.get('w_RBIT'), 256)
    ck('the spaces do not share symbols', set(fwd) & set(wfwd), set())
    e = '((lp 8) * (((l 4373) - (n 4373)) - (pub_ 13)))'
    s = symize(e, 'block')
    ck('lp/np/pub_ are left exactly as they are', '(lp 8)' in s and '(pub_ 13)' in s, True)
    ck('the main-trace operands are named', '(l c_TXIDX)' in s and '(n c_TXIDX)' in s, True)
    ck('and the round trip is the identity', desym(s, 'block'), e)
    ck('a constant is not an accessor', symize('((1) - (2130706433))', 'block'),
       '((1) - (2130706433))')
    ck('absolute_columns finds what is still numbered', absolute_columns(e), [4373])
    ck('  and nothing once it is named', absolute_columns(s), [])
    g = golden_spaces()
    declared = {v['golden'] for v in
                json.load(open(os.path.join(HERE, 'gate_identity_regions.json'), encoding='utf-8')).values()
                if v.get('golden')}
    ck('every golden a Region emits is in the region table', sorted(set(g) - declared), [])
    ck('  and every golden the table names is emitted by a Region', sorted(declared - set(g)), [])
    ck('  over a layer that has goldens at all', len(g) > 40, True)
    ck('  and every one is a space TABLES can serve', sorted(set(g.values()) - set(TABLES)), [])
    ck('  and they are the nine published ones', sorted(set(g.values())),
       ['BalanceWeld24Air', 'ChainIdFold24Air', 'Membership24Air', 'MintCommitment24Air',
        'MonoAdvance24Air', 'MultiWotsBatchAir', 'NonmemOrder24Air', 'WordCmp24Air', 'Work24Air',
        'block'])
    ck('work24_gate_identities.tsv is on the work trace', g.get('work24_gate_identities.tsv'),
       'Work24Air')
    ck('auth_path is on the BLOCK trace despite naming 7831',
       g.get('block_tx24_auth_path_gate_identities.tsv'), 'block')
    print(f'selftest: {bad} failure(s)')
    return 1 if bad else 0


if __name__ == '__main__':
    import sys
    raise SystemExit(selftest())
