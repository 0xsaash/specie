#!/usr/bin/env python3
"""Generate formal/Specie/Gen/AirColumnSymbols.lean: a notation per main-trace column that the
declared hand-written Lean files name.

Values come from formal/extracted/block_tx24_column_table.txt, which the extraction emits from the
AIR's own constants and asserts to be a partition of the trace; nothing is transcribed. Only columns
referenced by files in ci/lean/column_symbol_files.tsv get a symbol, because notation cost grows
linearly (about 214 s and 3.5 GB at all 6,054 columns) and this module sits upstream of every file
naming a column. Notation rather than abbrev, because omega collects atoms syntactically and an
abbrev would leave `l CB2` and the generated `l 2952` as unrelated atoms.
Usage: gen_column_symbols.py [--check]   (--check fails if the output is absent or stale)
"""
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
TABLE = os.path.join(ROOT, 'formal', 'extracted', 'block_tx24_column_table.txt')
EXT_TABLE = os.path.join(ROOT, 'formal', 'extracted', 'block_wots24_column_table.txt')
DECLARED_TSV = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'column_symbol_files.tsv')
OUT = os.path.join(ROOT, 'formal', 'Specie', 'Gen/AirColumnSymbols.lean')
MARKER = 'AUTO-GENERATED'
LIT = None


def load_table(path=TABLE, ext_path=EXT_TABLE):
    rows = []
    paths = [path] + ([ext_path] if ext_path and os.path.isfile(ext_path) else [])
    for p in paths:
        for line in open(p, encoding='utf-8'):
            line = line.strip()
            if not line or line.startswith('#'):
                continue
            name, col = line.split('\t')
            rows.append((name, int(col)))
    if len(paths) == 2:
        cols = sorted({c for _n, c in rows})
        tx_end = max(c for _n, c in load_table(path, None))
        if tx_end not in cols:
            raise ValueError(f'the block_tx24 table ends at {tx_end} but the WOTS extension does not '
                             f'start there — the two tables are out of step and the symbols between them '
                             f'would denote the wrong columns')
    return rows


GENERATOR_WRITTEN = [
    'Specie/Block/ExtractedBaseFeeNextProof.lean',
    'Specie/Block/ExtractedBaseFeeNextFieldProof.lean',
    'Specie/Block/BaseFeeNextSeam.lean',
]


def declared_files():
    out = {}
    for line in open(DECLARED_TSV, encoding='utf-8'):
        line = line.rstrip('\n')
        if not line.strip() or line.startswith('#'):
            continue
        rel, why = line.split('\t', 1)
        out[rel] = why
    return out


def canonical(names):
    plain = sorted(n for n in names if not n.endswith('_COL'))
    return (plain or sorted(names))[0]


PREFIX = 'c_'


def comment_lines(text):
    out, depth = set(), 0
    for i, ln in enumerate(text.split('\n')):
        st = ln.strip()
        if depth > 0 or st.startswith('--') or st.startswith('/-'):
            out.add(i)
        depth = max(0, depth + st.count('/-') - st.count('-/'))
    return out


def build(rows):
    by_col = {}
    for name, col in rows:
        by_col.setdefault(col, []).append(name)
    cols = sorted(by_col)
    width = cols[-1]
    heads = [(c, canonical(by_col[c])) for c in cols[:-1]]
    smap = {}
    for i, (base, bname) in enumerate(heads):
        end = heads[i + 1][0] if i + 1 < len(heads) else width
        for k in range(base, end):
            leaf = bname if k == base else f'{bname}_{k - base}'
            smap[k] = (PREFIX + leaf, bname, k - base)
    return smap, width


ACCESSOR = r'(?:[A-Za-z_][A-Za-z0-9_]*\.main\s+(?:\([^()]*\)|[A-Za-z_][A-Za-z0-9_]*)|tr\s+(?:\([^()]*\)|[A-Za-z_][A-Za-z0-9_]*)|l|hcanon|fin)'

SYM = re.compile(r'(?<![A-Za-z0-9_])' + ACCESSOR + r'\s+([A-Za-z_][A-Za-z0-9_]*)(?![A-Za-z0-9_])')
LIT = re.compile(r'(?<![A-Za-z0-9_])' + ACCESSOR + r'\s+(\d+)(?![0-9])')

TOKEN = re.compile(r'(?<![A-Za-z0-9_.])(' + PREFIX + r'[A-Za-z0-9_]+)(?![A-Za-z0-9_])')
_P = PREFIX + r'[A-Za-z0-9_]+'
BINDER = re.compile(
    r'(?:^|\n)\s*(?:noncomputable\s+|private\s+|protected\s+)*'
    r'(?:def|theorem|abbrev|lemma|structure|instance|inductive)\s+(' + _P + r')(?![A-Za-z0-9_])'
    r'|[({\[\u2983]\s*(' + _P + r')(?![A-Za-z0-9_])(?=[^)}\]\u2984\n]*:)'
    r'|(?:\u2200|\u2203|fun|\u03bb|let|have|intro|obtain|rintro)\s+(' + _P + r')(?![A-Za-z0-9_])')



def used_columns(files, smap):
    rev = {name: col for col, (name, _b, _o) in smap.items()}
    used = {}
    for rel in files:
        path = os.path.join(ROOT, 'formal', rel)
        if not os.path.isfile(path):
            continue
        text = open(path, encoding='utf-8').read()
        lines = text.split('\n')
        comments = comment_lines(text)
        for i, ln in enumerate(lines):
            s = ln.strip()
            prev = lines[i - 1].strip() if i else ''
            if i in comments:
                continue
            if s.startswith('-- GOLDEN') or (s.startswith('def g') and prev.startswith('-- GOLDEN')):
                continue
            for m in LIT.finditer(ln):
                used.setdefault(int(m.group(1)), set()).add(rel)
            for m in TOKEN.finditer(ln):
                if m.group(1) in rev:
                    used.setdefault(rev[m.group(1)], set()).add(rel)
    return used


def tx24_width():
    return max(c for _n, c in load_table(TABLE, None))


def render(smap, width, used, files):
    syms = sorted(((smap[c][0], c, smap[c][1], smap[c][2]) for c in used if c in smap), key=lambda s: s[1])
    L = [
        f'-- {MARKER} by ci/lean/gen_column_symbols.py from formal/extracted/block_tx24_column_table.txt',
        '-- and ci/lean/column_symbol_files.tsv. DO NOT EDIT.',
        '-- Regenerate: python3 ci/lean/gen_column_symbols.py',
        '/-!',
        '# The `block_tx24` main-trace columns the hand-written corpus names',
        '',
        'This module has no imports, so upstream proofs can use the column names.',
        '',
        '`omega` treats an abbreviation and its numeric value as separate atoms here.',
        'Notations resolve during elaboration, so handwritten names match generated',
        'numeric gate references. Generated regions retain their AIR-derived literals.',
        '',
        'Names keep handwritten proofs tied to columns when earlier columns are inserted.',
        '',
        f'{len(syms)} symbol(s) used by {len(files)} declared file(s).',
        '`ci/lean/rename_to_column_symbols.py --check` rejects an uncovered literal.',
        '-/',
        '',
        'namespace Specie.AirCol',
        '',
    ]
    tx_width = tx24_width()
    for name, col, bname, off in syms:
        where = f'{bname}' if off == 0 else f'{bname} + {off}'
        air = 'block_tx24' if col < tx_width else 'the WOTS extension of block_tx24'
        L.append(f'/-- `{air}` column {col} (`{where}`). -/')
        L.append(f'notation:max "{name}" => ({col} : Nat)')
    L += ['', '/-- `block_tx24::WIDTH` — the end of block_tx24\'s own chain. A column below this is one of'
              ' its 6053; above it belongs to the WOTS extension. -/',
          f'notation:max "c_TXWIDTH" => ({tx_width} : Nat)',
          '', '/-- `block_wots24::WOTS_WIDTH` — the end of the whole block trace, block_tx24 plus the'
              ' multi-wots and inline-XMSS regions appended above it. -/',
          f'notation:max "c_WOTSWIDTH" => ({width} : Nat)', '', 'end Specie.AirCol']
    return '\n'.join(L) + '\n'


def collisions(smap):
    names = {name for _c, (name, _b, _o) in smap.items()}
    pat = re.compile(r'(?<![A-Za-z0-9_.])(' + PREFIX + r'[A-Za-z0-9_]+)(?![A-Za-z0-9_])')
    acc = re.compile(r'(?<![A-Za-z0-9_])' + ACCESSOR + r'\s+' + PREFIX + r'[A-Za-z0-9_]+')
    out = {}
    base = os.path.join(ROOT, 'formal')
    for root, dirs, fs in os.walk(base):
        dirs[:] = [d for d in dirs if d not in ('.lake', 'experiments')]
        for fn in fs:
            if not fn.endswith('.lean') or fn == 'AirColumnSymbols.lean':
                continue
            p = os.path.join(root, fn)
            raw = open(p, encoding='utf-8', errors='replace').read()
            raw = re.sub(r'--[^\n]*', ' ', re.sub(r'/-.*?-/', ' ', raw, flags=re.S))
            for m in BINDER.finditer(raw):
                name = next(g for g in m.groups() if g)
                if name in names:
                    out.setdefault(name, set()).add(os.path.relpath(p, base))
    return out


def selftest():
    ok = True
    def chk(label, cond):
        nonlocal ok
        print(f'  {"ok     " if cond else "FAILED "} {label}')
        ok = ok and cond
    chk('a misspelled symbol is still discovered',
        [m.group(1) for m in TOKEN.finditer('  have h := t.main r c_MB_NOSUCH')] == ['c_MB_NOSUCH'])
    for src in ('theorem c_MB_IS_REAL (x : Nat) : True := trivial',
                'def c_MB_IS_REAL : Nat := 0',
                'theorem f (c_MB_IS_REAL : Nat) : True := trivial',
                'theorem g {c_MB_IS_REAL : Nat} : True := trivial',
                '  intro c_MB_IS_REAL',
                '  \u2200 c_MB_IS_REAL, True'):
        chk(f'binder collides: {src[:46]!r}',
            any(g == 'c_MB_IS_REAL' for m in BINDER.finditer('\n' + src) for g in m.groups() if g))
    for src in ('  t.main r c_MB_IS_REAL = 0',
                '  t.main r (c_MB_E + k) = 1',
                '  t.main (g * 256 + k) c_MB_IS_REAL = 0',
                '  K.main r c_MB_IS_REAL',
                '  exact (if b then c_MB_P3_191 else c_MB_P1_191)'):
        chk(f'expression is a use, not a collision: {src.strip()[:44]!r}',
            not any(g for m in BINDER.finditer('\n' + src) for g in m.groups() if g)
            and bool(TOKEN.search(src)))
    return 0 if ok else 1


def main(argv):
    if '--selftest' in argv:
        return selftest()
    rows = load_table()
    smap, width = build(rows)
    files = declared_files()
    used = used_columns(list(files) + GENERATOR_WRITTEN, smap)
    missing = sorted(c for c in used if c not in smap)
    if missing:
        print(f'  COLSYM   {len(missing)} column(s) named by a declared file are not in the AIR column '
              f'table: {missing[:8]}. Either they belong to another AIR\'s trace or the table is '
              f'incomplete (ci/check_column_table.py).')
        return 1
    clash = collisions(smap)
    if clash:
        for name, fs in sorted(clash.items())[:8]:
            print(f'  COLSYM   the spelling `{name}` is used as an ordinary identifier in '
                  f'{", ".join(sorted(fs)[:3])}. A notation reserves a GLOBAL token, so emitting it would '
                  f'stop those files parsing even though they never mention this module — the '
                  f'AggFullHistory `CR` failure. Rename the identifier or the column.')
        return 1
    text = render(smap, width, used, files)
    bad = [a for a in argv if a.startswith('-') and a not in ('--check', '--selftest')]
    if bad:
        print(f'  unknown option(s) {bad}; this tool takes --check or no argument')
        return 2
    if '--check' in argv:
        if not os.path.isfile(OUT):
            print(f'  COLSYM   formal/Specie/Gen/AirColumnSymbols.lean is absent — regenerate it')
            return 1
        if open(OUT, encoding='utf-8').read() != text:
            print(f'  COLSYM   formal/Specie/Gen/AirColumnSymbols.lean is STALE against the AIR column table '
                  f'or the declared file list (python3 ci/lean/gen_column_symbols.py)')
            return 1
        print(f'  ok        AIR column symbols current: {len(used)} symbol(s) for {len(files)} declared '
              f'file(s) and {len(GENERATOR_WRITTEN)} generator-written one(s)')
        return 0
    open(OUT, 'w', encoding='utf-8').write(text)
    print(f'wrote formal/Specie/Gen/AirColumnSymbols.lean: {len(used)} symbol(s) for '
          f'{len(files) + len(GENERATOR_WRITTEN)} file(s)')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
