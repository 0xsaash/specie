#!/usr/bin/env python3
"""Replace handwritten main-trace column numbers with generated column symbols.

Usage: rename_to_column_symbols.py [--check | --write | --selftest]
  (no flag)   report, per declared file, which column literals can be rewritten
  --write     rewrite them and add the symbol import and `open`
  --check     fail if any declared file still names a column as a bare literal, or if its
              claim to the block trace is not supported by the columns it uses
  --selftest  run controls over the accessor pattern and the rewrite
Column symbols and the declared file list come from gen_column_symbols. Comments, golden anchor
lines and preprocessed-trace accessors (`pr`) are never rewritten.
"""

import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_column_symbols import (load_table, build, declared_files, comment_lines,
                                ACCESSOR as ACCESSOR_RE)
import gen_extracted_air_spaces as air_spaces

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
MARKER = 'AUTO-GENERATED'

LIT = re.compile(r'(?<![A-Za-z0-9_])(' + ACCESSOR_RE + r')\s+(\d+)(?![0-9])')
SYMREF = re.compile(r'(?<![A-Za-z0-9_])' + ACCESSOR_RE + r'\s+(c_[A-Za-z0-9_]+)(?![A-Za-z0-9_])')


def symbol_map():
    """Returns the column-to-symbol map for the block trace and the trace width."""
    smap, width = build(load_table())
    return {col: name for col, (name, _b, _o) in smap.items()}, width


def protected(lines, i, comments=None):
    """True for a comment, golden anchor, or the golden's generated definition line."""
    if comments is not None and i in comments:
        return True
    s = lines[i].strip()
    if s.startswith('--') or s.startswith('/-'):
        return True
    if s.startswith('-- GOLDEN'):
        return True
    prev = lines[i - 1].strip() if i else ''
    return s.startswith('def g') and prev.startswith('-- GOLDEN')


def scan(rel, text, smap, width):
    """Lists column literals in a file with their symbol, or the reason they are left alone."""
    out = []
    lines = text.split('\n')
    comments = comment_lines(text)
    for i, ln in enumerate(lines):
        for m in LIT.finditer(ln):
            col = int(m.group(2))
            if i in comments:
                out.append((i + 1, col, None, 'in a comment — documentation, left as a numeral'))
            elif protected(lines, i, comments):
                out.append((i + 1, col, None, 'golden anchor'))
            elif col >= width:
                out.append((i + 1, col, None, f'column {col} is outside this AIR (width {width})'))
            elif col not in smap:
                out.append((i + 1, col, None, 'no symbol for this column'))
            else:
                out.append((i + 1, col, smap[col], None))
    return out


def rewrite(text, smap, width):
    """Replaces column literals with symbols outside protected lines; returns text and count."""
    lines = text.split('\n')
    comments = comment_lines(text)
    n = 0
    for i, ln in enumerate(lines):
        if protected(lines, i, comments):
            continue

        def sub(m):
            nonlocal n
            acc, col = m.group(1), int(m.group(2))
            if col >= width or col not in smap:
                return m.group(0)
            n += 1
            return f'{acc} {smap[col]}'

        lines[i] = LIT.sub(sub, ln)
    return '\n'.join(lines), n


def space_evidence(rel, text, smap, width):
    """Returns problems if a file's use of the block trace is not supported by its columns."""
    probs = []
    foreign = air_spaces.foreign_namespaces()
    named = sorted({sp for ns, sp in foreign.items()
                    if re.search(r'(?<![A-Za-z0-9_.])' + re.escape(ns) + r'(?![A-Za-z0-9_])', text)})
    if named:
        probs.append(f'{rel} is declared on the block trace but reasons about {", ".join(named)} — a '
                     f'block_tx24 symbol substituted into another trace\'s column is wrong and compiles')
    rev = {name: col for col, name in smap.items()}
    used = set()
    lines = text.split('\n')
    comments = comment_lines(text)
    for i, ln in enumerate(lines):
        if protected(lines, i, comments):
            continue
        used |= {int(m.group(2)) for m in LIT.finditer(ln)}
        used |= {rev[m.group(1)] for m in SYMREF.finditer(ln) if m.group(1) in rev}
    over = sorted(c for c in used if c >= width)
    if over:
        probs.append(f'{rel} names {len(over)} column(s) at or above block_tx24\'s WIDTH {width}: '
                     f'{over[:6]} — those are the WOTS extension and need their own table')
    block = air_spaces.constrained('block')
    outside = sorted(c for c in used if c < width and c not in block)
    if outside:
        probs.append(f'{rel} names {len(outside)} column(s) that NO block-trace gate constrains: '
                     f'{outside[:6]} — either the file is not on this trace, or the column is retired')
    return probs


def ensure_import(text):
    """Adds the symbol import and `open Specie.AirCol` when missing."""
    lines = text.split('\n')
    changed = False
    if 'import Specie.Gen.AirColumnSymbols' not in text:
        last = max((i for i, l in enumerate(lines) if l.startswith('import ')), default=-1)
        if last < 0:
            return text, False
        lines.insert(last + 1, 'import Specie.Gen.AirColumnSymbols')
        changed = True
    if 'open Specie.AirCol' not in text:
        ns = next((i for i, l in enumerate(lines) if l.startswith('namespace ')), None)
        if ns is None:
            return '\n'.join(lines), changed
        lines.insert(ns + 1, '')
        lines.insert(ns + 2, '-- the generated main-trace column symbols, so a column is named rather than numbered')
        lines.insert(ns + 3, 'open Specie.AirCol')
        changed = True
    return '\n'.join(lines), changed


def selftest():
    """Runs controls checking which accessors are rewritten and which are left alone."""
    smap = {2952: 'c_CB2', 5060: 'c_BFN_BB'}
    bad = 0

    def ck(name, got, want):
        nonlocal bad
        if got == want:
            print(f'  ok   {name}')
        else:
            print(f'  FAIL {name}: got {got!r}, want {want!r}')
            bad += 1

    ck('`l N` is read', [(m.group(1), m.group(2)) for m in LIT.finditer('x = l 2952')], [('l', '2952')])
    ck('`hcanon N` is read', [(m.group(1), m.group(2)) for m in LIT.finditer('exact hcanon 5060')],
       [('hcanon', '5060')])
    ck('`lp 8` is not a column', LIT.findall('have h : lp 8 = 1'), [])
    ck('`pub_ 90` is not a column', LIT.findall('x = pub_ 90'), [])
    ck('`l` keeps its accessor', rewrite('  x = l 2952', smap, 6053)[0], '  x = l c_CB2')
    ck('`hcanon` keeps its accessor', rewrite('  exact hcanon 5060', smap, 6053)[0],
       '  exact hcanon c_BFN_BB')
    ck('`fin` keeps its accessor', rewrite('  x = fin 2952', smap, 6053)[0], '  x = fin c_CB2')
    ck('`t.main` keeps its row', rewrite('  x = t.main r 2952', smap, 6053)[0],
       '  x = t.main r c_CB2')
    ck('`tr` keeps its row', rewrite('  x = tr i 2952', smap, 6053)[0], '  x = tr i c_CB2')
    ck('`pr` is NEVER rewritten (preprocessed)', rewrite('  x = pr i 2952', smap, 6053)[0],
       '  x = pr i 2952')
    ck('`t.pp` is never rewritten', rewrite('  x = t.pp r 8', smap, 6053)[0], '  x = t.pp r 8')
    ck('a hypothesis named hfin is untouched', rewrite('  exact hfin 2952', smap, 6053)[0],
       '  exact hfin 2952')
    ck('an out-of-AIR column is left alone', rewrite('  x = l 8555', smap, 6053)[0], '  x = l 8555')
    ck('a GOLDEN anchor is left alone',
       rewrite('-- GOLDEN: l[2952]\ndef g_x := l 2952', smap, 6053)[0],
       '-- GOLDEN: l[2952]\ndef g_x := l 2952')
    print(f'selftest: {bad} failure(s)')
    return 1 if bad else 0


def main(argv):
    if '--selftest' in argv:
        return selftest()
    write = '--write' in argv
    check = '--check' in argv
    smap, width = symbol_map()
    rc = 0
    for rel, why in sorted(declared_files().items()):
        path = os.path.join(ROOT, 'formal', rel)
        if not os.path.isfile(path):
            print(f'  COLREF   {rel} is declared but absent'); rc = 1; continue
        text = open(path, encoding='utf-8').read()
        if MARKER in text.split('\n', 1)[0]:
            print(f'  COLREF   {rel} is GENERATED — it must not be declared here, its literals are the '
                  f'drift detector'); rc = 1; continue
        for p in space_evidence(rel, text, smap, width):
            print(f'  COLSPACE {p}')
            rc = 1
        found = scan(rel, text, smap, width)
        todo = [f for f in found if f[2]]
        blocked = [f for f in found if not f[2]]
        if check:
            if todo:
                print(f'  COLREF   {rel} still names {len(todo)} column(s) as a bare literal '
                      f'(e.g. line {todo[0][0]}: {todo[0][1]} -> {todo[0][2]}); run '
                      f'ci/lean/rename_to_column_symbols.py --write')
                rc = 1
            continue
        print(f'{rel}: {len(todo)} rewritable, {len(blocked)} left alone')
        for ln, col, _s, reason in blocked:
            print(f'    line {ln}: column {col} — {reason}')
        if write and todo:
            new, n = rewrite(text, smap, width)
            new, added = ensure_import(new)
            open(path, 'w', encoding='utf-8').write(new)
            print(f'    rewrote {n} reference(s){" and added the import" if added else ""}')
    if check and rc == 0:
        print(f'  ok        every declared file names its columns by symbol, and its claim to the block '
              f'trace is mechanical ({len(declared_files())} file(s))')
    return rc


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
