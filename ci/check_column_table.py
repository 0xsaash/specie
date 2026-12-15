#!/usr/bin/env python3
"""Check that block_tx24::COLUMNS names every column of the main-trace chain, and nothing else.

The chain is re-derived from the AIR source by shape: a constant is a member if it is the head
(`= 0`) or reads `<member> + <offset>`, transitively. The table must contain exactly those members,
each entry must pair a name with its own constant, and the emitted golden file must name the same
set. A column added to the chain but not the table would get no Lean symbol; a width or count in
the table would be read as a column. The preprocessed selector space is a separate space and is
not part of the chain. The WOTS extension sub-chains are checked the same way.
Run with --selftest to run mutation controls against a temporary copy.
"""
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
AIR = os.path.join(ROOT, 'prover', 'validity', 'src', 'air', 'block_tx24.rs')
GOLDEN = os.path.join(ROOT, 'formal', 'extracted', 'block_tx24_column_table.txt')

MB_AIR = os.path.join(ROOT, 'prover', 'validity', 'src', 'air', 'multi_wots_batch24.rs')
XM_AIR = os.path.join(ROOT, 'prover', 'validity', 'src', 'air', 'block_wots24.rs')
EXT_GOLDEN = os.path.join(ROOT, 'formal', 'extracted', 'block_wots24_column_table.txt')
EXT_CHAINS = [('COLUMNS', 'MB_', 20, MB_AIR), ('XMSS_COLUMNS', 'XM_', 10, XM_AIR)]

DECL = re.compile(r'^(?:pub )?const ([A-Z][A-Z0-9_]*): usize = ([^;]+);', re.M)
HEAD = re.compile(r'^0$')
STEP = re.compile(r'^([A-Z][A-Z0-9_]*)\s*\+\s*.+$')
TABLE = re.compile(r'pub const COLUMNS: &\[\(&str, usize\)\] = &\[(.*?)\n\];', re.S)
ENTRY = re.compile(r'\(\s*"([A-Z][A-Z0-9_]*)"\s*,\s*([A-Z][A-Z0-9_]*)\s*\)')

# A derivation that stops early agrees with a table missing the same columns,
# so the chain size is checked on its own.
MEMBER_FLOOR = 200


def chain_members(src):
    """Derive the main-trace chain by shape; return its members in order and all declarations."""
    decls = [(n, e.strip()) for n, e in DECL.findall(src)]
    heads = [n for n, e in decls if HEAD.match(e)]
    if not heads:
        return None, decls
    mset, order = {heads[0]}, [heads[0]]
    for _ in range(200):
        progress = False
        for name, expr in decls:
            if name in mset:
                continue
            m = STEP.match(expr)
            if m and m.group(1) in mset:
                mset.add(name)
                order.append(name)
                progress = True
        if not progress:
            break
    return order, decls


def table_entries(src, export='COLUMNS'):
    m = re.search(r'pub const ' + export + r': &\[\(&str, usize\)\] = &\[(.*?)\n\];', src, re.S)
    if not m:
        return None
    return re.findall(r'\(\s*"([A-Z][A-Z0-9_]*)"\s*,\s*([A-Z][A-Z0-9_]*)\s*\)', m.group(1))


def extension_problems():
    """Yield problems with the WOTS sub-chains and with the composed table's join."""
    errs = []
    if not os.path.isfile(EXT_GOLDEN):
        return [f'{os.path.relpath(EXT_GOLDEN, ROOT)} is absent — the WOTS extension table has never been '
                f'written, so every column above block_tx24\'s WIDTH has no symbol and the proofs over that '
                f'region cannot be re-pointed. Regenerate with EXTRACT_WRITE=1.']
    rows = [ln.rstrip('\n').split('\t') for ln in open(EXT_GOLDEN, encoding='utf-8')
            if ln.strip() and not ln.startswith('#')]
    by_name = {r[0]: int(r[1]) for r in rows}
    if len(by_name) != len(rows):
        errs.append('the WOTS extension table names a column twice')

    for export, tag, floor, path in EXT_CHAINS:
        src = open(path, encoding='utf-8').read()
        members, _decls = chain_members(src)
        entries = table_entries(src, export)
        if members is None:
            errs.append(f'{os.path.basename(path)} declares no `const X: usize = 0;`, so its chain has no '
                        f'head and this check parsed nothing')
            continue
        if entries is None:
            errs.append(f'`pub const {export}` is absent from {os.path.basename(path)} — without it the '
                        f'WOTS extension has no source and this half of the table cannot be derived')
            continue
        if len(members) < floor:
            errs.append(f'{os.path.basename(path)}: the chain derived {len(members)} member(s), below the '
                        f'floor of {floor} — the derivation stopped following it')
        named = {c for _n, c in entries}
        missing = [m for m in members if m not in named]
        if missing:
            errs.append(f'{os.path.basename(path)}: {len(missing)} chain member(s) are not named in '
                        f'{export}: {missing[:6]} — a column the AIR constrains with no symbol')
        for n, c in entries:
            if not n.startswith(tag):
                errs.append(f'{os.path.basename(path)}: {export} entry `{n}` lacks the `{tag}` tag. A '
                            f'column symbol is a GLOBAL token and the absolute table is one space, so an '
                            f'untagged name is both ambiguous and a collision risk')
                break
        absent = sorted({n for n, _c in entries} - set(by_name))
        if absent:
            errs.append(f'{export}: {len(absent)} entry(ies) are missing from the composed table: '
                        f'{absent[:6]} — the table is stale against the AIR')
    return errs


def survey(air_path=AIR, golden_path=GOLDEN):
    src = open(air_path, encoding='utf-8').read()
    members, decls = chain_members(src)
    entries = table_entries(src)
    golden = None
    if os.path.isfile(golden_path):
        golden = [ln.split('\t')[0] for ln in open(golden_path, encoding='utf-8')
                  if ln.strip() and not ln.startswith('#')]
    return members, decls, entries, golden


def main(argv):
    if '--selftest' in argv:
        return selftest()
    members, decls, entries, golden = survey()
    errs = list(extension_problems())

    if members is None:
        errs.append('the AIR declares no `const X: usize = 0;`, so the chain has no head and this check '
                    'parsed nothing — the declaration syntax has moved.')
        members = []
    if entries is None:
        errs.append('`pub const COLUMNS: &[(&str, usize)]` is absent from the AIR, or its shape changed so '
                    'this check cannot read it. Without the table the Lean column symbols have no source.')
        entries = []

    probe = ('const AAA: usize = 0;\nconst BBB: usize = AAA + 7;\nconst CCC: usize = 29;\n'
             'pub const COLUMNS: &[(&str, usize)] = &[\n    ("AAA", AAA),\n    ("BBB", BBB),\n];\n')
    p_members, _ = chain_members(probe)
    p_entries = table_entries(probe)
    if p_members != ['AAA', 'BBB']:
        errs.append(f'the chain derivation no longer follows its own control text (got {p_members}); it '
                    f'must take the `= 0` head and a `<member> + <offset>` step, and leave a literal out.')
    if p_entries != [('AAA', 'AAA'), ('BBB', 'BBB')]:
        errs.append(f'the table pattern no longer reads its own control text (got {p_entries}).')

    if len(members) < MEMBER_FLOOR:
        errs.append(f'the chain derivation found {len(members)} member(s), below the floor of '
                    f'{MEMBER_FLOOR}. A derivation that stops early AGREES with a table that is missing '
                    f'the same columns, so the size is checked on its own.')

    named = [n for n, _ in entries]
    for name, const in entries:
        if name != const:
            errs.append(f'`COLUMNS` pairs "{name}" with the constant `{const}`. An entry must name its own '
                        f'constant, or the table states a column number that was chosen rather than read.')

    missing = [n for n in members if n not in set(named)]
    extra = [n for n in named if n not in set(members)]
    if missing:
        errs.append(f'{len(missing)} chain column(s) are NOT in `COLUMNS`: {missing[:8]}'
                    f'{"…" if len(missing) > 8 else ""}. Each one has no Lean symbol, so every hand-written '
                    f'reference to it stays a bare literal that survives a column move.')
    if extra:
        errs.append(f'{len(extra)} `COLUMNS` entr(ies) are not chain members: {extra[:8]}. A width or a '
                    f'count listed as a column is read as the column of that number.')

    if golden is None:
        errs.append(f'{os.path.relpath(GOLDEN, ROOT)} is absent. Regenerate with EXTRACT_WRITE=1 '
                    f'cargo test --release --test pq_w24_constraint_extract extract_grouping_constraints')
    else:
        g_only = sorted(set(golden) - set(named))
        t_only = sorted(set(named) - set(golden))
        if g_only or t_only:
            errs.append(f'the emitted golden and the table disagree: {len(g_only)} only in the golden '
                        f'{g_only[:5]}, {len(t_only)} only in the table {t_only[:5]}. The golden is stale — '
                        f're-run the extraction.')

    for e in errs:
        print(f'  COLUMNS  {e}')
    if errs:
        print(f'column table: {len(errs)} problem(s)')
        return 1
    print(f'column table: {len(members)} chain column(s), every one named in `block_tx24::COLUMNS` and in '
          f'{os.path.relpath(GOLDEN, ROOT)}; every entry pairs a name with its own constant')
    return 0


def selftest():
    """Run mutation controls on a temporary copy to show the check can fail."""
    import shutil
    import subprocess
    import tempfile
    src = open(AIR, encoding='utf-8').read()
    before = __import__('hashlib').sha256(src.encode()).hexdigest()
    ok = True
    with tempfile.TemporaryDirectory(prefix='coltable-selftest-') as td:
        air = os.path.join(td, 'air.rs')
        gold = os.path.join(td, 'golden.txt')
        shutil.copy(GOLDEN, gold)

        def run(mutated_src, golden_path=None, label=''):
            open(air, 'w', encoding='utf-8').write(mutated_src)
            members, decls, entries, golden = survey(air, golden_path or gold)
            named = [n for n, _ in (entries or [])]
            bad = (entries is None
                   or any(n != c for n, c in entries)
                   or [n for n in (members or []) if n not in set(named)]
                   or [n for n in named if n not in set(members or [])])
            print(f'  {"ok  " if bad else "FAIL"} {label}')
            return bool(bad)

        one = re.search(r'\n    \("([A-Z][A-Z0-9_]*)", \1\),', src).group(0)
        ok &= run(src.replace(one, '', 1), label='a chain column dropped from COLUMNS is caught')
        ok &= run(src.replace('pub const COLUMNS: &[(&str, usize)] = &[',
                              'pub const COLUMNS: &[(&str, usize)] = &[\n    ("FD_SLACK_BITS", FD_SLACK_BITS),', 1),
                  label='a width listed as a column is caught')
        m = re.search(r'\n    \("([A-Z][A-Z0-9_]*)", \1\),', src)
        ok &= run(src.replace(m.group(0), f'\n    ("{m.group(1)}", WIDTH),', 1),
                  label='an entry naming another constant is caught')
        ok &= run(re.sub(r'pub const COLUMNS: &\[\(&str, usize\)\] = &\[.*?\n\];', '', src, flags=re.S),
                  label='the table removed outright is caught')

    after = __import__('hashlib').sha256(open(AIR, encoding='utf-8').read().encode()).hexdigest()
    if after != before:
        print('  FAIL the selftest modified the real AIR source')
        ok = False
    else:
        print('  ok   the real AIR source is byte-identical after the controls')
    print(f'==== column table selftest: {"GREEN" if ok else "FAILED"} ====')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
