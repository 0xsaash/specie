#!/usr/bin/env python3
"""Assign each generated Lean module to the AIR trace whose columns it names.

The extracted constraint modules number columns within one AIR trace (block, work, and others), and
the same column number means different things in different traces. This script derives, for every
generated module, which trace (space) its column numbers belong to, and writes the table to
ci/lean/extracted_air_spaces.tsv for the other Lean generators to load.

Usage: `ci/lean/gen_extracted_air_spaces.py` (writes the table), `--check` (exit 1 if the table is
stale or the derivation looks blind), `--selftest` (run the internal self-tests).
"""

import argparse
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
EXTRACTOR = os.path.join(ROOT, 'prover', 'validity', 'tests', 'pq_w24_constraint_extract.rs')
FORMAL = os.path.join(ROOT, 'formal', 'Specie')
AIR_SRC = os.path.join(ROOT, 'prover', 'validity', 'src')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'extracted_air_spaces.tsv')

BLOCK_AIRS = ('BlockAir', 'BlockWotsAir')

AIR_BIND = re.compile(r'let air\s*(?::[^=]*)?=\s*([A-Za-z_][A-Za-z0-9_]*)')
LEAN_PATH = re.compile(r'lean_path:.*formal/Specie/(?:[A-Za-z0-9]+/)*([A-Za-z0-9]+)\.lean')
COL = re.compile(r'\((?:l|n) (\d+)\)')
LIFT_COL = re.compile(r'\.(?:main|b)\s+(?:[A-Za-z_][A-Za-z0-9_]*\s+)?(\d+)')
SYM_COL = re.compile(r'notation:max "[a-z]_[A-Za-z0-9_]+" => \((\d+) : Nat\)')
PUB = re.compile(r'\(pub_ (\d+)\)')
LIFT_REGION = re.compile(r'[Ff]ield lift of region `(\S+?)`')
MARKER = '-- AUTO-GENERATED'

VOCABULARY = {
    'AirColumnSymbols.lean': ('block', 'c_',
                              ['block_tx24_column_table.txt', 'block_wots24_column_table.txt']),
    'WorkColumnSymbols.lean': ('Work24Air', 'w_', ['work24_column_table.txt']),
}
ROLES = ('gates', 'symbols', 'lift', 'pi', 'none')


def derive():
    lines = open(EXTRACTOR, encoding='utf-8').read().split('\n')
    binds = [(i, m.group(1)) for i, ln in enumerate(lines) for m in [AIR_BIND.search(ln)] if m]
    out = {}
    for i, ln in enumerate(lines):
        m = LEAN_PATH.search(ln)
        if not m:
            continue
        prev = [a for (j, a) in binds if j < i]
        if not prev:
            out[m.group(1) + '.lean'] = None
            continue
        out[m.group(1) + '.lean'] = prev[-1]
    return out


HEADER_AIR = re.compile(r'^-- AUTO-GENERATED from ([A-Za-z_][A-Za-z0-9_]*)::eval')


def derive_from_headers():
    out = {}
    for fn in sorted(os.path.relpath(os.path.join(dp, f), FORMAL) for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')):
        if not fn.endswith('.lean'):
            continue
        first = open(os.path.join(FORMAL, fn), encoding='utf-8').readline()
        if not first.startswith(MARKER):
            continue
        m = HEADER_AIR.match(first)
        if m:
            out[os.path.basename(fn)] = m.group(1)
    return out


def rust_types():
    names = set()
    for root, dirs, fs in os.walk(AIR_SRC):
        dirs[:] = [d for d in dirs if d != 'vendor']
        for fn in fs:
            if fn.endswith('.rs'):
                s = open(os.path.join(root, fn), encoding='utf-8', errors='replace').read()
                names |= set(re.findall(r'pub struct ([A-Za-z_][A-Za-z0-9_]*)', s))
    return names


def strip_comments(src):
    src = re.sub(r'/-.*?-/', '', src, flags=re.S)
    return re.sub(r'--[^\n]*', '', src)


def generated_modules():
    out = {}
    for fn in sorted(os.path.relpath(os.path.join(dp, f), FORMAL) for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')):
        if not fn.endswith('.lean'):
            continue
        raw = open(os.path.join(FORMAL, fn), encoding='utf-8').read()
        if not raw.startswith(MARKER):
            continue
        src = strip_comments(raw)
        ns = re.search(r'^namespace (\S+)', src, re.M)
        reg = LIFT_REGION.search(raw)
        cols = {
            'gates': {int(m.group(1)) for m in COL.finditer(src)},
            'symbols': {int(m.group(1)) for m in SYM_COL.finditer(src)},
            'lift': {int(m.group(1)) for m in LIFT_COL.finditer(src)},
            'pi': {int(m.group(1)) for m in PUB.finditer(src)},
        }
        role = next((r for r in ROLES if cols.get(r)), 'none')
        out[os.path.basename(fn)] = {'ns': ns.group(1) if ns else '', 'region': reg.group(1) if reg else None,
                   'role': role, 'cols': cols.get(role, set()), 'all': cols}
    return out


def table_tops():
    out = {}
    d = os.path.join(ROOT, 'formal', 'extracted')
    for fn in os.listdir(d):
        if not fn.endswith('_column_table.txt'):
            continue
        vals = []
        for line in open(os.path.join(d, fn), encoding='utf-8'):
            line = line.strip()
            if line and not line.startswith('#'):
                vals.append(int(line.split('\t')[1]))
        if vals:
            out[fn] = max(vals)
    return out


def _resolve(fn):
    for dp, _, fns in os.walk(FORMAL):
        for f in fns:
            if f == fn:
                return os.path.join(dp, f)
    return os.path.join(FORMAL, fn)


def verify_vocabularies(mods):
    probs = []
    tops = table_tops()
    for fn, (space, prefix, tables) in sorted(VOCABULARY.items()):
        if fn not in mods:
            probs.append(f'{fn} is declared a symbol vocabulary of `{space}` but is not a generated '
                         f'module -- drop the entry or restore the module')
            continue
        src = strip_comments(open(_resolve(fn), encoding='utf-8').read())
        syms = re.findall(r'notation:max "([^"]+)"', src)
        off = sorted({t for t in syms if not t.startswith(prefix)})
        if off:
            probs.append(f'{fn} is declared the `{prefix}` vocabulary of `{space}` but {len(off)} of its '
                         f'symbols carry another prefix: {off[:6]}')
        if (prefix == 'c_') != (space == 'block'):
            probs.append(f'{fn}: prefix `{prefix}` and space `{space}` disagree -- `c_` is the block '
                         f'trace\'s vocabulary and every other space carries its own prefix')
        missing = [t for t in tables if t not in tops]
        if missing:
            probs.append(f'{fn} is bounded by {missing}, which is not a committed column table')
            continue
        top = max(tops[t] for t in tables)
        vals = mods[fn]['all']['symbols']
        over = sorted(v for v in vals if v > top)
        if over:
            probs.append(f'{fn} names column(s) {over[:6]} above {top}, the top of {tables} -- it is '
                         f'not a vocabulary of `{space}`')
    return probs


def rows():
    probs = []
    attrib = derive()
    from_header = derive_from_headers()
    types = rust_types()
    mods = generated_modules()
    emitted = sorted(fn for fn, m in mods.items() if m['role'] in ('gates', 'pi'))

    for fn in emitted:
        a, b = attrib.get(fn), from_header.get(fn)
        if b is None:
            probs.append(f'{fn} has no `-- AUTO-GENERATED from <Air>::eval` header — the second, independent '
                         f'derivation of its trace is unavailable, so the extractor walk would be unchecked')
        elif a is not None and a != b:
            probs.append(f'{fn}: the extractor binding says `{a}` and the module\'s own header says `{b}`. '
                         f'One is wrong and a column read under the wrong trace is the failure this table '
                         f'prevents; reconcile before regenerating')
    probs += verify_vocabularies(mods)

    ns2mod = {m['ns']: fn for fn, m in mods.items() if m['role'] == 'gates' and m['ns']}
    table = []
    for fn, m in sorted(mods.items()):
        role, cols, ns = m['role'], m['cols'], m['ns']
        if role in ('gates', 'pi'):
            air = attrib.get(fn)
            if air is None:
                probs.append(f'{fn} names {len(cols)} {role} number(s) but the extractor does not attribute '
                             f'it to any AIR — add its Region literal, or its numbers belong to no known '
                             f'trace')
                continue
            if air not in types:
                probs.append(f'{fn} is attributed to `{air}`, which is not a `pub struct` under prover/validity/src '
                             f'— the derivation picked up something that is not an AIR')
                continue
            space = 'block' if air in BLOCK_AIRS else air
        elif role == 'lift':
            src_mod = ns2mod.get(m['region'] or '')
            if src_mod is None:
                probs.append(f'{fn} is a field lift of region `{m["region"]}`, which no generated gate '
                             f'module declares — its {len(cols)} column number(s) then belong to a trace '
                             f'this table cannot name')
                continue
            air = attrib.get(src_mod)
            space = 'block' if air in BLOCK_AIRS else air
        elif role == 'symbols':
            if fn not in VOCABULARY:
                probs.append(f'{fn} holds {len(cols)} column symbol(s) but no space is declared for it — '
                             f'add it to VOCABULARY with the reason, or its symbols name no known trace')
                continue
            space, air = VOCABULARY[fn][0], '-'
        else:
            air, space = '-', '-'
        table.append((fn, air, space, role, ns, len(cols),
                      min(cols) if cols else '-', max(cols) if cols else '-'))

    missing = sorted(set(mods) - {r[0] for r in table})
    if missing and not probs:
        probs.append(f'{len(missing)} generated module(s) got no row and no problem was raised, so the '
                     f'table is not closed over the generated set: {missing[:6]}')
    return table, probs


def render(table):
    n_block = sum(1 for r in table if r[2] == 'block')
    spaces = sorted({r[2] for r in table} - {'-'})
    out = [
        '# Extracted module to AIR trace space, derived from pq_w24_constraint_extract.rs.',
        '# Column numbers are scoped to their trace; `block` covers BlockAir and BlockWotsAir.',
        '# Only `gates` rows contribute constrained columns to the dead-column baseline.',
        f'# {len(table)} module(s), {n_block} on the block trace, {len(spaces)} space(s): {", ".join(spaces)}',
        f'# roles: {", ".join(f"{r}={sum(1 for x in table if x[3] == r)}" for r in ROLES)}',
        '# module\tair\tspace\trole\tnamespace\tn_cols\tlo\thi',
    ]
    for r in table:
        out.append('\t'.join(str(x) for x in r))
    return '\n'.join(out) + '\n'


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--selftest', action='store_true')
    args = ap.parse_args(argv)
    if args.selftest:
        return selftest()

    table, probs = rows()
    if len(table) < 100:
        probs.append(f'only {len(table)} module(s) attributed — the table is one row per GENERATED module '
                     f'and there are far more than that, so an enumeration went blind')
    if sum(1 for r in table if r[3] == 'lift') < 30:
        probs.append(f'only {sum(1 for r in table if r[3] == "lift")} field lift(s) in the table — the '
                     f'lift accessor forms must cover the 42 modules in this table')
    if sum(1 for r in table if r[2] == 'block') < 40:
        probs.append('fewer than 40 modules on the block trace — the block AIR names changed or the parse broke')
    if len({r[2] for r in table}) < 5:
        probs.append(f'only {len({r[2] for r in table})} space(s) found — the non-block AIRs are the whole '
                     f'point of this table, and a parse that collapses them to one reproduces the bug')
    for p in probs:
        print(f'  AIRSPACE {p}')
    if probs:
        return 1
    text = render(table)
    if args.check:
        if not os.path.exists(OUT):
            print('  AIRSPACE ci/lean/extracted_air_spaces.tsv is absent — regenerate it')
            return 1
        if open(OUT, encoding='utf-8').read() != text:
            print('  AIRSPACE ci/lean/extracted_air_spaces.tsv is STALE against the extractor '
                  '(python3 ci/lean/gen_extracted_air_spaces.py)')
            return 1
        spaces = sorted({r[2] for r in table} - {'-'})
        print(f'  ok       extracted column spaces current: {len(table)} module(s) over {len(spaces)} AIR '
              f'trace(s), {sum(1 for r in table if r[2] == "block")} on the block trace, '
              f'{sum(1 for r in table if r[3] == "gates")} holding gates')
        return 0
    open(OUT, 'w', encoding='utf-8').write(text)
    print(f'wrote ci/lean/extracted_air_spaces.tsv: {len(table)} module(s)')
    return 0


def golden_cols(src):
    out = set()
    for m in re.finditer(r'^-- GOLDEN: (.*)$', src, re.M):
        out |= {int(c) for c in re.findall(r'[ln]\[(\d+)\]', m.group(1))}
    return out


def constrained(space='block'):
    spaces = load()
    roles = load_roles()
    cols = set()
    for fn in sorted(os.path.relpath(os.path.join(dp, f), FORMAL) for dp, _, fns in os.walk(FORMAL) for f in fns if f.endswith('.lean')):
        if not fn.endswith('.lean'):
            continue
        src = open(os.path.join(FORMAL, fn), encoding='utf-8').read()
        if src.startswith(MARKER):
            if spaces.get(os.path.basename(fn)) != space or roles.get(os.path.basename(fn)) != 'gates':
                continue
            cols |= {int(m.group(1)) for m in COL.finditer(src)}
        elif space == 'block':
            cols |= golden_cols(src)
    return cols


def foreign_namespaces():
    out = {}
    roles = load_roles()
    for mod, space in load().items():
        if space in ('block', '-') or roles.get(mod) not in ('gates', 'pi'):
            continue
        p = os.path.join(FORMAL, mod)
        if not os.path.isfile(p):
            continue
        m = re.search(r'^namespace (\S+)', open(p, encoding='utf-8').read(), re.M)
        if m:
            out[m.group(1)] = space
    return out


def load_roles(path=OUT):
    out = {}
    for line in open(path, encoding='utf-8'):
        line = line.rstrip('\n')
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split('\t')
        out[f[0]] = f[3]
    return out


def load(path=OUT):
    out = {}
    for line in open(path, encoding='utf-8'):
        line = line.rstrip('\n')
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split('\t')
        out[f[0]] = f[2]
    return out


def selftest():
    bad = 0

    def ck(name, got, want):
        nonlocal bad
        if got == want:
            print(f'  ok   {name}')
        else:
            print(f'  FAIL {name}: got {got!r}, want {want!r}')
            bad += 1

    table, probs = rows()
    ck('no problems on the current tree', probs, [])
    spaces = {r[0]: r[2] for r in table}
    ck('ExtractedWork is work24, not block', spaces.get('ExtractedWork.lean'), 'Work24Air')
    ck('ExtractedRing is ring24, not block', spaces.get('ExtractedRing.lean'), 'Ring24Air')
    ck('ExtractedConservation is block', spaces.get('ExtractedConservation.lean'), 'block')
    ck('ExtractedAuthPath is block (BlockWotsAir extends it)',
       spaces.get('ExtractedAuthPath.lean'), 'block')
    airs = {r[0]: r[1] for r in table}
    ck('  and its AIR is named as BlockWotsAir', airs.get('ExtractedAuthPath.lean'), 'BlockWotsAir')
    roles = {r[0]: r[3] for r in table}
    mods = generated_modules()
    ck('the table is CLOSED over the generated set', sorted(set(mods) - set(spaces)), [])
    ck('  and that set is far larger than the gate modules alone', len(spaces) > 100, True)
    ck('LiftAmount is on the block trace', spaces.get('LiftAmount.lean'), 'block')
    ck('  with role lift, so it feeds no baseline', roles.get('LiftAmount.lean'), 'lift')
    ck('LiftGrouping inherits the bare `Specie.Extracted` region', spaces.get('LiftGrouping.lean'), 'block')
    ck('ExtractedChainIdO13 is in the table', spaces.get('ExtractedChainIdO13.lean'), 'ChainIdFold24Air')
    ck('  with role pi — it names public inputs and no column', roles.get('ExtractedChainIdO13.lean'), 'pi')
    ck('AirColumnSymbols is the block vocabulary', spaces.get('AirColumnSymbols.lean'), 'block')
    ck('WorkColumnSymbols is the work24 vocabulary', spaces.get('WorkColumnSymbols.lean'), 'Work24Air')
    ck('Poseidon2Consts names no trace number', (spaces.get('Poseidon2Consts.lean'),
                                                 roles.get('Poseidon2Consts.lean')), ('-', 'none'))
    ck('every `gates` row is an extracted region',
       sorted(fn for fn, r in roles.items() if r == 'gates' and not fn.startswith('Extracted')), [])
    hdr = derive_from_headers()
    emitted = sorted(fn for fn, m in mods.items() if m['role'] in ('gates', 'pi'))
    ck('the header derivation sees every module the extractor emits', sorted(set(emitted) - set(hdr)), [])
    ck('the headers agree with the extractor walk',
       sorted(fn for fn in emitted
              if derive().get(fn) is not None and hdr.get(fn) != derive().get(fn)), [])
    ck('a header names ExtractedWork as work24', hdr.get('ExtractedWork.lean'), 'Work24Air')
    ck('  and ExtractedAuthPath as BlockWotsAir', hdr.get('ExtractedAuthPath.lean'), 'BlockWotsAir')
    ck('the header pattern reads its own probe',
       HEADER_AIR.match('-- AUTO-GENERATED from Work24Air::eval (option-3 extractor)').group(1), 'Work24Air')
    ck('  and does not match a header without one',
       HEADER_AIR.match('-- AUTO-GENERATED by some other tool'), None)
    probe = ['    let air = Work24Air;', '        lean_path: concat!(X, "/../formal/Specie/ExtractedZ.lean"),']
    binds = [(i, m.group(1)) for i, ln in enumerate(probe) for m in [AIR_BIND.search(ln)] if m]
    ck('the AIR binding pattern reads its own probe', binds, [(0, 'Work24Air')])
    ck('the lean_path pattern reads its own probe',
       [m.group(1) for ln in probe for m in [LEAN_PATH.search(ln)] if m], ['ExtractedZ'])
    ck('a column accessor is read', [m.group(1) for m in COL.finditer('(l 5060) + (n 12)')], ['5060', '12'])
    ck('the lift accessor is read', [m.group(1) for m in LIFT_COL.finditer('have hc_l4376 := C.main r 4376')],
       ['4376'])
    ck('  and the boolean form', [m.group(1) for m in LIFT_COL.finditer('B.b 2887 (by decide) r hr')],
       ['2887'])
    ck('a symbol notation is read',
       [m.group(1) for m in SYM_COL.finditer('notation:max "c_TXIDX" => (4373 : Nat)')], ['4373'])
    ck('a public input is read', [m.group(1) for m in PUB.finditer('((pub_ 13) - (l 2))')], ['13'])
    ck('a lift header names its region',
       LIFT_REGION.search('Field lift of region `Specie.Extracted.Amount`: every listed gate').group(1),
       'Specie.Extracted.Amount')
    ck('  including the BARE region namespace',
       LIFT_REGION.search('Field lift of region `Specie.Extracted`: every listed gate').group(1),
       'Specie.Extracted')
    ck('a comment naming a column is not read as a reference',
       LIFT_COL.search(strip_comments('-- the hypothesis reads `t.main r 256`\nx')), None)
    ck('  and the raw text WOULD have been', bool(LIFT_COL.search('-- reads `t.main r 256`')), True)
    keep = dict(VOCABULARY)
    try:
        globals()['VOCABULARY'] = dict(keep,
                                       **{'AirColumnSymbols.lean': ('Work24Air', 'w_',
                                                                    ['work24_column_table.txt'])})
        ck('a vocabulary declared to the wrong space is reported', bool(verify_vocabularies(mods)), True)
        globals()['VOCABULARY'] = dict(keep,
                                       **{'WorkColumnSymbols.lean': ('block', 'w_',
                                                                     ['block_tx24_column_table.txt'])})
        ck('  and a `w_` vocabulary claimed for the block trace', bool(verify_vocabularies(mods)), True)
        globals()['VOCABULARY'] = keep
        ck('  while the committed declaration is clean', verify_vocabularies(mods), [])
    finally:
        globals()['VOCABULARY'] = keep
    print(f'selftest: {bad} failure(s)')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
