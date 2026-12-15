#!/usr/bin/env python3
"""Check the NativeChecks structure against its field register.

The structure in formal/Specie/Block/BlockComposition.lean is the source of truth.
The register in formal/docs/nativechecks-inventory.md must have the same field count,
one numbered section per field, no unknown fields, no line-number citations, and only
tracked source-path references. This check does not verify the prose in each section."""

import os
import re
import subprocess
import sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
SRC = os.path.join(ROOT, 'formal', 'Specie', 'Block', 'BlockComposition.lean')
DOC = os.path.join(ROOT, 'formal', 'docs', 'nativechecks-inventory.md')

_CITE_EXT = r'(?:cpp|hpp|h|rs|lean|py|json)'
_CITE = re.compile(r'([A-Za-z0-9_][A-Za-z0-9_./-]*\.' + _CITE_EXT +
                   r')(?![A-Za-z0-9_])(?::(\d+)(?:[-–](\d+))?)?')


def check_citations(doc, err, root=None):
    if root is None:
        root = ROOT
    try:
        tracked = subprocess.check_output(
            ['git', '-C', os.path.abspath(root), 'ls-files'], text=True).splitlines()
    except Exception as e:  # pragma: no cover
        err(f'citation check could not list tracked files ({e}); run it from a git checkout.')
        return
    tset = set(tracked)

    seen = set()
    for m in _CITE.finditer(doc):
        path, l1, l2 = m.group(1), m.group(2), m.group(3)
        if (path, l1, l2) in seen:
            continue
        seen.add((path, l1, l2))
        ref = path + ((':' + l1 + ('-' + l2 if l2 else '')) if l1 else '')
        if l1:
            err(f'line-number citation `{ref}` is disallowed; cite file paths and symbol names instead.')
        cands = [path] if path in tset else [f for f in tracked if f.endswith('/' + path)]
        if not cands and path.endswith('.lean') and '.' in path[:-5]:
            alt = path[:-5].replace('.', '/') + '.lean'
            cands = [f for f in tracked if f.endswith('/' + alt)]
        if not cands:
            err(f'dangling citation `{ref}` — no tracked file matches that path.')


def structure_fields(src_path=None):
    """Return the field names of `structure NativeChecks` in declaration order."""
    if src_path is None:
        src_path = SRC
    with open(src_path) as fh:
        t = fh.read()
    m = re.search(r'^structure NativeChecks[^\n]*\n(.*?)\n(?=\S)', t, re.S | re.M)
    if not m:
        raise SystemExit('check_nativechecks_inventory: could not locate `structure NativeChecks` in '
                         f'{src_path}.')
    return re.findall(r'^  ([a-z_0-9]+)\s*:', m.group(1), re.M)


def main():
    fields = structure_fields()
    with open(DOC) as fh:
        doc = fh.read()
    n = len(fields)
    bad = 0

    def err(msg):
        nonlocal bad
        print(f'  INVENTORY  {msg}')
        bad += 1

    if len(fields) < 2:
        err(f'parsed {len(fields)} field(s) out of `structure NativeChecks` — check parser.')
        return 1

    sections = re.findall(r'^## (\d+)\.\s*`([a-z_0-9]+)`', doc, re.M)
    if not sections:
        err('found no `## <n>. `field`` sections in the register.')
        return 1

    for pat, what in ((r'\*\*(\d+) fields\*\*', 'the header'),
                      (r'^# Summary across all (\d+)', 'the summary heading')):
        m = re.search(pat, doc, re.M)
        if not m:
            err(f'{what} does not state a field count in the expected form.')
        elif int(m.group(1)) != n:
            err(f'{what} says {m.group(1)} fields, the structure has {n}.')

    documented = [f for _, f in sections]
    missing = [f for f in fields if f not in documented]
    extra = [f for f in documented if f not in fields]
    if missing:
        err(f'these fields have no section: {missing}.')
    if extra:
        err(f'these sections do not match a field of `NativeChecks`: {extra}.')

    nums = [int(x) for x, _ in sections]
    if sorted(nums) != list(range(1, len(nums) + 1)):
        dupes = sorted({x for x in nums if nums.count(x) > 1})
        err(f'section numbers are not contiguous 1..{len(nums)}: got {nums}'
            + (f', duplicated {dupes}' if dupes else '') + '.')

    check_citations(doc, err)

    if not bad:
        print(f'nativechecks inventory: {n} field(s), {len(sections)} section(s), counts, numbering, '
              f'and cited paths agree with `structure NativeChecks`')
        return 0
    print(f'nativechecks inventory: {bad} problem(s)')
    return 1


if __name__ == '__main__':
    sys.exit(main())
