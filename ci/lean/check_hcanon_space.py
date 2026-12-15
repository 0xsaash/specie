#!/usr/bin/env python3
"""Reserve the premise name `hcanon` for canonicity statements over the main trace.

The column tools read `hcanon <index or symbol>` as an accessor into the main trace. A file that
uses `hcanon` that way but binds it over anything else (for example a public-input row) would
have its columns misread. This scan flags such files; a public-input premise is named `hpub`
instead. It also fails if the one file known to use the accessor form stops doing so, so the
scan cannot pass by reading nothing.

Usage: check_hcanon_space.py [--selftest]
"""

import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))

USE = re.compile(r'(?<![A-Za-z0-9_])hcanon\s+(\d+|[cw]_[A-Za-z0-9_]+)(?![A-Za-z0-9_])')
MAIN = re.compile(r'hcanon\s*:[^)]*?(?:(?<![A-Za-z0-9_])l\s+[A-Za-z_]|t\.main\b|(?<![A-Za-z0-9_])tr\s+[A-Za-z_])')
EXERCISED = 'formal/Specie/Block/ExtractedBaseFeeNextFieldProof.lean'


def sources():
    out = sorted(glob.glob(os.path.join(ROOT, 'formal', '**', '*.lean'), recursive=True))
    return out + sorted(glob.glob(os.path.join(HERE, '*.lean')))


def strip_comments(src):
    """Return Lean source with block and line comments removed."""
    src = re.sub(r'/-.*?-/', '', src, flags=re.S)
    return re.sub(r'--[^\n]*', '', src)


def judge(text):
    """Return (hcanon accessor uses, whether it is bound over a main-trace row) for one file."""
    src = strip_comments(text)
    return sorted({m.group(1) for m in USE.finditer(src)}), bool(MAIN.search(src))


def scan():
    users, bad = [], []
    for p in sources():
        uses, ok = judge(open(p, encoding='utf-8').read())
        if not uses:
            continue
        rel = os.path.relpath(p, ROOT)
        users.append(rel)
        if not ok:
            bad.append((rel, uses))
    return users, bad


def main(argv):
    if '--selftest' in argv:
        return selftest()
    users, bad = scan()
    for rel, uses in bad:
        print(f'  HCANON   {rel} uses `hcanon` at {len(uses)} index(es) but does not bind it over a '
              f'main-trace row, so the column tools read {uses[:4]} as main-trace columns. Rename the '
              f'premise — a public-input version is `hpub` — or bind it over `l`.')
    if EXERCISED not in users:
        print(f'  HCANON   {EXERCISED} no longer uses `hcanon` in accessor position, so this scan is not '
              f'exercised by anything on the tree. Re-point the floor at a file that does, or retire it.')
        return 1
    if bad:
        return 1
    print(f'hcanon space: {len(users)} file(s) use `hcanon` as a main-trace accessor, all bound over the '
          f'main trace, 0 bad')
    return 0


def selftest():
    bad = 0

    def ck(name, got, want):
        nonlocal bad
        if got == want:
            print(f'  ok   {name}')
        else:
            print(f'  FAIL {name}: got {got!r}, want {want!r}')
            bad += 1

    PI = '(hpubx : O13Canon pub_)\n  have e48 : pub_ 48 = 1 := pinned (hcanon c_ONODE (Or.inl rfl)) one h0'
    MT = '(hcanon : ∀ c, 0 ≤ l c ∧ l c < 2130706433)\n  have h := hcanon 5060'
    ck('a PI-bound hcanon used as an accessor is caught', judge(PI), (['c_ONODE'], False))
    ck('a main-trace-bound hcanon is accepted', judge(MT), (['5060'], True))
    ck('the literal form is read too', judge('(hpubx : O13Canon pub_)\n  exact hcanon 48')[0], ['48'])
    ck('a `w_` symbol is read as a use', judge('exact hcanon w_RBIT')[0], ['w_RBIT'])
    ck('a file that never uses it is not judged', judge('(hcanon : 0 ≤ hgt ∧ hgt < 2130706433)')[0], [])
    ck('`hcanonical 48` is not a use', judge('exact hcanonical 48')[0], [])
    ck('t.main binds it over the main trace', judge('(hcanon : ∀ c, t.main r c < 3)\n x := hcanon 7'),
       (['7'], True))
    ck('a comment quoting the wrong spelling is not a use',
       judge('-- while it was called `hcanon c_ONODE` for public input 48\nx := 1')[0], [])
    ck('  and the raw text WOULD have been', bool(USE.search('`hcanon c_ONODE`')), True)
    users, live = scan()
    ck('the committed tree is clean', live, [])
    ck('  and the scan is exercised', EXERCISED in users, True)
    ck('ChainIdO13Lift no longer uses the spelling',
       [u for u in users if 'ChainIdO13Lift' in u], [])
    print(f'selftest: {bad} failure(s)')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
