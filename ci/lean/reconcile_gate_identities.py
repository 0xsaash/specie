#!/usr/bin/env python3
"""Reconciles a region's gate-identity golden after a deliberate constraint change.

Gates are pinned by exact expression, and the check fails when none matches, which catches
renumbering. When a constraint genuinely changes, the golden must be rewritten. This tool pairs old
and new expressions by a stable anchor column (a leading `(1) * (l c)` term inside the region's
anchor block), refuses any alias whose anchor is missing, and prints every old to new pair.

Usage:  reconcile_gate_identities.py <region> --anchor-col-lo <N> [--apply]
        reconcile_gate_identities.py --selftest

`--anchor-col-lo` is the first column of the region's anchor block. Without `--apply` it only
reports.
"""
import json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import colsym

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')
MAP = json.load(open(os.path.join(HERE, 'gate_identity_regions.json')))
DEFRE = r'^def (gc\d+) \(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$'
ALIASRE = r'^def (o?gc\d+) \(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$'


def anchor_of(expr, lo, n):
    """Returns the anchor column of a gate expression within [lo, lo+n), or None."""
    m = re.search(r'\(1\)\s*\*\s*\(l (\d+)\)', expr)
    if not m:
        return None
    c = int(m.group(1))
    return c if lo <= c < lo + n else None


def load_golden(path, space):
    """Reads a golden file into its header lines and (alias, role, expression) rows."""
    rows, head = [], []
    for ln in open(path):
        if ln.startswith('#') or not ln.strip():
            head.append(ln)
            continue
        p = ln.rstrip('\n').split('\t')
        if len(p) != 3:
            raise SystemExit(f'malformed golden row (want 3 columns): {ln!r}')
        rows.append((p[0], p[1], colsym.desym(p[2], space)))
    return head, rows


def reconcile(region, lo, n=12):
    """Pairs each golden row with the new gate sharing its anchor column."""
    spec = MAP[region]
    gpath = os.path.join(ROOT, 'formal', 'extracted', spec['golden'])
    lpath = os.path.join(ROOT, spec['lean'])
    space = colsym.golden_spaces()[spec['golden']]
    head, rows = load_golden(gpath, space)
    new_defs = {m.group(1): m.group(2).strip()
                for m in re.finditer(ALIASRE, open(lpath).read(), re.M)}
    if not new_defs:
        raise SystemExit(f'{spec["lean"]}: no gate definitions found — regenerate it first (EXTRACT_WRITE=1)')
    by_anchor = {}
    for name, expr in new_defs.items():
        a = anchor_of(expr, lo, n)
        if a is None:
            continue
        if a in by_anchor:
            raise SystemExit(f'two new gates lead with column {a} ({by_anchor[a][0]}, {name}) — '
                             f'the anchor is not unique, so no pairing can be trusted')
        by_anchor[a] = (name, expr)
    out, pairs = [], []
    for alias, role, old in rows:
        a = anchor_of(old, lo, n)
        if a is None:
            out.append((alias, role, old))
            pairs.append((alias, None, old, old))
            continue
        if a not in by_anchor:
            raise SystemExit(f'{alias}: anchor column {a} is absent from the new gates — the obligation '
                             f'itself may be gone, which is not a reconciliation')
        _, new = by_anchor[a]
        out.append((alias, role, new))
        pairs.append((alias, a, old, new))
    return gpath, head, out, pairs


def main():
    if '--selftest' in sys.argv:
        assert anchor_of('((((1) * (l 2977)) - ((l 3444) * (1397773400))) - 0)', 2977, 12) == 2977
        assert anchor_of('((((1) * (l 2988)) - 0)', 2977, 12) == 2988
        assert anchor_of('((((1) * (l 5488)) - 0)', 2977, 12) is None, 'outside the block is not an anchor'
        assert anchor_of('((l 3444) * (l 2977))', 2977, 12) is None, 'only a LEADING (1)*(l c) anchors'
        print('reconcile control OK: a leading (1)*(l c) inside the block anchors; anything else does not')
        return 0
    if '--anchor-col-lo' not in sys.argv:
        raise SystemExit(__doc__)
    ai = sys.argv.index('--anchor-col-lo')
    lo = int(sys.argv[ai + 1])
    args = [a for i, a in enumerate(sys.argv[1:], 1)
            if not a.startswith('--') and i != ai + 1]
    if len(args) != 1:
        raise SystemExit(__doc__)
    gpath, head, out, pairs = reconcile(args[0], lo)
    print(f'{args[0]}: {len(pairs)} alias(es) paired on the anchor column\n')
    changed = 0
    for alias, a, old, new in pairs:
        if a is None:
            print(f'  {alias}: outside the anchor block — PASSED THROUGH untouched')
            continue
        if old == new:
            print(f'  {alias} (limb col {a}): UNCHANGED')
            continue
        changed += 1
        print(f'  {alias} (limb col {a}):\n      old: {old}\n      new: {new}')
    print(f'\n{changed} of {len(pairs)} obligation(s) changed'
          f'{"" if "--apply" in sys.argv else " (report only; pass --apply to write)"}')
    if '--apply' in sys.argv:
        with open(gpath, 'w') as f:
            f.writelines(head)
            for alias, role, expr in out:
                f.write(f'{alias}\t{role}\t{colsym.symize(expr, space)}\n')
        print(f'wrote {gpath}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
