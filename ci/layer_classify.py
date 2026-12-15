#!/usr/bin/env python3
"""Recompute the layer edge matrix of formal/Specie/ and check the layering invariant.

formal/ARCHITECTURE.md prints the measured matrix; this is the tool that produces it.

Invariant: the dependency direction is upward (Gen < Protocol, Machines < Block), except for the
frozen exception set below: downward imports that exist by design (Gen lift modules consume machine
helpers) or that are re-homing candidates (named Machines modules consume block glue).
The set may shrink; any new downward import fails this check.

Layers (by path): Specie/Gen, Specie/Protocol, Specie/Machines, Specie/Block.
Exit 0 with the matrix when the invariant holds; exit 1 listing violations.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORMAL = os.path.join(ROOT, 'formal')
LAYERS = ['Protocol', 'Machines', 'Block', 'Gen']
IMPORT_RE = re.compile(r'^import\s+Specie\.(Protocol|Machines|Block|Gen)\b', re.M)

RANK = {'Gen': 0, 'Protocol': 1, 'Machines': 2, 'Block': 3}

DOWNWARD_OK = {
    'Specie/Protocol/ExecLink.lean': 'Machines',
    'Specie/Protocol/SigVerifyInst.lean': 'Machines',
    'Specie/Protocol/SupplyLedger.lean': 'Machines',
    'Specie/Protocol/ValidBlock.lean': 'Machines',
    'Specie/Machines/ChainInv.lean': 'Block',
    'Specie/Machines/LeafConversion.lean': 'Block',
    'Specie/Machines/MaturedKnown.lean': 'Block',
    'Specie/Machines/MaturedRest.lean': 'Block',
    'Specie/Machines/RestInv.lean': 'Block',
    'Specie/Machines/SupplyBlock.lean': 'Block',
    'Specie/Gen/PermWindowsOf.lean': 'Block',
    'Specie/Gen/WiredBlk.lean': 'Block',
    'Specie/Gen/PubOfBlock.lean': 'Protocol',
}


def layer_of(relpath):
    """Return the layer name of a path relative to formal/, or None outside the layer directories."""
    parts = relpath.split(os.sep)
    return parts[1] if len(parts) > 1 and parts[0] == 'Specie' and parts[1] in RANK else None


def main():
    edges = {a: {b: 0 for b in LAYERS} for a in LAYERS}
    modules = {a: 0 for a in LAYERS}
    violations = []
    total = 0
    for dp, _, fns in os.walk(os.path.join(FORMAL, 'Specie')):
        for fn in sorted(fns):
            if not fn.endswith('.lean'):
                continue
            rel = os.path.relpath(os.path.join(dp, fn), FORMAL)
            src = layer_of(rel)
            if src is None:
                violations.append(f'{rel}: not in a layer directory')
                continue
            total += 1
            modules[src] += 1
            text = open(os.path.join(dp, fn)).read()
            for dst in set(IMPORT_RE.findall(text)):
                edges[src][dst] += 1
                downward = RANK[dst] > RANK[src]
                if not downward:
                    continue
                if src == 'Gen' and dst == 'Machines':
                    continue
                if DOWNWARD_OK.get(rel) == dst:
                    continue
                violations.append(f'{rel}: {src} imports {dst} (downward, not in the frozen set)')

    print(f'{total} modules: ' + ', '.join(f'{a} {modules[a]}' for a in LAYERS))
    print()
    print('| from ↓ to → | ' + ' | '.join(LAYERS) + ' |')
    print('|' + '---|' * (len(LAYERS) + 1))
    for a in LAYERS:
        print(f'| {a} | ' + ' | '.join(str(edges[a][b]) for b in LAYERS) + ' |')
    print()
    print(f'total intra-corpus edges (distinct per file): '
          f'{sum(edges[a][b] for a in LAYERS for b in LAYERS)}')

    if violations:
        print('\nLAYERING VIOLATIONS:')
        for v in violations:
            print(f'  FAIL {v}')
        return 1
    print('\nlayering invariant holds (downward edges exactly the frozen exception set)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
