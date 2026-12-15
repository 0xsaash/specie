#!/usr/bin/env python3
"""Checks the artifact pins published in docs/spec/spec-artifacts.json.
Every `sha256` and `bytes` pin must match the file its path names, so a regenerated artifact
(for example the conformance export) cannot leave a stale published hash behind.

Usage: `check_spec_artifact_pins.py` runs the gate; `--selftest` runs negative controls that
mutate a hash, a byte length and a path and confirm each is detected.
"""
import hashlib
import json
import os
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
DOC = os.path.join(ROOT, 'docs/spec/spec-artifacts.json')


def pinned(doc):
    """Return every object at any depth that carries both a path and a sha256."""
    def walk(o):
        if isinstance(o, dict):
            if 'path' in o and 'sha256' in o:
                yield o
            for v in o.values():
                yield from walk(v)
        elif isinstance(o, list):
            for v in o:
                yield from walk(v)
    return list(walk(doc))


def run(mutate=None, quiet=False):
    """Check all pins, optionally on mutated JSON text; return the number of problems."""
    raw = open(DOC).read()
    if mutate:
        raw = mutate(raw)
    doc = json.loads(raw)
    ents = pinned(doc)
    if not ents:
        print('FAIL: docs/spec/spec-artifacts.json carries no path+sha256 pin -- the walk found nothing, so '
              'this gate would pass while checking NOTHING')
        return 1
    bad = []
    for e in ents:
        rel = e['path']
        full = os.path.join(ROOT, rel)
        if not os.path.exists(full):
            bad.append('%s: pinned but ABSENT from the tree' % rel)
            continue
        b = open(full, 'rb').read()
        h = hashlib.sha256(b).hexdigest()
        if h != e['sha256']:
            bad.append('%s: sha256 %s, published %s' % (rel, h[:16], e['sha256'][:16]))
        want = e.get('bytes')
        if want is not None and len(b) != want:
            bad.append('%s: %d bytes, published %d' % (rel, len(b), want))
    for m in bad:
        if not quiet:
            print('  DRIFTED   %s' % m)
    if not quiet:
        print('spec-artifact pins: %d artifact(s) pinned, %d problem(s)' % (len(ents), len(bad)))
    return len(bad)


if '--selftest' in sys.argv:
    checks = [
        ('a one-character sha256 change',
         lambda s: s.replace('"sha256": "', '"sha256": "0', 1)),
        ('a wrong byte length',
         lambda s: s.replace('"bytes": ', '"bytes": 1', 1)),
        ('a pinned path that does not exist',
         lambda s: s.replace('"path": "conformance/', '"path": "conformance/nope-', 1)),
    ]
    bad = 0
    for label, mut in checks:
        n = run(mutate=mut, quiet=True)
        print('selftest: %s -> %s' % (label, 'detected' if n else 'NOT DETECTED'))
        bad += (n == 0)
    clean = run(quiet=True)
    print('selftest: unmutated -> %s' % ('clean' if clean == 0 else '%d problems' % clean))
    sys.exit(1 if (bad or clean) else 0)

sys.exit(1 if run() else 0)
