#!/usr/bin/env python3
"""Freshness lint for the generated field-lift modules.

Regenerating every region of ci/lean/lift_regions.py must reproduce the checked-in
formal/Specie/Lift*.lean files byte for byte, so a renumbered region or a generator change
cannot leave a stale lift behind. The lint also fails if a consumed gate is not liftable,
and checks that regions without a consumer (NO_CONSUMER) produce no lift and leave no file.
Exit status is 1 on any drift.
"""
import os, sys, io, contextlib
sys.path.insert(0, os.path.dirname(__file__))
import lift_regions
ROOT = lift_regions.ROOT
# Regions that are extracted but have no consumer yet; the generator writes no lift for them.
# The set is checked both ways: a skipped region must be listed, and a listed one must skip.
NO_CONSUMER = set()
drift = 0
for name, (txt, ns, mod, outf) in lift_regions.REGIONS.items():
    path = os.path.join(ROOT, outf)
    before = open(path).read() if os.path.exists(path) else None
    buf = io.StringIO()
    sys.argv = ['lift_regions.py', name]
    with contextlib.redirect_stdout(buf):
        fails = lift_regions.main()
    skipped = 'no consumer references' in buf.getvalue()
    if skipped or name in NO_CONSUMER:
        if skipped and name not in NO_CONSUMER:
            print(f'{name}: the generator found NO CONSUMER — this region lost its consumers, or it is new '
                  f'and undeclared. Add it to NO_CONSUMER only if that is intended.'); drift += 1
        elif not skipped:
            print(f'{name}: declared NO_CONSUMER but the generator produced a lift — it has gained a '
                  f'consumer, so remove it from NO_CONSUMER and let its freshness be checked.'); drift += 1
        elif os.path.exists(path):
            print(f'{name}: no consumer, yet {outf} exists — a stale lift left behind.'); drift += 1
        continue
    after = open(path).read()
    HAND = {'state_rail': (0, None),
            'op_digest':  (0, None),
            'floor':      (0, None),
            'acb_bind':   (0, None),
            'emission':   (0, None),
            'tx_sums':    (0, None),
            'auth_path':  (0, None),
            'fee_ceiling_full': (3, ['Specie/Machines/FeeCeilingSumLift.lean']),
            'lock_floor': (0, None),
            'sec_accum': (0, None)}
    expected_fail, hand_mod = HAND.get(name, (0, None))
    if fails != expected_fail:
        print(f'{name}: {fails} gates NOT liftable (expected {expected_fail})'); drift += 1
    if hand_mod is not None:
        out = buf.getvalue()
        failed = [l.split(':')[0].strip() for l in out.splitlines() if 'NOT liftable from the facts' not in l and l.strip().startswith('gc')]
        src = ''.join(open(os.path.join(ROOT, f)).read() for f in hand_mod)
        missing = [g for g in failed if (ns.split('.')[-1] + '.' + g) not in src]
        if missing:
            print(f'{name}: hand-lifted gates not referenced by {hand_mod}: {missing}'); drift += 1
    if before != after:
        print(f'{name}: {outf} was STALE (regenerated now — commit it)'); drift += 1
print(f'lift freshness: {len(lift_regions.REGIONS)} regions, {drift} problems')
sys.exit(1 if drift else 0)
