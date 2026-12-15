#!/usr/bin/env python3
"""Map Lean gate subjects to the checks that defend their identities.

Usage: premise_routes.py <stage-1 output> [declared-obligation .tsv]
       premise_routes.py --selftest
`premise_manifest.lean` supplies resolved subjects and their modules. Route tables come
from their owning checks. `Specie.Machines.LiftCore` is classified explicitly because its
hand-written `bgate` family shares the prefix of generated lifts.
Exit 0: every subject has an identity tie. 3: only declared positional obligations remain.
Exit 1: drift from the declaration, or the manifest could not resolve something.
"""
import ast, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')
sys.path.insert(0, HERE)


def _assign(path, var):
    """Returns the literal value of a top-level assignment in a Python file, without importing it."""
    tree = ast.parse(open(path).read())
    for n in ast.walk(tree):
        if isinstance(n, ast.Assign) and any(getattr(t, 'id', '') == var for t in n.targets):
            return ast.literal_eval(n.value)
    raise SystemExit(f'premise_routes: no top-level `{var}` in {path}')


def load_obligations(path):
    """Reads the declared (field, subject) obligations from a TSV; malformed rows are errors."""
    out = set()
    if not os.path.exists(path):
        raise SystemExit(f'premise_routes: no declared-obligation file at {path}')
    for n, line in enumerate(open(path), 1):
        line = line.rstrip('\n')
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        parts = line.split('\t')
        if len(parts) < 2 or not parts[0].strip() or not parts[1].strip():
            raise SystemExit(f'{path}:{n}: expected `field<TAB>subject[<TAB>route<TAB>region]`, got {line!r}')
        out.add((parts[0].strip(), parts[1].strip()))
    return out


def _mod_of(p):
    """Converts a Lean source path to its module name."""
    base = p[:-5] if p.endswith('.lean') else p
    return base.replace('/', '.')


def tables():
    """Returns the generated, golden-marked and identity-pinned module or region sets."""
    import lift_regions
    generated = {_mod_of(v[3]) for v in lift_regions.REGIONS.values()}
    golden = {_mod_of(f) for f in _assign(os.path.join(HERE, 'check_derived_gates.py'), 'FILES')}
    mp = json.load(open(os.path.join(HERE, 'gate_identity_regions.json')))
    pinned = {spec['ns'].split('.')[-1] for spec in mp.values()}
    pinned |= set(_assign(os.path.join(HERE, 'check_no_positional_refs.py'), 'EXTRA'))
    return generated, golden, pinned


GENERATED, GOLDEN, PINNED = tables()
PINNED_REGIONS = PINNED

FAMILY_SCHEMAS = {'Specie.Machines.LiftCore.bgate': 'ci/lean/gen_bool_cols.py --check'}

GC = re.compile(r'^gc\d+$')


def region_of(fqn):
    """Returns the region name of a fully qualified gate, e.g. Floor for Extracted.Floor.gc4."""
    parts = fqn.split('.')
    return parts[-2] if len(parts) >= 2 else '?'


def _aliases():
    import owed_classify
    return owed_classify.aliases()


ALIASES = None


def chase(fqn):
    """Follows hand-written Gate aliases to their definition, with a bounded depth."""
    global ALIASES
    if ALIASES is None:
        ALIASES = _aliases()
    seen = fqn
    for _ in range(8):
        nxt = ALIASES.get(seen)
        if not nxt or nxt == seen:
            return seen
        seen = nxt
    return seen


def classify(head, head_module, subjects):
    """Returns (route, checks, rows) for one satisfaction application."""
    if head in FAMILY_SCHEMAS:
        chk = FAMILY_SCHEMAS[head]
        return 'BOOLCOL-FAMILY', chk, [(f, True, True, 'schema gate; its column list is regenerated')
                                       for f, _, _ in subjects]
    if head_module in GENERATED:
        chk = 'ci/lean/check_lifts_fresh.py'
        return 'GENERATED-LIFT', chk, [(f, True, True, 'lift regenerated and byte-compared')
                                       for f, _, _ in subjects]
    if head_module in GOLDEN:
        chk = 'ci/lean/check_derived_gates.py'
        return 'GOLDEN-MARKED', chk, [(f, True, True, 'gate text compared to the extracted AIR')
                                      for f, _, _ in subjects]

    route = 'INLINE-LITERAL' if head in ('LITERAL', 'NON-CONST') else 'HAND-WRITTEN-LIST'
    rows, checks = [], set()
    for fqn, arity, module in subjects:
        tgt = chase(fqn)
        if tgt != fqn and (tgt.startswith('Specie.Extracted') or tgt.startswith('Specie.Gen.Extracted')):
            reg2 = region_of(tgt)
            if reg2 in PINNED:
                checks.add('ci/lean/check_identity_defs.py')
                checks.add('ci/lean/check_no_positional_refs.py')
                rows.append((fqn, True, True, f'handwritten alias of {tgt}; region {reg2} is identity-pinned'))
                continue
        if module in GOLDEN:
            rows.append((fqn, True, True, 'gate is golden-marked in its own file'))
            checks.add('ci/lean/check_derived_gates.py')
            continue
        if module in GENERATED:
            rows.append((fqn, True, True, 'gate defined in a regenerated lift'))
            checks.add('ci/lean/check_lifts_fresh.py')
            continue
        if not (module.startswith('Specie.Extracted') or module.startswith('Specie.Gen.Extracted')):
            rows.append((fqn, False, False, f'module {module} matches no route'))
            continue
        reg = region_of(fqn)
        leaf = fqn.split('.')[-1]
        pinned = reg in PINNED
        if pinned:
            checks.add('ci/lean/check_lifts_fresh.py (consumer-alias assertion)')
            checks.add('ci/lean/check_identity_defs.py + ci/lean/check_no_positional_refs.py')
            rows.append((fqn, True, True, f'region {reg} is identity-pinned'))
            continue
        exists = route == 'HAND-WRITTEN-LIST' and bool(GC.match(leaf))
        if exists:
            checks.add('ci/lean/check_gate_lists.py (existence only)')
        why = f'region {reg} has NO identity golden'
        if not exists and route == 'INLINE-LITERAL':
            why += '; and the literal has no `def` for check_gate_lists.py to scan'
        rows.append((fqn, exists, False, why))
    return route, ' + '.join(sorted(checks)) or 'NONE', rows


def main(argv):
    """Classifies every list from stage-1 output and compares unpinned subjects to the declaration."""
    if len(argv) not in (2, 3):
        print('usage: premise_routes.py <stage-1 output> [declared-obligation .tsv]')
        print('  default obligations: ci/lean/premise_unpinned_obligations.tsv')
        return 2
    text = open(argv[1]).read()
    lists, subjects, fields, residue = {}, {}, [], []
    for line in text.splitlines():
        line = line.strip()
        if line.startswith('SUBJ '):
            q = [x.strip() for x in line[5:].split('|')]
            subjects.setdefault((q[0], q[1]), []).append((q[2], int(q[3].split()[1]), q[4]))
        elif line.startswith('LIST '):
            q = [x.strip() for x in line[5:].split('|')]
            lists[(q[0], q[1])] = (q[2], q[3], q[4], int(q[5].split()[1]))
        elif line.startswith('FIELD '):
            fields.append(line)
            if 'QUEUE-RESIDUE' in line:
                residue.append(line)

    if not lists:
        print('premise_routes: the first pass produced NO list rows — refusing to report coverage'); return 1

    no_identity, no_existence, unrouted = [], [], []
    per_field = {}
    for (field, idx), (head, head_mod, sat, n) in sorted(lists.items(), key=lambda kv: (kv[0][0], int(kv[0][1]))):
        subs = subjects.get((field, idx), [])
        if len(subs) != n:
            print(f'premise_routes: {field}[{idx}] declared {n} subjects but {len(subs)} rows arrived')
            return 1
        route, chk, rows = classify(head, head_mod, subs)
        per_field.setdefault(field, []).append((idx, head, route, chk, rows, sat))
        for fqn, ex, ident, note in rows:
            if not ident:
                no_identity.append((field, idx, fqn, note))
            if not ex:
                no_existence.append((field, idx, fqn, note))
        if n == 0:
            unrouted.append((field, idx, head, 'satisfaction application reached NO gate subject'))

    for field in sorted(per_field):
        for idx, head, route, chk, rows, sat in per_field[field]:
            flag = '' if all(i for _, _, i, _ in rows) else '  <-- NO IDENTITY TIE'
            print(f'FIELD {field}[{idx}] | {route} | HEAD {head} | SUBJECTS {len(rows)} | '
                  f'CHECK {chk}{flag}')
            for fqn, ex, ident, note in rows:
                if not ident:
                    print(f'    {fqn}: existence={ex} identity=False — {note}')

    unclassified = [x for x in fields if 'UNCLASSIFIED' in x]
    for f in unclassified + residue:
        print(f'  {f}')

    print()
    print(f'premise routes: {len(lists)} satisfaction applications, '
          f'{sum(len(v) for v in subjects.values())} gate subjects')
    print(f'  without an IDENTITY tie to the AIR constraint: {len(no_identity)}')
    print(f'  without an EXISTENCE check on the name:        {len(no_existence)}')
    print(f'  applications reaching no gate at all:          {len(unrouted)}')
    for field, idx, head, why in unrouted:
        print(f'    {field}[{idx}] head {head}: {why}')

    obl = argv[2] if len(argv) == 3 else os.path.join(HERE, 'premise_unpinned_obligations.tsv')
    declared = load_obligations(obl)
    measured = {(field, fqn) for field, _idx, fqn, _why in no_identity}

    if unrouted or unclassified or residue:
        print(f'==== Premise boundary: FAILED — the manifest could not resolve '
              f'{len(unrouted)} application(s), {len(unclassified)} field(s), '
              f'{len(residue)} truncated expansion(s)')
        return 1

    if not measured:
        if declared:
            print(f'==== Premise boundary: FAILED — nothing is unpinned any more, but {obl} still '
                  f'declares {len(declared)} obligation(s)')
            for field, fqn in sorted(declared):
                print(f'  CLOSED but still declared: {field} / {fqn}')
            print('  Delete those rows. The boundary is closed and the declaration must say so.')
            return 1
        print('==== Premise boundary: GREEN — every gate subject has an identity tie to the AIR')
        return 0

    new_subj = sorted(measured - declared)
    missing = sorted(declared - measured)
    if new_subj or missing:
        print(f'==== Premise boundary: FAILED — the unpinned set DRIFTED from {obl}')
        for field, fqn in new_subj:
            print(f'  NEW, not declared:       {field} / {fqn}')
        for field, fqn in missing:
            print(f'  DECLARED but not found:  {field} / {fqn}')
        print('  Either a premise gained a positional subject, or one was pinned/renamed and the '
              'declaration was not updated. Both must be deliberate.')
        return 1

    print(f'==== Premise boundary: CONDITIONAL — {len(measured)} declared positional obligation(s), '
          f'no drift')
    print(f'  every one is a gate named by POSITION in a region with no identity golden; see {obl}')
    return 3


def _selftest():
    """Drives main() with synthetic stage-1 output to prove each verdict can fail."""
    import contextlib, io, tempfile

    def stage1(subject, module, field='foo'):
        return (f'MANIFEST-FIELDS 1\n'
                f'SUBJ {field} | 0 | {subject} | arity 0 | {module}\n'
                f'LIST {field} | 0 | LITERAL | - | Specie.Machines.LiftCore.SatAllModP | SUBJECTS 1\n'
                f'FIELD {field} | GATEBEARING | SUBJECTS 1 | LISTS 1 | STRUCTS []\n')

    UNPINNED = ('Specie.Extracted.ZzNoSuchRegion.gc4', 'Specie.ExtractedZzNoSuchRegion')
    assert 'ZzNoSuchRegion' not in PINNED_REGIONS, \
        'the synthetic unpinned fixture names a region that is now pinned — pick another'
    PINNED = ('Specie.Extracted.OpDigest.ogc48', 'Specie.Gen.ExtractedOpDigest')
    assert 'OpDigest' in PINNED_REGIONS, 'the pinned fixture is no longer a pinned region'

    def run(s1_text, obl_rows):
        d = tempfile.mkdtemp(prefix='premise_routes_selftest_')
        s1 = os.path.join(d, 's1.out'); open(s1, 'w').write(s1_text)
        ob = os.path.join(d, 'obl.tsv')
        open(ob, 'w').write('# synthetic\n' + ''.join(f'{f}\t{g}\n' for f, g in obl_rows))
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = main(['premise_routes.py', s1, ob])
        return rc, buf.getvalue()

    rc, out = run(stage1(*UNPINNED), [('foo', UNPINNED[0])])
    assert rc == 3 and 'CONDITIONAL' in out, (rc, out)
    rc, out = run(stage1(*UNPINNED), [])
    assert rc == 1 and 'NEW, not declared' in out and UNPINNED[0] in out, (rc, out)
    rc, out = run(stage1(*UNPINNED), [('foo', UNPINNED[0]), ('bar', 'Specie.Extracted.Floor.gc9')])
    assert rc == 1 and 'DECLARED but not found' in out and 'gc9' in out, (rc, out)
    rc, out = run(stage1(*PINNED), [])
    assert rc == 0 and 'GREEN' in out, (rc, out)
    rc, out = run(stage1(*PINNED), [('foo', UNPINNED[0])])
    assert rc == 1 and 'CLOSED but still declared' in out and UNPINNED[0] in out, (rc, out)
    d = tempfile.mkdtemp(prefix='premise_routes_selftest_')
    bad = os.path.join(d, 'bad.tsv'); open(bad, 'w').write('only-one-column\n')
    try:
        load_obligations(bad)
    except SystemExit as e:
        assert 'expected' in str(e), e
    else:
        raise AssertionError('a malformed declaration row did not raise')
    print('premise_routes selftest: 6 verdict controls OK')
    return 0


if __name__ == '__main__':
    if '--selftest' in sys.argv:
        sys.exit(_selftest())
    sys.exit(main(sys.argv))
