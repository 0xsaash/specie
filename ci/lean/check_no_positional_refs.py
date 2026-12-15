#!/usr/bin/env python3
"""Reject positional gate references in consumers of identity-pinned regions.

A positional name such as `gc12` silently re-aims when a constraint is inserted earlier in
its region. Consumers of a pinned region must use the identity alias (`ogcN`) instead.
Generated modules are exempt only when the extractor source really writes their path;
a self-asserted AUTO-GENERATED marker does not exempt a file.

Usage: check_no_positional_refs.py [--selftest]
"""

import glob, json, os, re, sys
ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
FORMAL = os.path.join(ROOT, 'formal')


def consumer_files():
    """Returns every Lean file a consumer can live in, not only those under formal/Specie."""
    out = sorted(glob.glob(os.path.join(FORMAL, '**', '*.lean'), recursive=True))
    out += sorted(glob.glob(os.path.join(ROOT, 'ci', 'lean', '*.lean')))
    return out
MAP = json.load(open(os.path.join(os.path.dirname(__file__), 'gate_identity_regions.json')))
EXTRA = {'AnyDel': ('Specie/Gen/ExtractedAnyDel.lean', 'Specie/Gen/LiftAnyDel.lean'),
         'OpStructure': ('Specie/Gen/ExtractedOpStructure.lean', 'Specie/Gen/LiftOpStructure.lean')}

pinned, exempt = {}, set()
for spec in MAP.values():
    pinned[spec['ns'].split('.')[-1]] = spec['ns']
    exempt.add(os.path.basename(spec['lean']))
    if spec['lift']: exempt.add(os.path.basename(spec['lift']))
for ns, (ext, lift) in EXTRA.items():
    pinned[ns] = f'Specie.Extracted.{ns}'
    exempt.add(os.path.basename(ext)); exempt.add(os.path.basename(lift))


def extractor_outputs():
    """Returns the Extracted*.lean names the extractor writes, read from its own source."""
    # Exemption is keyed on the paths the extractor writes, not on mentions of a module:
    # handwritten proof files that are merely cited in its strings must stay policed.
    src = open(os.path.join(ROOT, 'prover', 'validity', 'tests', 'pq_w24_constraint_extract.rs')).read()
    out = set(re.findall(r'CARGO_MANIFEST_DIR"\s*\)\s*,\s*"/\.\./\.\./formal/Specie/(?:Gen/)?'
                         r'(Extracted[A-Za-z0-9_]*\.lean)"', src))
    assert len(out) >= 50, (f'only {len(out)} extractor output path(s) found in the extractor source — the '
                            f'path literals changed shape, and every generated module would be policed as '
                            f'a consumer')
    return out


GENERATED = extractor_outputs()
exempt |= GENERATED
bad_exempt = 0
for fn in sorted(GENERATED):
    fp = os.path.join(FORMAL, 'Specie', fn)
    if os.path.exists(fp) and not open(fp).read().lstrip().startswith('-- AUTO-GENERATED'):
        print(f'  {fn}: the extractor WRITES this path, yet the file does not carry the AUTO-GENERATED '
              f'marker — either it is hand-edited generated output, or this guard is exempting a '
              f'handwritten file. Both are failures.')
        bad_exempt += 1

def _scopes_and_bare(text):
    code = re.sub(r'--[^\n]*', '', re.sub(r'/-[\s\S]*?-/', '', text))
    ext = {m for o in re.findall(r'\bopen\s+([\w.\s]+)', code) for m in re.findall(r'Specie\.Extracted\.(\w+)', o)}
    ext |= set(re.findall(r'^namespace Specie\.Extracted\.(\w+)', code, re.M))
    return ext, set(re.findall(r'(?<![\w.])(gc\d+)\b', code))


def _selftest():
    base = "namespace Specie.Foo\nopen Specie.Extracted.W0Mux\ntheorem t (h : gc1 l) : True\n"
    ext, bare = _scopes_and_bare(base)
    assert ext == {'W0Mux'} and bare == {'gc1'}, (ext, bare)

    commented = base.replace("open Specie.Extracted.W0Mux",
                             "open Specie.Extracted.W0Mux\n-- open Specie.Extracted.SlastOut")
    ext2, bare2 = _scopes_and_bare(commented)
    assert ext2 == {'W0Mux'}, f'a COMMENT must not widen the scope set: {ext2}'
    assert bare2 == {'gc1'}, bare2

    real = base.replace("open Specie.Extracted.W0Mux",
                        "open Specie.Extracted.W0Mux\nopen Specie.Extracted.SlastOut")
    ext3, bare3 = _scopes_and_bare(real)
    assert ext3 == {'W0Mux', 'SlastOut'}, ext3
    assert bare3, 'the ambiguous case must still SEE the bare reference, so it can fail closed'

    doc = "/- open Specie.Extracted.SlastOut -/\n" + base
    ext4, _ = _scopes_and_bare(doc)
    assert ext4 == {'W0Mux'}, f'a BLOCK comment must not widen the scope set either: {ext4}'
    import subprocess, tempfile
    some_ns = sorted(pinned)[0]
    canary = os.path.join(FORMAL, 'instances', '__positional_guard_canary.lean')
    assert not os.path.exists(canary), f'{canary} already exists — refusing to overwrite it'
    try:
        with open(canary, 'w') as fh:
            fh.write(f'-- CONTROL FILE, written and removed by --selftest\n'
                     f'theorem canary : Specie.Extracted.{some_ns}.gc0 = Specie.Extracted.{some_ns}.gc0 := rfl\n')
        r = subprocess.run([sys.executable, '-I', os.path.abspath(__file__)],
                           capture_output=True, text=True)
        assert r.returncode == 1, (f'a positional reference to pinned `{some_ns}` planted in '
                                   f'formal/instances did NOT fail the guard (rc={r.returncode}); the scan '
                                   f'is not reaching outside formal/Specie\n{r.stdout}{r.stderr}')
        assert '__positional_guard_canary' in r.stdout, r.stdout
    finally:
        if os.path.exists(canary):
            os.remove(canary)
    assert not os.path.exists(canary), 'the control file was not removed — CHECK THE TREE'

    # extractor writes, deliberately not on the file's own `-- AUTO-GENERATED` header, because a header is
    canary2 = os.path.join(FORMAL, 'instances', '__positional_guard_marker_canary.lean')
    assert not os.path.exists(canary2), f'{canary2} already exists — refusing to overwrite it'
    try:
        with open(canary2, 'w') as fh:
            fh.write(f'-- AUTO-GENERATED — this marker is a LIE, and the point of the control\n'
                     f'theorem canary2 : Specie.Extracted.{some_ns}.gc0 = Specie.Extracted.{some_ns}.gc0 '
                     f':= rfl\n')
        r2 = subprocess.run([sys.executable, '-I', os.path.abspath(__file__)],
                            capture_output=True, text=True)
        assert r2.returncode == 1, (f'a handwritten file CLAIMING `-- AUTO-GENERATED` escaped the guard '
                                    f'(rc={r2.returncode}) — the exemption is trusting the marker instead '
                                    f'of the extractor\'s write targets\n{r2.stdout}{r2.stderr}')
        assert '__positional_guard_marker_canary' in r2.stdout, r2.stdout
    finally:
        if os.path.exists(canary2):
            os.remove(canary2)
    assert not os.path.exists(canary2), 'the second control file was not removed — CHECK THE TREE'
    print(f'positional-guard control OK: comments do not widen scope; ambiguity is still visible; '
          f'a planted reference outside formal/Specie is caught, with or without a '
          f'self-asserted AUTO-GENERATED marker (pinned `{some_ns}`)')


if '--selftest' in sys.argv:
    _selftest(); sys.exit(0)

bad = bad_exempt
FILES = consumer_files()
_outside = [f for f in FILES if os.path.basename(os.path.dirname(f)) != 'Specie']
if not _outside:
    print('  positional guard: the scan covers formal/Specie ONLY — formal/instances and ci/lean are '
          'unguarded, which is the gap this scan was widened to close')
    sys.exit(2)
for path in FILES:
    fn = os.path.relpath(path, ROOT)
    if os.path.basename(path) in exempt: continue
    t = open(path).read()
    code = re.sub(r'--[^\n]*', '', re.sub(r'/-[\s\S]*?-/', '', t))
    hits = set()
    for ns_short, ns_full in pinned.items():
        hits |= {f'{ns_short}.{g}' for g in re.findall(re.escape(ns_full) + r'\.(gc\d+)\b', code)}
        hits |= {f'{ns_short}.{g}' for g in re.findall(r'(?<![\w.])' + ns_short + r'\.(gc\d+)\b', code)}
    ext = {m for o in re.findall(r'\bopen\s+([\w.\s]+)', code) for m in re.findall(r'Specie\.Extracted\.(\w+)', o)}
    ext |= set(re.findall(r'^namespace Specie\.Extracted\.(\w+)', code, re.M))
    bare = set(re.findall(r'(?<![\w.])(gc\d+)\b', code))
    if bare and (ext & set(pinned)):
        if len(ext) == 1:
            hits |= {f'{next(iter(ext))}.{g} (bare)' for g in bare}
        else:
            hits |= {f'{g} (bare, AMBIGUOUS among {sorted(ext)})' for g in bare}
    if hits:
        bad += len(hits)
        print(f'  {fn}: names {len(hits)} POSITIONAL gate(s) of a pinned region -> {sorted(hits)[:5]}')
print(f'positional-reference guard: {len(pinned)} pinned region(s), {len(FILES)} file(s) scanned '
      f'({len(_outside)} outside formal/Specie), {bad} violation(s)')
if bad:
    print('  Use the identity alias (`ogcN`) instead. A positional name silently re-aims when a constraint')
    print('  is inserted anywhere earlier — see formal/extracted/*_gate_identities.tsv.')
sys.exit(1 if bad else 0)
