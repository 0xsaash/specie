#!/usr/bin/env python3
"""Check that production constants typed inline in handwritten Lean are pinned by a name.

check_lean_consts.py compares Lean pins of the shape `NAME = <literal>` with `pub const NAME` in
prover/validity/src, but it only scans UPPERCASE names. Two gaps remain: camelCase definitions of
large literals, and literals written inline that no name reaches. This gate closes both.

Every literal of at least 6 digits in a handwritten Lean module whose value equals some production
`pub const` must either be pinned by a Lean name or be listed in EXEMPT with a reason. A value
match is evidence, not proof, so most exemptions record a coincidence (for example 2^18).
camelCase definitions must be declared in LOWER_PINS or LOWER_EXEMPT.

Usage: check_inline_consts.py [--selftest]
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')
sys.path.insert(0, HERE)
import leanfiles

RUST = os.path.join(ROOT, 'prover', 'validity', 'src')
FORMAL = os.path.join(ROOT, 'formal')

MINV = 100000

EXEMPT = {
    1000000: "`set_option maxHeartbeats 1000000`, in 67 modules — a tactic budget, not a constant. "
             "Coincides with WORKED_EXAMPLE_EXPIRY.",
    262144: "2^18 — the trace-height bound `hT18 : t.T <= 262144` in AuthorizationModP. Coincides "
            "with MAX_RELEASE_VK_BYTES.",
    2097152: "2^21 — a bit weight in a 24-bit decomposition (ExtractedMsgLane) and an omega "
             "magnitude bound in the base-fee proofs. Coincides with MAX_RELEASE_PROOF_BYTES.",
    536870912: "2^29 — an omega magnitude bound on the base-fee intermediates. Coincides with "
               "SCHEDULE_HEIGHT_MAX.",
    4294967296: "2^32 — the u32 modulus, used where a 32-bit wire field is reduced.",
    4294967295: "2^32 - 1 — the u32 maximum, a range bound.",
    1073741824: "2^30 — the Merkle depth bound and the FRI domain cap.",
    16777216: "2^24 — the field's 2-adic order, and the 3-byte wire field bound.",
    8388608: "2^23 — a range bound.",
    4000000: "`set_option maxHeartbeats 4000000` — a tactic budget.",
    65536: "2^16 — the limb base. Every 16-bit cell pair uses it.",
}

LOWER_PINS = {
    'kbP': 'P',
    'p': 'P',
    'katHalflife': 'HALFLIFE_SECONDS',
}
LOWER_EXEMPT = {
    'bitMask': "a generated bitset over column indices (`HbMasks`), not a protocol constant: `bitMask_eq : bitMask = maskOf Specie.Machines.BitSat.bitCols` is kernel-checked, so the literal cannot differ from its list.",
    'boolMask': "a generated bitset over column indices (`HbMasks`): `boolMask_eq : boolMask = maskOf boolColsList` is kernel-checked.",
    'freeMask': "a generated bitset over column indices (`HbMasks`): `freeMask_eq : freeMask = maskOf freeBitCols` is kernel-checked.",
    'mappedMask': "a generated bitset over column indices (`HbMasks`): `mappedMask_eq : mappedMask = maskOf mappedCols` is kernel-checked.",
    'builtMask': "a generated bitset over column indices (`HbOf`): `builtMask_eq : builtMask = maskOf builtCols` is kernel-checked.",
    'katAnchorTarget': "the ASERT KAT's anchor target, a 2^232-scale value with no production "
                       "`pub const` counterpart; it is an expected-value fixture, pinned by the "
                       "KAT it appears in.",
}

PUB = re.compile(r'pub const ([A-Z][A-Z0-9_]*)\s*:\s*[A-Za-z0-9_<>]+\s*=\s*([^;]+);')
UPPER_PIN = re.compile(r'^(?:def|abbrev) ([A-Z][A-Z0-9_]+) : (?:Int|Nat) := (.+)$', re.M)
PARAM_PIN = re.compile(r'\bQ\.([A-Z][A-Z0-9_]+)\s*=\s*\(?(\d+)')
LOWER_DEF = re.compile(r'^(?:def|abbrev) ([a-z][A-Za-z0-9_]*) : (?:Int|Nat) := (.+)$', re.M)
NUM = re.compile(r'(?<![\w.])(\d{6,})(?![\w.])')


def lit(raw):
    """Parse a decimal, 0x hex or `1 << k` literal to an int, or None."""
    raw = raw.strip().replace('_', '')
    if re.fullmatch(r'\d+', raw):
        return int(raw)
    if re.fullmatch(r'0x[0-9a-fA-F]+', raw):
        return int(raw, 16)
    m = re.fullmatch(r'1\s*<<\s*(\d+)', raw)
    return (1 << int(m.group(1))) if m else None


def production():
    """Map each production `pub const` value of at least MINV to the names that carry it."""
    out = {}
    for dp, _dns, fns in os.walk(RUST):
        for fn in fns:
            if not fn.endswith('.rs'):
                continue
            src = open(os.path.join(dp, fn), encoding='utf-8', errors='replace').read()
            for m in PUB.finditer(src):
                v = lit(m.group(2))
                if v is not None and v >= MINV:
                    out.setdefault(v, set()).add(m.group(1))
    return out


def strip_comments(s):
    """Remove Lean block and line comments from source text."""
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)


def main():
    prod = production()
    pinned_values, lower_found, inline = set(), {}, {}
    for p in leanfiles.walk(FORMAL):
        if leanfiles.is_generated(p):
            continue
        rel = os.path.relpath(p, FORMAL)
        src = strip_comments(open(p, encoding='utf-8', errors='replace').read())
        for m in UPPER_PIN.finditer(src):
            v = lit(m.group(2))
            if v is not None:
                pinned_values.add(v)
        for m in PARAM_PIN.finditer(src):
            pinned_values.add(int(m.group(2)))
        for m in LOWER_DEF.finditer(src):
            v = lit(m.group(2))
            if v is not None and v >= MINV:
                lower_found[m.group(1)] = (v, rel)
        for line in src.split('\n'):
            if re.search(r'(?:def|abbrev) [A-Za-z][A-Za-z0-9_]* : (?:Int|Nat) :=', line):
                continue
            if re.search(r'set_option\s+max\w+', line):
                continue
            for m in NUM.finditer(line):
                v = int(m.group(1))
                if v >= MINV:
                    inline.setdefault(v, set()).add(rel)

    bad = 0

    for name, (v, rel) in sorted(lower_found.items()):
        if name in LOWER_PINS:
            want = LOWER_PINS[name]
            hits = {n for vv, ns in prod.items() if vv == v for n in ns}
            if want not in hits:
                print(f'  {rel}: `{name} = {v}` is declared to stand for production `{want}`, whose '
                      f'value is not {v} (production names for {v}: {sorted(hits) or "none"})')
                bad += 1
            continue
        if name in LOWER_EXEMPT:
            continue
        print(f'  {rel}: `{name} = {v}` is a camelCase definition of a large literal, which '
              f'check_lean_consts.py does not scan. Declare it in LOWER_PINS (with the production '
              f'name it stands for) or in LOWER_EXEMPT (with why it has none).')
        bad += 1

    unpinned = []
    for v, files in sorted(inline.items()):
        if v not in prod or v in pinned_values or v in EXEMPT:
            continue
        unpinned.append((v, files))
    for v, files in unpinned:
        print(f'  {v} = production {sorted(prod[v])} is hand-typed inline in {len(files)} module(s) '
              f'and NO Lean name pins it, so check_lean_consts.py cannot compare it against '
              f'production: {sorted(files)[:4]}')
        bad += 1

    checked = sum(1 for v in inline if v in prod)
    print(f'inline constants: {len(inline)} distinct literal(s) >= {MINV} in handwritten Lean, '
          f'{checked} matching a production value, {len(EXEMPT)} exempt with a recorded reason, '
          f'{len(lower_found)} camelCase definition(s) adjudicated, {bad} problem(s)')
    return 1 if bad else 0





CONTROLS = [
    ('a pinned production constant loses its pin',
     'formal/Specie/Machines/CV1Height.lean',
     'def EMISSION_INITIAL : Int := 50000000',
     '-- def EMISSION_INITIAL : Int := 50000000',
     '50000000 = production'),
]


def selftest():
    import subprocess
    import shutil
    import hashlib
    import tempfile

    if main() != 0:
        print('SELFTEST ABORTED: the tree does not pass before any mutation')
        return 1
    tmp = tempfile.mkdtemp(prefix='inlineconstctl.')
    failed = 0
    for i, (label, rel, old, new, needle) in enumerate(CONTROLS):
        path = os.path.join(ROOT, rel)
        orig = open(path, 'rb').read()
        digest = hashlib.sha256(orig).hexdigest()
        backup = os.path.join(tmp, f'{i}.{os.path.basename(rel)}')
        shutil.copyfile(path, backup)
        text = orig.decode()
        if text.count(old) != 1:
            print(f'  CONTROL {i} "{label}": anchor occurs {text.count(old)} time(s), expected 1 '
                  f'-- the control is DISARMED, not passing')
            failed += 1
            continue
        try:
            open(path, 'w').write(text.replace(old, new))
            r = subprocess.run([sys.executable, os.path.abspath(__file__)],
                               capture_output=True, text=True)
            if not (r.returncode != 0 and needle in (r.stdout + r.stderr)):
                print(f'  CONTROL {i} "{label}": rc={r.returncode}, expected a failure naming '
                      f'"{needle}"')
                failed += 1
        finally:
            shutil.copyfile(backup, path)
            if hashlib.sha256(open(path, 'rb').read()).hexdigest() != digest:
                print(f'  CONTROL {i} "{label}": RESTORE FAILED -- {rel} is not as it was')
                failed += 1
    shutil.rmtree(tmp, ignore_errors=True)

    import io
    import contextlib
    extra = 0

    def ledger_ck(label, patch, undo, needle):
        nonlocal extra
        patch()
        try:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = main()
            out = buf.getvalue()
            if not (rc != 0 and needle in out):
                print(f'  CONTROL "{label}": rc={rc}, expected a failure naming "{needle}"')
                extra += 1
        finally:
            undo()

    # The subject must be an exemption that is still load-bearing: no Lean name pins this value,
    # so withdrawing it has to make the gate fail.
    _saved = EXEMPT.pop(1000000)
    ledger_ck('an exemption is withdrawn, so a coincidence must be adjudicated again',
              lambda: None, lambda: EXEMPT.__setitem__(1000000, _saved),
              '1000000 = production')
    _saved2 = LOWER_PINS.pop('katHalflife')
    ledger_ck('a camelCase pin loses its declaration',
              lambda: None, lambda: LOWER_PINS.__setitem__('katHalflife', _saved2),
              'katHalflife')

    total = len(CONTROLS) + 2
    print(f'inline-constant controls: {total - failed - extra}/{total} passed')
    return 1 if (failed or extra) else 0


if __name__ == '__main__':
    sys.exit(selftest() if '--selftest' in sys.argv else main())
