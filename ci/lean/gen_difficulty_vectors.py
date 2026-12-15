#!/usr/bin/env python3
"""Generate the Lean difficulty test vectors from conformance/difficulty_kats.json.

Rewrites the marked generated block of formal/Specie/Block/AsertSpec.lean with the ASERT difficulty
vectors and the compact-target (nBits) decode vectors from the conformance export, so the Lean
specification is checked against the same known-answer tests as the node.

Usage: `ci/lean/gen_difficulty_vectors.py` (writes the block), `--verify` (exit 1 if the block
differs from what the export would produce).
"""

import json, os, re, sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
KATS = os.path.join(ROOT, 'conformance', 'difficulty_kats.json')
LEAN = os.path.join(ROOT, 'formal', 'Specie', 'Block/AsertSpec.lean')
BEGIN = '-- BEGIN GENERATED VECTORS (ci/lean/gen_difficulty_vectors.py) — DO NOT EDIT BY HAND'
END = '-- END GENERATED VECTORS'


def decode_compact(nbits: int) -> int:
    """Decode a Bitcoin compact nBits value to its integer target, rejecting sign bit and exponent > 32."""
    e, m = nbits >> 24, nbits & 0x007FFFFF
    if nbits & 0x00800000:
        raise SystemExit('anchor.target_nbits has the sign bit set')
    if e > 32:
        raise SystemExit(f'anchor.target_nbits exponent {e} exceeds the decoder cut e <= 32')
    return m >> (8 * (3 - e)) if e <= 3 else m * 256 ** (e - 3)


def lean_nat(target_hex: str) -> str:
    """Render a 64-hex big-endian target as a Lean numeral, keeping hex and stripping leading zeros."""
    h = target_hex.lstrip('0')
    return '0' if h == '' else f'0x{h}'


def ident(name: str) -> str:
    s = re.sub(r'[^A-Za-z0-9_]', '_', name)
    if not re.match(r'^[A-Za-z_]', s):
        raise SystemExit(f'vector name {name!r} does not start a Lean identifier')
    return s


def emit() -> str:
    j = json.load(open(KATS))
    anchor = j['anchor']
    tgt = decode_compact(int(anchor['target_nbits'], 16))
    out = [BEGIN]
    out.append('')
    out.append('/-- λ, from `difficulty_kats.json.halflife_seconds` -/')
    out.append(f"def katHalflife : Int := {j['halflife_seconds']}")
    out.append('')
    out.append('/-- I, from `difficulty_kats.json.interval_seconds` -/')
    out.append(f"def katInterval : Int := {j['interval_seconds']}")
    out.append('')
    out.append('/-- the anchor, from `difficulty_kats.json.anchor` -/')
    out.append(f"def katAnchorHeight : Int := {anchor['height']}")
    out.append(f"def katAnchorTime : Int := {anchor['time']}")
    out.append('')
    out.append(f"/-- the anchor target, decoded from `anchor.target_nbits = {anchor['target_nbits']}` -/")
    out.append(f'def katAnchorTarget : Nat := {tgt}')
    out.append('')
    out.append("/-- the decode this generator performed, re-encoded by the kernel against the export's own")
    out.append('    compact form — so the literal above is checked, not trusted -/')
    out.append(f"theorem kat_anchor_target_encodes : compactEncode katAnchorTarget = {anchor['target_nbits']} :=")
    out.append('  by decide')
    out.append('')
    out.append("/-- the configured ceiling is inside `byteLen`'s fuelled domain, so `asertTarget_in_fuel_domain`")
    out.append('    applies to every target these rows exercise -/')
    out.append('theorem kat_anchor_target_in_fuel_domain : katAnchorTarget < 256 ^ 33 := by decide')
    out.append('')
    out.append('/-- the exported configuration applied to a parent timestamp at height `h`. The export carries no')
    out.append('    separate ceiling key, so the anchor target serves as both anchor and MAX_TARGET — which is')
    out.append('    the launch configuration the rows were produced under. -/')
    out.append('def nbitsAt (h t : Int) : Nat :=')
    out.append('  asertNBits katHalflife katInterval katAnchorTime katAnchorHeight katAnchorTarget')
    out.append('    katAnchorTarget h t')
    out.append('')
    out.append(f"-- {len(j['vectors'])} rows, one per exported vector")
    for v in j['vectors']:
        h, pt = v['height'], v['parent_time']
        t = f'({pt})' if pt < 0 else f'{pt}'
        out.append(f"theorem vec_{ident(v['name'])} : nbitsAt {h} {t} = {v['nbits']} := by decide")
    out.append('')
    dec = j['nbits_decode']['vectors']
    out.append(f"-- {len(dec)} CompactDecode BOUNDARY rows, from `difficulty_kats.json.nbits_decode`. These are")
    out.append('-- the DECODE direction, not ASERT: `Specie.Machines.PowSpec.targetOfNBits` against the exported contract at the')
    out.append("-- exponent boundaries the ASERT rows cannot reach (the fixed anchor puts every one of those at")
    out.append('-- exponent 0x1b..0x1e). A `rejected` row must come back `none`, and the two rejections have')
    out.append('-- different causes -- the sign bit, and an exponent past 32 -- so both are pinned.')
    for v in dec:
        rhs = 'none' if v.get('rejected') else f"some {lean_nat(v['target'])}"
        out.append(f"theorem kat_decode_{ident(v['name'])} : "
                   f"Specie.Machines.PowSpec.targetOfNBits {v['nbits']} = {rhs} := by decide")
    out.append('')
    out.append(END)
    return '\n'.join(out)


def main() -> int:
    src = open(LEAN).read()
    i, k = src.find(BEGIN), src.find(END)
    if i < 0 or k < 0:
        print('  MARKERS MISSING in formal/Specie/Block/AsertSpec.lean')
        return 1
    region = src[i:k + len(END)]
    want = emit()
    if '--verify' in sys.argv:
        if region == want:
            kats = json.load(open(KATS))
            n, d = len(kats['vectors']), len(kats['nbits_decode']['vectors'])
            print(f'  ok       difficulty vectors generated from the export are current '
                  f'({n} ASERT + {d} decode rows)')
            return 0
        print('  STALE    formal/Specie/Block/AsertSpec.lean\'s generated vector block differs from '
              'conformance/difficulty_kats.json — regenerate: ci/lean/gen_difficulty_vectors.py')
        wl, rl = want.splitlines(), region.splitlines()
        for n, (a, b) in enumerate(zip(rl, wl)):
            if a != b:
                print(f'    first difference at region line {n + 1}:')
                print(f'      in file:  {a}')
                print(f'      expected: {b}')
                break
        else:
            print(f'    region has {len(rl)} lines, generator emits {len(wl)}')
        return 1
    open(LEAN, 'w').write(src[:i] + want + src[k + len(END):])
    kats = json.load(open(KATS))
    print(f"  wrote {len(kats['vectors'])} ASERT + {len(kats['nbits_decode']['vectors'])} decode rows into "
          f"formal/Specie/Block/AsertSpec.lean")
    return 0


if __name__ == '__main__':
    sys.exit(main())
