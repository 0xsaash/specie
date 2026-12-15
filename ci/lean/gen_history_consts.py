#!/usr/bin/env python3
"""Generate or verify the Lean history constants from conformance/history_accumulator_kats.json.

Writes two marked regions of formal/Specie/Block/HistoryConcrete.lean: the history domain tags
and frontier capacity constants, and the position fixtures (covering peak, path length,
direction sequence) of the exported receipts. Domain tags are checked against their expected
ASCII spelling, and the maximum height against 2^peaks - 2.

Usage: gen_history_consts.py [--verify]   (no option)  rewrite the generated regions in place
--verify     exit 1 if the file differs from what the generator would emit
"""

import json
import os
import sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
KATS = os.path.join(ROOT, 'conformance', 'history_accumulator_kats.json')
LEAN = os.path.join(ROOT, 'formal', 'Specie', 'Block/HistoryConcrete.lean')
BEGIN = '-- BEGIN GENERATED HISTORY CONSTANTS (ci/lean/gen_history_consts.py) — DO NOT EDIT BY HAND'
END = '-- END GENERATED HISTORY CONSTANTS'
BEGIN_R = '-- BEGIN GENERATED RECEIPT FIXTURES (ci/lean/gen_history_consts.py) — DO NOT EDIT BY HAND'
END_R = '-- END GENERATED RECEIPT FIXTURES'

EXPECT_ASCII = {'dom_hist_leaf': 'HLEF', 'dom_hist_node': 'HNOD', 'dom_hist_bag': 'HBAG'}


def emit() -> str:
    j = json.load(open(KATS))
    tags = {}
    for key, ascii_want in EXPECT_ASCII.items():
        v = int(j[key], 16)
        got = v.to_bytes(4, 'big').decode('ascii', errors='replace')
        if got != ascii_want:
            raise SystemExit(f'{key} = 0x{v:08x} decodes to {got!r}, expected {ascii_want!r}')
        tags[key] = v
    peaks = int(j['hist_peaks'])
    max_height = int(j['hist_max_height'])
    if max_height != (1 << peaks) - 2:
        raise SystemExit(f'hist_max_height {max_height} is not 2^{peaks} - 2')

    out = [BEGIN, '']
    out.append('/-- the history LEAF domain tag, from the export (ASCII "HLEF") -/')
    out.append(f"def DOM_HIST_LEAF : Int := 0x{tags['dom_hist_leaf']:08x}")
    out.append('')
    out.append('/-- the history NODE domain tag, from the export (ASCII "HNOD") -/')
    out.append(f"def DOM_HIST_NODE : Int := 0x{tags['dom_hist_node']:08x}")
    out.append('')
    out.append('/-- the history BAG domain tag, from the export (ASCII "HBAG") -/')
    out.append(f"def DOM_HIST_BAG : Int := 0x{tags['dom_hist_bag']:08x}")
    out.append('')
    out.append('/-- frontier slots, from `history_accumulator_kats.json.hist_peaks` -/')
    out.append(f'def HIST_PEAKS : Nat := {peaks}')
    out.append('')
    out.append("/-- the largest entering count that can accept another leaf, from the export's")
    out.append('    `hist_max_height`. Checked there to equal `2 ^ HIST_PEAKS - 2`. -/')
    out.append(f'def HIST_MAX_HEIGHT : Nat := {max_height}')
    out.append('')
    out.append('/-- the largest representable count: every slot occupied. -/')
    out.append(f'def HIST_MAX_COUNT : Nat := {max_height + 1}')
    out.append('')
    out.append('/-- the three tags are DISTINCT — leaf, node and bag must not alias. -/')
    out.append('theorem hist_tags_distinct :')
    out.append('    DOM_HIST_LEAF ≠ DOM_HIST_NODE ∧ DOM_HIST_NODE ≠ DOM_HIST_BAG')
    out.append('      ∧ DOM_HIST_LEAF ≠ DOM_HIST_BAG := by')
    out.append('  refine ⟨?_, ?_, ?_⟩ <;> decide')
    out.append('')
    out.append('/-- each tag is a canonical field value (below the KoalaBear prime), so it needs no')
    out.append('    canonicality premise where it is injected into a lane. -/')
    out.append('theorem hist_tags_canonical :')
    out.append('    (0 ≤ DOM_HIST_LEAF ∧ DOM_HIST_LEAF < 2130706433)')
    out.append('      ∧ (0 ≤ DOM_HIST_NODE ∧ DOM_HIST_NODE < 2130706433)')
    out.append('      ∧ (0 ≤ DOM_HIST_BAG ∧ DOM_HIST_BAG < 2130706433) := by')
    out.append('  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide')
    out.append('')
    out.append('/-- the capacity relation the export is checked against: a full frontier holds one more leaf')
    out.append('    than the largest appendable count. -/')
    out.append('theorem hist_capacity : HIST_MAX_COUNT = HIST_MAX_HEIGHT + 1')
    out.append('    ∧ HIST_MAX_COUNT = 2 ^ HIST_PEAKS - 1 := by')
    out.append('  refine ⟨?_, ?_⟩ <;> decide')
    out.append('')
    out.append(END)
    return '\n'.join(out)


def emit_receipts() -> str:
    """Emit Lean theorems pinning each exported receipt's derived positions."""
    j = json.load(open(KATS))
    rs = j['receipts']
    out = [BEGIN_R, '']
    out.append(f'-- {len(rs)} exported receipts; each pins the DERIVED covering peak, interval start, path')
    out.append('-- length AND direction sequence against the production-computed vector.')
    for idx, r in enumerate(rs):
        n = int(r['against_count'])
        h = int(r['height'])
        slot = int(r['peak_slot'])
        start = int(r['interval_start'])
        plen = len(r['path'])
        if plen != slot:
            raise SystemExit(f'receipt {idx}: path length {plen} != peak_slot {slot}')
        dirs = ['true' if ((h - start) >> l) & 1 == 1 else 'false' for l in range(slot)]
        out.append(f'theorem receipt_pos_{idx} : coveringPeak {n} {h} = some ({slot}, {start}) := by decide')
        out.append(f'theorem receipt_len_{idx} : pathLen {n} {h} = some {plen} := by decide')
        out.append(f'theorem receipt_dirs_{idx} : dirSeq {n} {h} = some [{", ".join(dirs)}] := by decide')
    out.append('')
    out.append(END_R)
    return '\n'.join(out)


def splice(src: str, begin: str, end: str, want: str, verify: bool) -> tuple:
    """Replace or verify the marked region of `src`; returns (new_src, error)."""
    i, k = src.find(begin), src.find(end)
    if i < 0 or k < 0:
        return None, f'  MARKERS MISSING ({begin[:40]}…) in formal/Specie/Block/HistoryConcrete.lean'
    region = src[i:k + len(end)]
    if verify:
        if region == want:
            return src, None
        wl, rl = want.splitlines(), region.splitlines()
        detail = ''
        for n, (a, b) in enumerate(zip(rl, wl)):
            if a != b:
                detail = f'\n    first difference at region line {n + 1}:\n      in file:  {a}\n      expected: {b}'
                break
        else:
            detail = f'\n    region has {len(rl)} lines, generator emits {len(wl)}'
        return None, ('  STALE    HistoryConcrete differs from conformance/history_accumulator_kats.json'
                      ' — regenerate: ci/lean/gen_history_consts.py' + detail)
    return src[:i] + want + src[k + len(end):], None


def main() -> int:
    src = open(LEAN).read()
    i, k = src.find(BEGIN), src.find(END)
    if i < 0 or k < 0:
        print('  MARKERS MISSING in formal/Specie/Block/HistoryConcrete.lean')
        return 1
    verify = '--verify' in sys.argv
    for begin, end, want in ((BEGIN, END, emit()), (BEGIN_R, END_R, emit_receipts())):
        src, err = splice(src, begin, end, want, verify)
        if err:
            print(err)
            return 1
    if verify:
        n = len(json.load(open(KATS))['receipts'])
        print(f'  ok       history constants and {n} receipt position fixtures are current')
        return 0
    open(LEAN, 'w').write(src)
    print('  wrote the history constants and receipt fixtures into formal/Specie/Block/HistoryConcrete.lean')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
