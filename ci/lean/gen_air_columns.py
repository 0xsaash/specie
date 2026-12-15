#!/usr/bin/env python3
"""Emit formal/Specie/Gen/AirColumns.lean: the AIR column and public-input numbers the corpus names.

The values come from `formal/extracted/block_tx24_columns.txt`, which the block_tx24 constraint
extraction test emits from the AIR's own constants. Each defining expression quoted in a doc comment
is parsed out of `prover/validity/src/air/block_tx24.rs`, so no offset or formula is typed twice.
`ci/lean/check_lean_consts.py` compares every generated name against that golden in both directions.

Usage: `ci/lean/gen_air_columns.py` writes the file; `--check` exits 1 if it would change.
"""
import os
import re
import sys
import textwrap

ROOT = os.environ.get('SPECIE_ROOT',
                      os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
GOLDEN = os.path.join(ROOT, 'formal/extracted/block_tx24_columns.txt')
RUST = os.path.join(ROOT, 'prover/validity/src/air/block_tx24.rs')
OUT = os.path.join(ROOT, 'formal/Specie/Gen/AirColumns.lean')

BESPOKE = {
    'FD_D': """/-- **The AIR column the DERIVED FORK LIMBS start at** (`block_tx24::FD_D`; the high limb is `FD_D + 1`).
    Worse to leave as a literal than `PI_NETWORK`: its Rust definition bottoms out through eight PRIVATE
    constants, so not even a qualified `pub const` comparison could reach it. -/""",
    'PI_NETWORK': """/-- **The public input the network id NETWORK id starts at** (`block_tx24::PI_NETWORK`; its companion limb is
    `PI_NETWORK + 1`). Statement-side, so it IS substituted: `Protocol.DomainAgrees` and the seed lambdas
    name it and never share an `omega` goal with a generated literal. -/""",
    'PI_HEIGHT': """/-- **The public input the BLOCK HEIGHT starts at** (`block_tx24::PI_HEIGHT`; the high limb is
    `PI_HEIGHT + 1`).

    **DECLARED BUT NOT SUBSTITUTED, deliberately.** The corpus's height-column uses all sit in one
    cluster -- `CV1HeightBinding` -> `Specie.Machines.TxToState.StateWelds.height_weld` -> the composition theorems --
    whose ROOT bridges to EXTRACTED gates, and those keep their literals because they are regenerated from
    the AIR and so are the drift detector. A named column cannot meet a generated literal inside one
    `omega` goal: `omega` keys its atoms SYNTACTICALLY, and unfolding this abbrev yields `t.pub_ (118 + 1)`
    rather than `t.pub_ 119`, because `simp only` with an equation lemma does not evaluate the numeral.
    Measured, three times, before accepting it.

    The pin still does its job from here: `ci/lean/check_lean_consts.py` compares this value to the
    AIR-emitted golden, so a column move is reported (and independently breaks the extracted gates). What
    it does not do is rename the cluster.

    `CV1HeightBinding` ties the pair to a CANONICAL bit decomposition, which is what closes the limb-pair
    alias -- `(2, 32512)` reconstructs to `p + 1 = 1` -- so a statement about these columns is about the
    block's real height and not a value congruent to it. -/""",
}

CAVEAT = {
    'PI_FEE': "The 12-limb aggregate fee digest follows the 4 baseFee limbs and has no `pub const` of its "
              "own, so this range is wider than the value the name denotes.",
}

MEANING = {
    'PI_FEE': "the header baseFee the base-fee division prices each tx at, as 4 16-bit limbs",
    'PI_MATURED': "`mcb0`, the FIRST matured coinbase commitment this block inserts (ZERO12 if none)",
    'PI_BRIDGE_OP_DIGEST': "the bridge-op digest",
    'PI_CCB1': "the SECOND own-coinbase commitment",
    'PI_HAS2': "whether a second own-coinbase is present",
    'PI_MCB1': "`mcb1`, the SECOND matured coinbase commitment",
    'PI_HAS2MAT': "whether a second maturation is present",
    'PI_PAYLOAD_LEN': "the block's payload VBYTES, count-determined (`state_machine::payload_vbytes`)",
    'PI_BLOCK_LOAD': "the block load, `max(total_inputs, ceil(block_segment_count / 8))`",
    'PI_PARENT_BF': "the PARENT's baseFee, as 16-bit limbs (parent base-fee option)",
    'PI_PARENT_PL': "the PARENT's payload VBYTES",
    'PI_PARENT_LD': "the PARENT's block load",
    'BLOCK_NUM_PIS': "block_tx24's TOTAL public-input count -- pinned so an appended input cannot pass "
                      "unnoticed. Spelled with the AIR in the name because `NUM_PIS` is a `pub const` in "
                      "nineteen modules, and a bare pin of it reads as ambiguous",
}


def wrap_doc(body):
    """Wrap one Lean doc comment to the corpus line width."""
    lines = textwrap.wrap(body, width=114, initial_indent='/-- ', subsequent_indent='    ')
    return '\n'.join(lines) + ' -/\n'


def golden():
    """Read the (name, value) rows of the AIR-emitted golden file."""
    out = []
    for line in open(GOLDEN):
        if line.startswith('#') or not line.strip():
            continue
        name, val = line.rstrip('\n').split('\t')
        out.append((name, int(val)))
    return out


def rust_exprs():
    """Map each `pub const NAME: usize` in block_tx24 to its defining expression."""
    src = open(RUST).read()
    return {m.group(1): m.group(2).strip()
            for m in re.finditer(r'^pub const ([A-Z][A-Z0-9_]+): usize = ([^;]+);', src, re.M)}


def main():
    rows = golden()
    exprs = rust_exprs()
    vals = dict(rows)
    num = vals.get('NUM_PIS')
    pis = sorted(((v, n) for n, v in rows if n.startswith('PI_')), key=lambda x: x[0])
    span, nextname = {}, {}
    for i, (v, n) in enumerate(pis):
        nxt = pis[i + 1][0] if i + 1 < len(pis) else num
        if nxt is not None:
            span[n] = nxt - v
        if i + 1 < len(pis):
            nextname[n] = pis[i + 1][1]

    o = []
    o.append('-- GENERATED by ci/lean/gen_air_columns.py -- do not edit.\n')
    o.append('''/-!
# The AIR column and public-input numbers the hand-written corpus names

A LEAF module, imported by everything that names a column -- including `V1Authorization`, which sits
UPSTREAM of `Specie.Protocol.ValidBlock` and so cannot reach anything declared there. That is the whole reason these
live in a module of their own rather than beside the `Params` record they describe: a constant that only
some of its users can see is a constant the rest keep as a literal.

All are `abbrev`, hence reducible, so every existing `omega` / `decide` / `rfl` / `linarith` step sees
straight through them and no proof had to change to adopt a name.

**Why named at all.** These are AIR constants that are DERIVED on the production side and move whenever a
column or public input is appended earlier. A statement that kept the literal would then be about a
DIFFERENT cell and would still typecheck -- the `DOM_TREE` failure shape, found once by comparison and not
by reading either side. `prover/validity/tests/pq_w24_constraint_extract.rs` emits the real values into
`formal/extracted/block_tx24_columns.txt`, this module is GENERATED from that file, and
`ci/lean/check_lean_consts.py` compares the two in both directions -- so a Lean pin that disagrees and an
emitted input the corpus never names are both red.

**DECLARING a name is not SUBSTITUTING it.** Most of these are declared and deliberately not substituted
into the proofs that use the corresponding literal; `PI_HEIGHT` below records the measurement that settled
why. The pin does its work from the comparison, not from the call sites.
-/\n\n''')
    o.append('namespace Specie.Gen.AirColumns\n\n')
    for name, v in rows:
        if name in BESPOKE:
            o.append(BESPOKE[name] + '\n')
        else:
            e = exprs.get(name)
            what = MEANING.get(name)
            parts = []
            if what:
                parts.append('**%s** (`block_tx24::%s`)' % (what[0].upper() + what[1:], name))
            else:
                parts.append('**`block_tx24::%s`**' % name)
            if e:
                parts.append('production defines it as `%s`' % e)
            if name in span:
                nx = nextname.get(name)
                parts.append('slots %d..%d%s'
                             % (v, v + span[name] - 1,
                                ', the next named input being `%s`' % nx if nx else ''))
            body = ', '.join(parts) + '.'
            if name in CAVEAT:
                body += ' ' + CAVEAT[name]
            o.append(wrap_doc(body))
        o.append('abbrev %s : Nat := %d\n\n' % (name, v))
    o.append('end Specie.Gen.AirColumns\n')
    text = ''.join(o)

    if '--check' in sys.argv:
        cur = open(OUT).read() if os.path.exists(OUT) else None
        if cur != text:
            print('STALE: formal/Specie/Gen/AirColumns.lean differs from gen_air_columns.py output')
            sys.exit(1)
        print('Gen/AirColumns.lean is fresh (%d names)' % len(rows))
        return
    open(OUT, 'w').write(text)
    print('wrote formal/Specie/Gen/AirColumns.lean: %d names from the AIR-emitted golden' % len(rows))


main()
