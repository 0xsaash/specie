#!/usr/bin/env python3
"""Emit formal/Specie/Gen/PubOfBlock.lean: the public row of a block proof, named and laid out.

Without names, `t.pub_ 54` is an anonymous slot (limb 0 of the owner-set digest in block_tx24), so
statements about the public half of a trace could be about a row chosen freely. Two layers:
`PubVals` + `pubOf` is the layout. Tail offsets are asserted against
`formal/extracted/block_tx24_columns.txt`, which the AIR emits. The prefix (slots 0 .. PI_FEE-1) has
no named constants in production, so its total must equal `PI_FEE` and the words welded to trace
columns (`rOld`, `rNew`, `ain`/`aout`, `ownerDigest`, `msgDigest`) must land where the
extracted weld gates put them. `emission`, `ccb`, `opDigest` and `spentCin` are pinned only by
the total and their position between welded neighbours, which is weaker.
`pubValsOf` is the content: each public value as a function of the block, which gives the weld
obligations of `PubWeldSat.PubWelds` their provenance.

Usage: gen_pub_of_block.py (writes the file), --check (exit 1 if the file would change).
"""
import importlib.util
import os
import re
import sys

ROOT = os.environ.get('SPECIE_ROOT',
                      os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
GOLDEN = os.path.join(ROOT, 'formal/extracted/block_tx24_columns.txt')
OUT = os.path.join(ROOT, 'formal/Specie/Gen/PubOfBlock.lean')

PREFIX = [
    ('rOld', 'word', 12, None, "the PARENT state root -- `R` in production's `public_inputs`"),
    ('rNew', 'word', 12, None, "the state root this block produces -- `R'`"),
    ('emissionLo', 'scalar', 1, None, "the block's emission, low 16 bits"),
    ('emissionHi', 'scalar', 1, None, "the block's emission, high bits"),
    ('ccb', 'word', 12, None,
     "the commitment of the block's OWN coinbase (the coin ENTERING the ring, welded to `ring.leaf_new`, "
     "NOT the matured one)"),
    ('ainLo', 'scalar', 1, None, "the input-amount accumulator, the sum of the amounts' low 16-bit limbs"),
    ('ainHi', 'scalar', 1, None, "the input-amount accumulator, the sum of the amounts' high limbs"),
    ('aoutLo', 'scalar', 1, None, "the output-amount accumulator, the sum of the amounts' low 16-bit limbs"),
    ('aoutHi', 'scalar', 1, None, "the output-amount accumulator, the sum of the amounts' high limbs"),
    ('opDigest', 'word', 12, None,
     "the OP-SEQUENCE binding digest: the MD-fold of the executed op leaves from `ZERO`, which is "
     "`(opTable H b).foldl H.P ZERO` -- the value `hdr.executionRoot` must equal"),
    ('ownerDigest', 'word', 12, None,
     "the owner-set digest: the MD-fold over every `InputDelete`'s owner, in segment order"),
    ('spentCin', 'word', 12, None,
     "the coin-exact seam: the FIRST active delete's commitment (`ZERO` when the block has no delete)"),
    ('msgDigest', 'word', 12, None,
     "the message-set digest: the MD-fold over each delete's signed message, in segment order"),
]
TAIL = [
    ('baseFee', 'limbs', 4, 'PI_FEE', "the header baseFee the base-fee division prices each tx at"),
    ('feeDigest', 'word', 12, None,
     "the aggregate fee digest -- the MD-fold over each tx's realized fee. Production gives it no "
     "`pub const`, so it is pinned only by sitting between `PI_FEE` and `PI_MATURED`"),
    ('matured0', 'word', 12, 'PI_MATURED',
     "`mcb0`: the FIRST matured coinbase commitment this block inserts (`ZERO` if none)"),
    ('heightLo', 'scalar', 1, 'PI_HEIGHT', "the block height, low 16 bits"),
    ('heightHi', 'scalar', 1, None, "the block height, high bits"),
    ('bridgeOpDigest', 'word', 12, 'PI_BRIDGE_OP_DIGEST', "the bridge-op digest"),
    ('ccb1', 'word', 12, 'PI_CCB1', "the SECOND own-coinbase commitment (`ZERO` when there is NOT one)"),
    ('has2', 'scalar', 1, 'PI_HAS2', "1 when a second own-coinbase is present, else 0"),
    ('mcb1', 'word', 12, 'PI_MCB1', "`mcb1`: the SECOND matured coinbase commitment"),
    ('has2mat', 'scalar', 1, 'PI_HAS2MAT', "1 when a second maturation is present, else 0"),
    ('payloadLen', 'scalar', 1, 'PI_PAYLOAD_LEN', "the block's payload VBYTES (count-determined)"),
    ('blockLoad', 'scalar', 1, 'PI_BLOCK_LOAD',
     "the block load. For a while the one slot NO gate in the corpus mentioned: the AIR asserts "
     "`BLOAD - pub[PI_BLOCK_LOAD]` on the last row unconditionally, but extraction claims a constraint by "
     "ANCHOR COLUMN and no region anchored `BLOAD`, so that weld alone was absent while `BLOAD`'s own "
     "defining gates were present. Now extracted as `Extracted.BlockLoad.gc3`. It is in no premise list "
     "yet, so it is citable but not assumed in the bundle"),
    ('parentBaseFee', 'limbs', 2, 'PI_PARENT_BF', "the PARENT's baseFee (parent base-fee option)"),
    ('parentPayloadLen', 'scalar', 1, 'PI_PARENT_PL', "the PARENT's payload VBYTES"),
    ('parentLoad', 'scalar', 1, 'PI_PARENT_LD', "the PARENT's block load"),
    ('network', 'limbs', 2, 'PI_NETWORK',
     "the network id. NOT block-determined: the fold pins it at the base step to "
     "`network_of(genesis_id)` and to equality across every step"),
]

LEAN_TYPE = {'word': 'Word', 'limbs': 'Nat → Int', 'scalar': 'Int'}
LAYER2 = r"""
-- ── LAYER 2: the public values as functions of the block ──────────────────────────────────────────────

variable {Sig : Type}

/-- a BRIDGE_LOCK's locked amount, which leaves `S` the way an output does -- so production's `AOUT`
    accumulator counts it (`Op::OutputInsert | Op::BridgeLock` share the bucket). `0` for other kinds. -/
def lockAmount : Kind → Int
  | .spend => 0
  | .lock a _ _ => a
  | .register _ _ => 0

/-- `AIN`: every input's amount, over every tx in block order. -/
def sumIn (b : Body Sig) : Int :=
  (b.txs.map (fun tx => (tx.inputs.map (fun i => i.coin.amount)).sum)).sum

/-- `AOUT`: every output's amount PLUS each lock's locked amount, over every tx in block order. -/
def sumOut (b : Body Sig) : Int :=
  (b.txs.map (fun tx => (tx.outputs.map (fun o => o.coin.amount)).sum + lockAmount tx.kind)).sum

/-- the owners production folds into the owner-set digest: one per `InputDelete`, in SEGMENT order --
    which for deletes is txs in block order and, inside a tx, inputs in order (matured inserts and
    outputs are not deletes, so they do not interleave). -/
def deleteOwners (b : Body Sig) : List Word :=
  b.txs.flatMap (fun tx => tx.inputs.map (fun i => i.coin.owner))

/-- the coin production puts in `spent_cin`: the FIRST delete's commitment, `ZERO` for a block with none. -/
def firstSpentCin (H : Prim) (b : Body Sig) : Word :=
  match b.txs.findSome? (fun tx => tx.inputs.head?) with
  | some i => commit H i.coin
  | none => ZERO

/-- **The public values this module does NOT derive from the block**, one field per reason.

    Kept as a record rather than as extra hypotheses so that what is owed is COUNTABLE: `pubValsOf`
    below is total, and every value in it either comes from the block or is named here. The two kinds of
    reason:

    * NOT BLOCK-DETERMINED. `network` is the chain's, pinned by the fold's base step, not by this block.
      `parentPayloadLen` / `parentLoad` are the PARENT's occupancy, which `Header` does not carry.
    * NOT YET READ OFF PRODUCTION. The rest are built by functions this module has not transcribed
      (`msg_digest_of_active`, `fee_digest_of_active`, the maturation and occupancy builders). They are
      derivable in principle; nothing here claims they are not. -/
structure PubAux where
  /-- the MD-fold over each delete's signed message (`msg_digest_of_active`). Needs the decoder's
      message, which is the parameterised half of the statement. -/
  msgDigest : Word
  /-- the MD-fold over each tx's realized fee (`fee_digest_of_active`). -/
  feeDigest : Word
  /-- the bridge-op digest. -/
  bridgeOpDigest : Word
  /-- the PARENT's occupancy pair, which `Header` does not carry. -/
  parentPayloadLen : Int
  parentLoad : Int
  /-- the network id, the chain's rather than the block's. -/
  network : Nat → Int

/-- **THE PUBLIC INPUTS OF A BLOCK.** The prefix is read off production's own builder; the rest is `A`.

    This is what makes a weld obligation mean something. `Specie.Machines.PubWeldSat.PubWelds` says the builder's
    accumulator equals `t.pub_ K` on the row a selector picks; with `pub := pubOf (pubValsOf …)` that
    stops being a claim about an arbitrary row and becomes "the accumulator reaches THIS block's
    digest". None of those obligations is discharged by this definition -- every welded column is
    builder-DEFINED or a permutation output, so each weld is a theorem about the construction's
    accumulators, not a `rfl`. What changes is that the statement now says which block it is about. -/
def pubValsOf (H : Prim) (parent hdr : Header) (b : Body Sig) (A : PubAux) : PubVals where
  rOld := parent.stateRoot
  rNew := hdr.stateRoot
  emissionLo := lo16 (H.emission hdr.height)
  emissionHi := hi16 (H.emission hdr.height)
  ccb := match b.coinbase with
         | c :: _ => commit H c
         | [] => ZERO
  -- the fee accumulators are sums of the amounts' 16-bit LIMBS, not limbs of the sum (`public_inputs_fee`: `ain[0] += lo(amount); ain[1] += hi(amount)`);
  -- the two differ as soon as the low limbs carry, and the AIR's `AIN` / `AIN+1` cells accumulate the limbs unreduced
  ainLo := (b.txs.map (fun tx => (tx.inputs.map (fun i => lo16 i.coin.amount)).sum)).sum
  ainHi := (b.txs.map (fun tx => (tx.inputs.map (fun i => hi16 i.coin.amount)).sum)).sum
  aoutLo := (b.txs.map (fun tx => (tx.outputs.map (fun o => lo16 o.coin.amount)).sum + lo16 (lockAmount tx.kind))).sum
  aoutHi := (b.txs.map (fun tx => (tx.outputs.map (fun o => hi16 o.coin.amount)).sum + hi16 (lockAmount tx.kind))).sum
  opDigest := (opTable H b).foldl H.P ZERO
  ownerDigest := (deleteOwners b).foldl H.P ZERO
  spentCin := firstSpentCin H b
  msgDigest := A.msgDigest
  baseFee := fun i => if i = 0 then lo16 hdr.baseFee else if i = 1 then hi16 hdr.baseFee else 0
  feeDigest := A.feeDigest
  -- `block_tx24.rs` (the public-input builder): `mcb0` / `mcb1` are the commitments of the first and second ACTIVE
  -- matured segments (ZERO12 if absent) and `has2mat = (nmat >= 2)`. `b.matured` pairs each popped commitment with its
  -- slot, in segment order, so these are its first two entries.
  matured0 := match b.matured with | m :: _ => m.1 | [] => ZERO
  heightLo := lo16 hdr.height
  heightHi := hi16 hdr.height
  bridgeOpDigest := A.bridgeOpDigest
  -- `ccb1` = the 2nd coinbase output's commitment, `ZERO12` if single-output (production, MAXCB = 2)
  ccb1 := match b.coinbase with | _ :: c :: _ => commit H c | _ => ZERO
  -- `PI_HAS2` is `1` exactly when a second own coinbase is present, i.e. when the body has two coinbase coins: the
  -- AIR welds it to `SCB2` on the first row of segment 1, and `SCB2` fires there iff `2 <= coinbase.length`
  -- (`Specie.Machines.CoinbaseLink.has2_is_scb2`). Count-determined, so it is a function of the block, not an auxiliary.
  has2 := if 2 ≤ b.coinbase.length then 1 else 0
  mcb1 := match b.matured with | _ :: m :: _ => m.1 | _ => ZERO
  has2mat := if 2 ≤ b.matured.length then 1 else 0
  -- `payload_len` and `block_load` are the occupancy quantities the NEXT header's base fee consumes (the fold welds
  -- `pl_latest` / `load_latest` to them), which is exactly what `Specie.Protocol.ValidBlock.base_fee` states for a parent body
  payloadLen := H.payloadLen b.words
  blockLoad := H.blockLoad b.coinbase.length (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3) b.releases.length
  parentBaseFee := fun i => if i = 0 then lo16 parent.baseFee else if i = 1 then hi16 parent.baseFee else 0
  parentPayloadLen := A.parentPayloadLen
  parentLoad := A.parentLoad
  network := A.network

/-- **the op-sequence digest IS the header's `executionRoot`** when the header is the block's own.
    `BlockComposition`'s `execution_root` field states exactly this equality, so a composition that has
    it hands this module the slot-42 word with no further work. -/
theorem opDigest_eq_executionRoot (H : Prim) (parent hdr : Header) (b : Body Sig) (A : PubAux)
    (h : hdr.executionRoot = (opTable H b).foldl H.P ZERO) :
    (pubValsOf H parent hdr b A).opDigest = hdr.executionRoot := by
  simpa [pubValsOf] using h.symm

/-- **the twenty-four state-root slots are the parent's root then this block's**, limb by limb. This is
    the form `StateRail`'s twenty-four welds consume: they speak about `t.pub_ K`, not about a record
    field, so the layout and the content have to be composed before they can be used at all. -/
theorem stateRoot_slots (H : Prim) (parent hdr : Header) (b : Body Sig) (A : PubAux) (i : Nat)
    (hi : i < 12) :
    pubOf (pubValsOf H parent hdr b A) i = lb parent.stateRoot i ∧
    pubOf (pubValsOf H parent hdr b A) (12 + i) = lb hdr.stateRoot i := by
  refine ⟨?_, ?_⟩
  · show (if i < 12 then lb (pubValsOf H parent hdr b A).rOld i else _) = _
    rw [if_pos hi]; rfl
  · have h1 : ¬ (12 + i < 12) := by omega
    have h2 : 12 + i < 24 := by omega
    show (if 12 + i < 12 then _ else if 12 + i < 24 then lb (pubValsOf H parent hdr b A).rNew (12 + i - 12) else _) = _
    rw [if_neg h1, if_pos h2]
    congr 1
    omega

"""



def pub_refs():
    path = os.path.join(ROOT, 'formal/extracted/block_tx24_pub_refs.txt')
    out = {}
    with open(path) as fh:
        for line in fh:
            if line.startswith('#') or not line.strip():
                continue
            slot, n = line.rstrip('\n').split('\t')
            out[int(slot)] = int(n)
    assert out, 'the public-input coverage file is empty -- regenerate it from the AIR'
    return out


def check_against_refs(rows, pi_fee):
    refs = pub_refs()
    covered, gaps = [], []
    for field, _kind, width, _a, _d, off in rows:
        if off >= pi_fee:
            break
        slots = range(off, off + width)
        missing = [s for s in slots if s not in refs]
        if missing:
            gaps.append((field, missing))
        covered.append((field, off, width, min(refs.get(s, 0) for s in slots)))
    assert not gaps, ('FREE PUBLIC INPUT(S): no constraint references %s. The prover chooses an '
                      'unreferenced public input, so the layout cannot claim it carries a '
                      'block-derived value.' % '; '.join('%s slots %s' % g for g in gaps))
    return covered


def golden():
    out = {}
    for line in open(GOLDEN):
        if line.startswith('#') or not line.strip():
            continue
        name, val = line.rstrip('\n').split('\t')
        out[name] = int(val)
    return out


def welded_slots():
    spec = importlib.util.spec_from_file_location('gpw', os.path.join(ROOT, 'ci/lean/gen_pub_weld.py'))
    gpw = importlib.util.module_from_spec(spec)
    sys.modules['gpw'] = gpw
    spec.loader.exec_module(gpw)
    ledger = {}
    for line in open(os.path.join(ROOT, 'ci/lean/extracted_air_spaces.tsv')):
        if line.startswith('#') or not line.strip():
            continue
        f = line.rstrip('\n').split('\t')
        if len(f) >= 5:
            ledger[f[4]] = (f[2], f[3])
    out = {}
    for name, body in gpw.gate_bodies().items():
        ns = name.rsplit('.', 1)[0]
        if ledger.get(ns, ('?', '?')) != ('block', 'gates'):
            continue
        m = gpw.FAM1.match(body)
        if m:
            out.setdefault(int(m.group(3)), set()).add(int(m.group(2)))
            continue
        m = gpw.FAM.match(body)
        if m:
            out.setdefault(int(m.group(5)), set()).update((int(m.group(3)), int(m.group(4))))
    return out


def build():
    g = golden()
    rows, off = [], 0
    for field, kind, width, anchor, doc in PREFIX + TAIL:
        if anchor is not None:
            want = g.get(anchor)
            assert want is not None, 'the golden has no row %s -- regenerate it from the AIR' % anchor
            assert want == off, ('LAYOUT DISAGREES WITH PRODUCTION: %s computes to slot %d but the '
                                 'AIR-emitted golden says %s = %d' % (field, off, anchor, want))
        rows.append((field, kind, width, anchor, doc, off))
        off += width
    total = g.get('BLOCK_NUM_PIS')
    assert total is not None, 'the golden has no BLOCK_NUM_PIS row'
    assert off == total, ('LAYOUT TOTAL DISAGREES: the table covers %d slots, the AIR says '
                          'BLOCK_NUM_PIS = %d' % (off, total))
    pre = sum(w for _f, _k, w, _a, _d in PREFIX)
    assert pre == g['PI_FEE'], ('PREFIX TOTAL DISAGREES: %d slots before the fee tail, PI_FEE = %d'
                                % (pre, g['PI_FEE']))
    return rows, g


def check_against_welds(rows):
    ws = welded_slots()
    checked = []
    for field, kind, width, _a, _d, off in rows:
        slots = set(range(off, off + width))
        hit = slots & set(ws)
        if not hit:
            continue
        checked.append((field, off, width, len(hit)))
    want = {'rOld', 'rNew', 'ainLo', 'ainHi', 'aoutLo', 'aoutHi', 'ownerDigest', 'msgDigest'}
    got = {f for f, _o, _w, _n in checked}
    missing = sorted(want - got)
    assert not missing, ('the AIR no longer welds %s to a public cell, so the layout for it is pinned '
                         'only by the total -- re-derive the prefix before trusting this file' % missing)
    extra = sorted(got - want)
    return checked, extra


def main():
    rows, g = build()
    checked, extra = check_against_welds(rows)
    covered = check_against_refs(rows, g['PI_FEE'])

    o = []
    o.append('-- GENERATED by ci/lean/gen_pub_of_block.py -- do not edit.\n')
    o.append('--\n')
    for line in __doc__.strip().splitlines()[2:]:
        o.append(('-- ' + line).rstrip() + '\n')
    o.append('--\n-- PINNED AGAINST THE AIR\'S OWN WELD GATES at generation time:\n')
    for f, off, width, n in checked:
        o.append('--   %-18s slots %3d..%-3d  %d welded slot(s)\n' % (f, off, off + width - 1, n))
    if extra:
        o.append('--   (also welded, beyond the named expectation: %s)\n' % ', '.join(extra))
    o.append('--\n-- AND, the WEAKER second tier, from the AIR-emitted public-input coverage\n')
    o.append('-- (`formal/extracted/block_tx24_pub_refs.txt`): every prefix slot is referenced by at\n')
    o.append('-- least this many constraints. Referenced is NECESSARY, NOT SUFFICIENT -- a slot can be\n')
    o.append('-- referenced and still be free under a selector that is zero on every row -- so this\n')
    o.append('-- rules out a FREE public input (the payloadRoot class) and nothing stronger:\n')
    for f, off, width, least in covered:
        o.append('--   %-18s slots %3d..%-3d  >= %d constraint(s) per slot\n'
                 % (f, off, off + width - 1, least))
    o.append('import Specie.Gen.AirColumns\nimport Specie.Protocol.ValidBlock\n\n')
    o.append('namespace Specie.Gen.PubOfBlock\n\n')
    o.append('open Specie.Machines.LockAuth (Word ZERO)\nopen Specie.Protocol\n\n')
    o.append('''/-- one limb of a `Word` as the public row sees it. Total on `Nat`, so a slot lemma is `rfl`
    rather than a case split, and out of range is `0` -- which is what a `Row` outside its field means. -/
def lb (W : Word) (i : Nat) : Int := if h : i < 12 then W ⟨i, h⟩ else 0

''')

    o.append('/-- **THE PUBLIC VALUES of a block_tx24 proof**, one field per named input. -/\n')
    o.append('structure PubVals where\n')
    for field, kind, width, anchor, doc, off in rows:
        rng = ('slot %d' % off) if width == 1 else ('slots %d..%d' % (off, off + width - 1))
        src = (' Production: `block_tx24::%s`.' % anchor) if anchor else ''
        o.append('  /-- %s (%s).%s -/\n' % (doc, rng, src))
        o.append('  %s : %s\n' % (field, LEAN_TYPE[kind]))
    o.append('\n')

    o.append('''/-- **THE PUBLIC ROW** a `PubVals` denotes: block_tx24's layout, slot by slot. Everything
    at or above `BLOCK_NUM_PIS` is `0` -- the AIR reads no cell there, and a construction that answered
    something else would be describing a wider public input than production has. -/
def pubOf (V : PubVals) : Nat → Int := fun k =>\n''')
    first = True
    for field, kind, width, anchor, doc, off in rows:
        lead = '  ' + ('' if first else 'else ')
        first = False
        if width == 1:
            o.append('%sif k = %d then V.%s\n' % (lead, off, field))
        else:
            hi = off + width
            acc = 'lb V.%s' % field if kind == 'word' else 'V.%s' % field
            arg = 'k' if off == 0 else '(k - %d)' % off
            o.append('%sif k < %d then %s %s\n' % (lead, hi, acc, arg))
    o.append('  else 0\n\n')

    o.append('-- ── one lemma per slot: where each public cell comes from ─────────────────────────────────\n\n')
    n = 0
    for field, kind, width, anchor, doc, off in rows:
        for i in range(width):
            k = off + i
            if kind == 'word':
                rhs = 'lb V.%s %d' % (field, i)
            elif kind == 'limbs':
                rhs = 'V.%s %d' % (field, i)
            else:
                rhs = 'V.%s' % field
            o.append('theorem pub_%d (V : PubVals) : pubOf V %d = %s := rfl\n' % (k, k, rhs))
            n += 1
    o.append('\n')
    o.append('/-- the public row is ZERO above production\'s input count, by the layout. -/\n')
    o.append('theorem pub_above (V : PubVals) (k : Nat) (h : Specie.Gen.AirColumns.BLOCK_NUM_PIS ≤ k) :\n')
    o.append('    pubOf V k = 0 := by\n')
    o.append('  unfold pubOf\n')
    o.append('  simp only [Specie.Gen.AirColumns.BLOCK_NUM_PIS] at h\n')
    o.append('  repeat rw [if_neg (by omega)]\n')
    o.append('\n')
    o.append('-- ── canonicity: every public cell is a field element ─────────────────────────────────────\n\n')
    o.append('/-- **the block\'s public values are canonical**, one condition per named input. The trace\n')
    o.append('    wants `∀ i, 0 ≤ pub_ i < p`; this is that condition pushed back onto the values, where it\n')
    o.append('    is checkable field by field against the block rather than slot by slot. -/\n')
    o.append('structure PubCanon (V : PubVals) : Prop where\n')
    for field, kind, width, anchor, doc, off in rows:
        if kind == 'scalar':
            o.append('  %s : 0 ≤ V.%s ∧ V.%s < 2130706433\n' % (field, field, field))
        elif kind == 'word':
            o.append('  %s : ∀ i, 0 ≤ lb V.%s i ∧ lb V.%s i < 2130706433\n' % (field, field, field))
        else:
            o.append('  %s : ∀ i, 0 ≤ V.%s i ∧ V.%s i < 2130706433\n' % (field, field, field))
    o.append('\n')
    o.append('/-- the `∀ i` form, by the layout. Above `BLOCK_NUM_PIS` the row is `0`, which is canonical. -/\n')
    o.append('theorem canon_of (V : PubVals) (C : PubCanon V) (i : Nat) :\n')
    o.append('    0 ≤ pubOf V i ∧ pubOf V i < 2130706433 := by\n')
    o.append('  unfold pubOf\n')
    for j, (field, kind, width, anchor, doc, off) in enumerate(rows):
        hv = 'h%d' % j
        if width == 1:
            o.append('  by_cases %s : i = %d\n' % (hv, off))
            o.append('  · rw [if_pos %s]; exact C.%s\n' % (hv, field))
            o.append('  rw [if_neg %s]\n' % hv)
        else:
            arg = 'i' if off == 0 else '(i - %d)' % off
            o.append('  by_cases %s : i < %d\n' % (hv, off + width))
            o.append('  · rw [if_pos %s]; exact C.%s %s\n' % (hv, field, arg))
            o.append('  rw [if_neg %s]\n' % hv)
    o.append('  exact ⟨le_refl 0, by norm_num⟩\n\n')
    o.append(LAYER2)
    o.append('end Specie.Gen.PubOfBlock\n')
    text = ''.join(o)

    if '--check' in sys.argv:
        cur = open(OUT).read() if os.path.exists(OUT) else None
        if cur != text:
            print('STALE: formal/Specie/Gen/PubOfBlock.lean differs from gen_pub_of_block.py output')
            sys.exit(1)
        print('Gen/PubOfBlock.lean is fresh (%d slot lemmas)' % n)
        return
    open(OUT, 'w').write(text)
    print('wrote formal/Specie/Gen/PubOfBlock.lean: %d fields, %d slot lemmas, %d slots; '
          'layout checked against the golden and %d welded field(s)'
          % (len(rows), n, g['BLOCK_NUM_PIS'], len(checked)))


main()
