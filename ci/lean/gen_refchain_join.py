#!/usr/bin/env python3
"""Generate formal/instances/RefChainJoin.lean from the signature of chained_to_tip.
The tip-join theorem is instantiated against the hypotheses of chained_to_tip in
RefChainUniform.lean. The hypothesis block is sliced out of that file and the binder names are
parsed from the same slice, so the forwarded application cannot disagree with the signature.
Retyping about 50 hypotheses by hand risks a binder whose type differs subtly yet still elaborates.
The generator also asserts that its own introduced names do not shadow any parsed binder.
Environment overrides: RefChainJOIN_SRC, _OUT, _EXIT, _HDR, _TIP. Usage: gen_refchain_join.py
"""
import os, re, pathlib, sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
SRC = pathlib.Path(os.environ.get("RefChainJOIN_SRC", ROOT / 'formal/instances/RefChainUniform.lean'))
src = SRC.read_text().split('\n')

start = next(i for i, l in enumerate(src) if l.startswith('theorem chained_to_tip'))
end = next(i for i in range(start, len(src)) if src[i].rstrip().endswith(') :'))
sig = src[start:end + 1]

ns = next(i for i, l in enumerate(src) if l.startswith('namespace Specie.RefChain'))
prologue = [src[ns]]
for l in src[ns + 1:]:
    if l.startswith('open '):
        prologue.append(l)
    elif l.strip() == '':
        continue
    else:
        break
assert len(prologue) >= 2, prologue
assert sig[0].startswith('theorem chained_to_tip (Tgt : Nat)'), sig[0]
assert sig[-1].rstrip().endswith(') :'), sig[-1]

hyps = sig[1:-1] + [sig[-1].rstrip()[:-1].rstrip()]
hyps = ['    (Tgt : Nat)'] + hyps

names = []
for line in hyps:
    stripped = line.strip()
    if stripped.startswith('--'):
        continue
    for m in re.finditer(r'\(([A-Za-z_][A-Za-z0-9_\']*(?:\s+[A-Za-z_][A-Za-z0-9_\']*)*)\s*:', line):
        names.extend(m.group(1).split())
assert names[0] == 'Tgt' and names[1] == 'ReleaseAccepted', names[:3]
assert len(names) >= 40, f"only {len(names)} binders parsed — the slice or the binder regex is wrong"
assert all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", n) for n in names), names

INTRODUCED = {'V', 'cfg', 'tip', 'agg', 'haggAccepted', 'M'}
clash = INTRODUCED & set(names)
assert not clash, (
    f"the names this generator introduces collide with chained_to_tip's binders: {sorted(clash)}. "
    f"A later binder SHADOWS an earlier one, so the forwarded application would pass the wrong argument "
    f"— loudly if the types differ, silently if they do not.")

NS_NAME = prologue[0].split()[1]
assert NS_NAME.startswith('Specie.'), NS_NAME

EXIT = os.environ.get('RefChainJOIN_EXIT', '130')
HDR = os.environ.get('RefChainJOIN_HDR', f'Specie.RefChainChain.hdrOf {EXIT}')
TIP = os.environ.get('RefChainJOIN_TIP', 'Specie.RefChainTip')
ST2 = (f'({TIP}.tipStateNextOf o1.slot o2.slot ms\n'
       '          (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc)')
OSN = f'(accGroups {EXIT})'
HH = '(Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)'

out = f'''-- the tip JOIN, at the real chain. `Specie.Block.AggTipJoin.tip_joined_of_accepted` instantiated against
-- `chained_to_tip`'s OWN terms — the {int(EXIT) + 1}-block native run this file set builds, not an abstract history.
--
-- WHY THIS FILE EXISTS SEPARATELY. `AggTipJoin` is generic over `Chained`'s parameters, which is what lets
-- the corpus build check it. The INSTANTIATION needs `chained_to_tip`, which lives in the splice and not
-- in the library, so it cannot be stated there. Splitting it is not tidiness: the generic half is checked
-- by every corpus build in minutes, and only this half needs the tip lane.
--
-- THE SIGNATURE IS NOT HAND-RETYPED. It is sliced out of `{SRC.name}` by
-- `ci/lean/gen_refchain_join.py` and the forwarded argument list is parsed from that same slice, so the
-- application cannot disagree with the signature it forwards. A retyped binder whose type differs
-- subtly still elaborates, and the instantiation would then be about a neighbouring statement.
--
-- WHAT IS SUPPLIED HERE, beyond the run's own hypotheses: `Accepted` (the ABI's verdict on some aggregate)
-- and `TipMatch` (the tip join at the exit, against THESE terms). Neither is derived. What the run buys is conjunct
-- 4 — the exit header's committed state root — and nothing else; `AggTipJoin`'s header says which conjunct
-- each hypothesis earns.

{chr(10).join(prologue)}

-- the join's own scope, on top of the prologue sliced above
open Specie.Block.BlockComposition Specie.Machines.BridgeModel
open Specie.Protocol.ChainHistory Specie.Protocol.SupplyBlock
open Specie.Block.AggInterface Specie.Block.AggFullHistory Specie.Block.AggTipJoin

/-- **THE JOIN AT HEIGHT {EXIT}.** From the {int(EXIT) + 1}-block run's own hypotheses, external acceptance of an
    aggregate, and the exit identification: that aggregate's tip public inputs are about THIS run's exit.

    The exit terms are the run's, not restatements: `hdrOf {EXIT}`, the tip's `tipStateNextOf` state, and
    `accGroups {EXIT}`. `bs ≠ []` is discharged by `simp` — the recorded list is a concrete append ending in
    the tip block. -/
theorem tip_join_at_{EXIT} {{V : ProofSystem}} {{cfg : Config}}
    {{tip : TipValues}} {{agg : V.Proof}}
{chr(10).join(hyps)}
    (haggAccepted : Accepted V cfg tip agg)
    (M : TipMatch V {HH} tip agg ({HDR})
          {ST2} {OSN}) :
    TipJoined V {HH} agg ({HDR})
      {ST2} {OSN} :=
  tip_joined_of_accepted haggAccepted M
    (chained_to_tip {' '.join(names)})
    (by simp)

end {NS_NAME}
'''
OUT = pathlib.Path(os.environ.get("RefChainJOIN_OUT", ROOT / 'formal/instances/RefChainJoin.lean'))
OUT.write_text(out)
print(f"wrote {OUT}")
print(f"  signature sliced from {SRC.name} lines {start+1}..{end+1}")
print(f"  {len([l for l in hyps if not l.strip().startswith('--')])} binder line(s), {len(names)} forwarded argument(s)")
print(f"  first/last forwarded: {names[0]} … {names[-1]}")

