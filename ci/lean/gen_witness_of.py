#!/usr/bin/env python3
"""Generator for formal/Specie/Machines/WitnessOf.lean: the free assignment the builder reads,
computed end to end.
`frOf w wired` composes two halves:
  * a perm block's 215 columns come from `Specie.Machines.PermComplete.cellsOf` of that row's
    wired input (`Specie.Machines.WitnessPerm.frOfPerm`), deriving all 228 output columns read;
  * the block's own 135 witness columns come from the named `Wit` record
    (`Specie.Machines.WitnessInput.frOfWit`).
Together these are all 363 columns the builder reads and does not define.
The composition is sound only because the 135 witness columns are disjoint from the 215-column
ranges of all 19 perm blocks: `frOfPerm` overrides a whole block, so a witness column inside one
would be silently lost. The generator checks this and refuses to emit otherwise.
The `Wit` fields are still whatever a prover supplies; decoding a block into a `Wit` is separate.
"""
import collections
import importlib.util
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/WitnessOf.lean")
WIDTH = 215

spec = importlib.util.spec_from_file_location("gcb", os.path.join(ROOT, "ci/lean/gen_col_builder.py"))
gcb = importlib.util.module_from_spec(spec)
sys.modules["gcb"] = gcb
spec.loader.exec_module(gcb)

cb = open(os.path.join(D, "Machines/ColBuilder.lean")).read()
defined = set(int(x) for x in re.findall(r"^def c(\d+) \(free pp", cb, re.M))
read = set()
for m in re.finditer(r"^def c\d+ \(free pp : Nat → Row\) \(pub : Row\)(.*?)(?=^def |^theorem |\Z)",
                     cb, re.M | re.S):
    for k in re.findall(r"free (?:\([^()]*\)|[^\s()]+) (\d+)", m.group(1)):
        read.add(int(k))
read |= set(gcb.WITNESS_OWNED)
free_read = sorted(read - defined)

pb = gcb.perm_bases()
PERM_OUT = gcb.PERM_OUT
bases = sorted(set(pb.values()))


def out_window(c):
    return any(b <= c < b + WIDTH and PERM_OUT <= c - b < PERM_OUT + 12 for b in bases)


def in_block(c):
    return any(b <= c < b + WIDTH for b in bases)


wit = [c for c in free_read if not in_block(c)]
clash = [c for c in sorted(set(gcb.WITNESS_OWNED)) if in_block(c)]
assert not clash, ("witness-owned column(s) %s lie inside a perm block's %d-column range; `frOfPerm` would "
                   "override them and `frOf` would not agree with the `Wit` record there"
                   % (clash[:8], WIDTH))

sym = gcb.column_symbols()
blocks = collections.OrderedDict()
for c in wit:
    s = sym[c]
    base = re.sub(r"_\d+$", "", s)
    mm = re.search(r"_(\d+)$", s)
    blocks.setdefault(base[2:] if base.startswith("c_") else base, []).append(
        (int(mm.group(1)) if mm else 0, c))
for b in blocks:
    blocks[b].sort()

o = []
for line in __doc__.strip().splitlines():
    o.append(("-- " + line if line.strip() else "--") + "\n")
o.append("import Specie.Machines.WitnessPerm\nimport Specie.Machines.WitnessInput\n\n")
o.append("set_option linter.unusedVariables false\n")
o.append("set_option maxHeartbeats 8000000\n")
o.append("set_option maxRecDepth 200000\n\n")
o.append("namespace Specie.Machines.WitnessOf\n\n")
o.append("open Specie.Machines.WitnessPerm Specie.Machines.WitnessInput Specie.Machines.PermWiring\n\n")

o.append("/-- **THE FREE ASSIGNMENT, COMPUTED.** %d perm-output columns from `PermComplete`, %d witness\n"
         "    columns from the named record. Every column the builder reads. -/\n"
         % (len(free_read) - len(wit), len(wit)))
o.append("def frOf (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) :\n"
         "    Nat → Specie.Machines.ColBuilder.Row :=\n"
         "  frOfPerm wired (frOfWit w)\n\n")

o.append("/-- it carries every perm block -- the whole point of the perm half. -/\n")
o.append("theorem frOf_carries (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) :\n"
         "    ∀ off ∈ permBases, PermCarried (frOf w wired) off (wired off) :=\n"
         "  carried_all wired (frOfWit w)\n\n")

o.append("/-- and the %d carried blocks are canonical, with nothing assumed. -/\n" % len(bases))
o.append("theorem frOf_canonical (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) :\n"
         "    ∀ off ∈ permBases, ∀ r d, d < %d →\n"
         "      0 ≤ frOf w wired r (off + d) ∧ frOf w wired r (off + d) < 2130706433 :=\n"
         "  carrier_canonical wired (frOfWit w)\n\n" % WIDTH)

o.append("/-- one lemma per witness column: `frOf` agrees with the record there, the perm half having\n"
         "    passed it over. -/\n")
for b, cs in blocks.items():
    for off, c in cs:
        rhs = "w.%s r %d" % (b, off) if len(cs) > 1 else "w.%s r" % b
        o.append("theorem at_%d (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :\n"
                 "    frOf w wired r %d = %s := rfl\n\n" % (c, c, rhs))

o.append("end Specie.Machines.WitnessOf\n")

text = "".join(o)
open(OUT, "w").write(text)
print("wrote %s: %d columns computed (%d perm-derived, %d named witness over %d blocks) (%d lines)"
      % (OUT, len(free_read), len(free_read) - len(wit), len(wit), len(blocks), text.count("\n")))
