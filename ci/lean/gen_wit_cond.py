#!/usr/bin/env python3
"""Generator for formal/Specie/Machines/WitnessCond.lean: the construction's conditions over the
named witness record.
With `fr := Specie.Machines.WitnessOf.frOf w wired`, the conditions `completeness_of_free` carries
become facts about 33 named blocks, and most hold by construction because `frOf` returns 0 at every
column the builder does not read, and 0 is 0/1.
All 65 columns of `freeBitCols` are read, so each becomes one named condition. Of the 249 `bitCols`
only 12 are read; the other 237 hold by construction. None of the three booleanity sets touches a
perm block, since inside one `frOf` is a Poseidon2 cell that need not be 0/1.
Only conditions that are direct facts about `fr` are reduced; `hb`, stated over `col c fr pp pub r`,
needs the builder's 495-leaf dispatch and is left as is.
"""
import collections
import importlib.util
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/WitnessCond.lean")
WIDTH = 215
ISACT, DEL, INS, MAT, SLOCKW, SRELW, SREGW = 2953, 2954, 2955, 2969, 4374, 4375, 4376

spec = importlib.util.spec_from_file_location("gcb", os.path.join(ROOT, "ci/lean/gen_col_builder.py"))
gcb = importlib.util.module_from_spec(spec)
sys.modules["gcb"] = gcb
spec.loader.exec_module(gcb)

cb = open(os.path.join(D, "Machines/ColBuilder.lean")).read()
wit = gcb.witness_columns(cb)


def lst(name, src):
    m = re.search(r"^def %s : List Nat := \[(.*?)\]$" % name, src, re.M | re.S)
    return [int(x) for x in m.group(1).split(",") if x.strip()] if m else []


freebits = lst("freeBitCols", cb)
assert freebits, "freeBitCols"
for c in freebits:
    assert c in wit, ("freeBitCols column %d is not a named witness column -- `free01` could not be "
                      "restated over the record" % c)
for c in (ISACT, DEL, INS, MAT, SLOCKW, SRELW, SREGW):
    assert c in wit, "op-class column %d is not a named witness column" % c

sym = gcb.column_symbols()


def field(c):
    s = sym[c]
    base = re.sub(r"_\d+$", "", s)
    mm = re.search(r"_(\d+)$", s)
    b = base[2:] if base.startswith("c_") else base
    n = sum(1 for x in wit if re.sub(r"_\d+$", "", sym[x]) == base)
    return ("w.%s r %d" % (b, int(mm.group(1)) if mm else 0)) if n > 1 else "w.%s r" % b


o = []
for line in __doc__.strip().splitlines():
    o.append(("-- " + line if line.strip() else "--") + "\n")
o.append("import Specie.Machines.WitnessOf\n")
o.append("set_option linter.unusedVariables false\n")
o.append("set_option maxHeartbeats 8000000\n")
o.append("set_option maxRecDepth 200000\n\n")
o.append("namespace Specie.Machines.WitnessCond\n\n")
o.append("open Specie.Machines.WitnessInput Specie.Machines.WitnessOf\n\n")

o.append("/-- the %d named values the AIR's booleanity gates constrain -/\n" % len(freebits))
o.append("structure Bits (w : Wit) : Prop where\n")
for c in freebits:
    o.append("  b%d : ∀ r, %s = 0 ∨ %s = 1\n" % (c, field(c), field(c)))
o.append("\n")

o.append("/-- the two op-class facts, over the named record -/\n")
o.append("structure OpFacts (w : Wit) : Prop where\n")
o.append("  partition : ∀ r, %s + %s + %s + %s + %s = %s\n"
         % (field(DEL), field(INS), field(SLOCKW), field(SREGW), field(MAT), field(ISACT)))
o.append("  rel_ins : ∀ r, %s * (1 - %s) = 0\n\n" % (field(SRELW), field(INS)))

o.append("/-- **`Env.free01` FROM THE NAMED RECORD.** -/\n")
o.append("theorem free01_of (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (hb : Bits w) :\n"
         "    ∀ r d, d ∈ Specie.Machines.ColBuilder.freeBitCols →\n"
         "      frOf w wired r d = 0 ∨ frOf w wired r d = 1 := by\n")
o.append("  intro r d hd\n")
o.append("  simp only [Specie.Machines.ColBuilder.freeBitCols, List.mem_cons, List.not_mem_nil,\n"
         "             or_false] at hd\n")
o.append("  rcases hd with %s\n" % "|".join(["rfl"] * len(freebits)))
for c in freebits:
    o.append("  · exact hb.b%d r\n" % c)
o.append("\n")

o.append("/-- **`hpart` AND `hrel` FROM THE NAMED RECORD.** -/\n")
o.append("theorem hpart_of (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (h : OpFacts w) :\n"
         "    ∀ r, frOf w wired r %d + frOf w wired r %d + frOf w wired r %d\n"
         "      + frOf w wired r %d + frOf w wired r %d = frOf w wired r %d :=\n"
         "  h.partition\n\n" % (DEL, INS, SLOCKW, SREGW, MAT, ISACT))
o.append("theorem hrel_of (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (h : OpFacts w) :\n"
         "    ∀ r, frOf w wired r %d * (1 - frOf w wired r %d) = 0 :=\n"
         "  h.rel_ins\n\n" % (SRELW, INS))
o.append("end Specie.Machines.WitnessCond\n")

text = "".join(o)
open(OUT, "w").write(text)
print("wrote %s: %d named bit conditions, op facts over 7 fields (%d lines)"
      % (OUT, len(freebits), text.count("\n")))
