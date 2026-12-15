#!/usr/bin/env python3
"""Generator for formal/Specie/Machines/WitnessInput.lean: the decoder's input surface, named.

`WitnessPerm` derives 228 of the 363 columns the builder reads but does not define. The other 135
are the block's own witness. This file names them by block: one field per block, a lane carrying
`row -> offset -> value` and a single carrying `row -> value`, instead of anonymous positions in an
opaque `wit : Nat -> Row`. `frOfWitness` places them, and one `rfl` lemma per column states where
each landed, giving a decoder a typed target and one checkable obligation per block.
Blocks and offsets come from the same symbol table the builder uses for its input-surface census
(`column_symbols()` over `ci/lean/column_symbol_files.tsv`), so the two agree on block widths.
"""
import collections
import importlib.util
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/WitnessInput.lean")
WIDTH = 215

spec = importlib.util.spec_from_file_location("gcb", os.path.join(ROOT, "ci/lean/gen_col_builder.py"))
gcb = importlib.util.module_from_spec(spec)
sys.modules["gcb"] = gcb
spec.loader.exec_module(gcb)

cb = open(os.path.join(D, "Machines/ColBuilder.lean")).read()
wit = sorted(gcb.witness_columns(cb))
sym = gcb.column_symbols()
missing = [c for c in wit if c not in sym]
assert not missing, ("no symbol for witness column(s) %s -- the structure would have an unnamed field, "
                     "which defeats the point" % missing[:8])

blocks = collections.OrderedDict()
for c in wit:
    s = sym[c]
    base = re.sub(r"_\d+$", "", s)
    mm = re.search(r"_(\d+)$", s)
    off = int(mm.group(1)) if mm else 0
    blocks.setdefault(base[2:] if base.startswith("c_") else base, []).append((off, c))
for b in blocks:
    blocks[b].sort()

o = []
for line in __doc__.strip().splitlines():
    o.append(("-- " + line if line.strip() else "--") + "\n")
o.append("import Specie.Machines.ColBuilder\n\n")
o.append("set_option linter.unusedVariables false\n")
o.append("set_option maxHeartbeats 4000000\n")
o.append("set_option maxRecDepth 100000\n\n")
o.append("namespace Specie.Machines.WitnessInput\n\n")

o.append("/-- **THE DECODER'S INPUT SURFACE**: %d columns over %d blocks, which is everything the builder\n"
         "    reads and neither derives nor gets from a permutation. A prover supplies these; no\n"
         "    derivation can. -/\n" % (len(wit), len(blocks)))
o.append("structure Wit where\n")
for b, cs in blocks.items():
    if len(cs) > 1:
        o.append("  /-- %d columns, offsets 0..%d -/\n" % (len(cs), max(off for off, _ in cs)))
        o.append("  %s : Nat → Nat → Int\n" % b)
    else:
        o.append("  %s : Nat → Int\n" % b)
o.append("\n")

o.append("/-- where each witness column takes its value from. Everything else is zero: the builder reads\n"
         "    no other free column, so what this returns there cannot matter. -/\n")
o.append("def frOfWit (w : Wit) : Nat → Specie.Machines.ColBuilder.Row := fun r c =>\n")
for b, cs in blocks.items():
    for off, c in cs:
        if len(cs) > 1:
            o.append("  if c = %d then w.%s r %d else\n" % (c, b, off))
        else:
            o.append("  if c = %d then w.%s r else\n" % (c, b))
o.append("  0\n\n")

o.append("/-- one lemma per column: the value landed where the block says. -/\n")
for b, cs in blocks.items():
    for off, c in cs:
        rhs = "w.%s r %d" % (b, off) if len(cs) > 1 else "w.%s r" % b
        o.append("theorem at_%d (w : Wit) (r : Nat) : frOfWit w r %d = %s := by\n"
                 "  rfl\n\n" % (c, c, rhs))

o.append("end Specie.Machines.WitnessInput\n")

text = "".join(o)
open(OUT, "w").write(text)
print("wrote %s: %d witness columns over %d blocks (%d lines)"
      % (OUT, len(wit), len(blocks), text.count("\n")))
print("   blocks:", ", ".join("%s:%d" % (b, len(cs)) for b, cs in
                              sorted(blocks.items(), key=lambda kv: -len(kv[1]))[:10]))
