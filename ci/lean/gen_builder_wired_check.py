#!/usr/bin/env python3
"""Emit formal/drivers/BuilderWiredCheck.lean: the perm wiring checked against a real trace.

For every perm block that `PermWired` lists (31 blocks, of which the 20 inside the block AIR's
width are checked) and every row, the block's input state is read through `PermWired`'s linear
forms over the Rust builder's cells (and the `ColBuilder` columns they reach). It must reproduce
the block's first-round cells and its twelve output limbs in the Rust trace. A mismatch means a
wiring form differs from the AIR's, so no honest `wired` can be defined from it.
Run `ci/lean/builder_wired_check.sh`; `SPECIE_ROOT` overrides the repository root.
"""
import os, re
ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
pw = open(os.path.join(ROOT, "formal/Specie/Machines/PermWired.lean"), encoding="utf-8").read()
bases = [int(b) for b in re.findall(r"^def wired_(\d+) ", pw, re.M)]
lst = ",\n  ".join("(%d, Specie.Machines.PermWired.wired_%d)" % (b, b) for b in bases)
tpl = open(os.path.join(ROOT, "ci/lean/builder_wired_check.lean.in"), encoding="utf-8").read()
open(os.path.join(ROOT, "formal/drivers/BuilderWiredCheck.lean"), "w").write(tpl.replace("@BLOCKS@", lst))
print("wrote formal/drivers/BuilderWiredCheck.lean:", len(bases), "perm blocks")
