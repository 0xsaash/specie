#!/usr/bin/env python3
"""Emit formal/Specie/Machines/BoolsOf.lean: `Owed.bools` normalised out of gate form.

`Owed.bools` asks `SatModP t (bgate c)` for every column of `Specie.Machines.LiftCore.boolColsList`.
This module discharges it immediately from booleanity of those trace cells, with no dispatch or
case split.

This is the modest reduction: the condition is about the trace's cells, not about the free
assignment a prover chooses, so it turns a gate obligation into a booleanity obligation without
pushing it onto the input. A stronger form onto the free assignment (as `BitsOf` does for `bitCols`)
splits `c` over all columns, which is quadratic and far too slow to check on the build path.
"""
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/BoolsOf.lean")
P = 2130706433


def main():
    """Generate BoolsOf.lean from the column list in Gen/LiftBoolCols.lean."""
    lb = open(os.path.join(D, "Gen/LiftBoolCols.lean")).read()
    m = re.search(r"def boolColsList : List Nat := \[(.*?)\]", lb, re.S)
    assert m, "boolColsList"
    cols = [int(x) for x in m.group(1).split(",") if x.strip()]
    assert len(cols) > 1000, "parsed only %d booleanity columns" % len(cols)

    o = []
    for line in __doc__.strip().splitlines():
        o.append(("-- " + line if line.strip() else "--") + "\n")
    o.append("import Specie.Machines.ColBuilder\n")
    o.append("import Specie.Machines.KoalaLift\n")
    o.append("import Specie.Machines.LiftCore\n")
    o.append("import Specie.Gen.LiftBoolCols\n")
    o.append("import Specie.Machines.ConstructProbe\n\n")
    o.append("set_option linter.unusedVariables false\n")
    o.append("set_option maxHeartbeats 1000000\n\n")
    o.append("namespace Specie.Machines.BoolsOf\n\n")
    o.append("open Specie.Trace Specie.Machines.LiftCore Specie.Lift Specie.Machines.ConstructProbe\n\n")
    o.append("/-- a cell that is 0 or 1 satisfies its booleanity gate -/\n")
    o.append("theorem bgate_of_bool {x : Int} (h : x = 0 ∨ x = 1) : x * (x - 1) %% %d = 0 := by\n"
             "  rcases h with h | h <;> rw [h] <;> simp\n\n" % P)
    o.append("/-- **`Owed.bools` FROM BOOLEANITY OF THE %d COLUMNS IT CONSTRAINS.** -/\n" % len(cols))
    o.append("theorem bools_of_bool (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row)\n"
             "    (pub : Specie.Machines.ColBuilder.Row)\n"
             "    (hb : ∀ c, c ∈ boolColsList → ∀ r,\n"
             "      Specie.Machines.ColBuilder.col c fr pp pub r = 0 ∨\n"
             "      Specie.Machines.ColBuilder.col c fr pp pub r = 1) :\n"
             "    ∀ c, c ∈ boolColsList → SatModP (traceOfFree T fr pp pub) (bgate c) := by\n"
             "  intro c hc r _\n"
             "  simp only [bgate]\n"
             "  exact bgate_of_bool (hb c hc r)\n")
    o.append("\nend Specie.Machines.BoolsOf\n")

    text = "".join(o).replace("%%", "%")
    open(OUT, "w").write(text)
    print("wrote %s: %d booleanity columns, discharged from cell booleanity (%d lines)"
          % (OUT, len(cols), text.count("\n")))


if __name__ == "__main__":
    main()
