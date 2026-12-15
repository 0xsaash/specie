#!/usr/bin/env python3
"""Emit formal/drivers/BuilderGateCheck.lean: every owed gate evaluated on the spend fixture's trace.

Usage: gen_builder_gate_check.py [lane]

The free assignment is the Rust builder's own cells (`prover/validity/tests/builder_trace_dump.rs`)
and every builder-defined column is `Specie.Machines.ColBuilder.col`. A gate that is nonzero
there is one the construction violates on real data, so the residual bundle could not hold
of it and the
theorem would be vacuous for such blocks. Some violations come from the fixture not being an
economically valid block; `builder_gate_check.expected` pins the whole violated set. Run via
`ci/lean/builder_gate_check.sh`. With `lane`, emit formal/drivers/BuilderLaneCheck.lean instead,
covering every MsgLane gate.
"""
import os, re, sys
ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "ci/lean"))
import owed_classify as M  # noqa: E402
per, al = M.owed_by_field(), M.aliases()
names = sorted({al.get(g, g) for v in per.values() for g in v})
names = [n for n in names if re.match(r"^Specie\.Extracted\.[A-Za-z0-9_]+\.o?gc\d+$", n)]
LANE = len(sys.argv) > 1 and sys.argv[1] == "lane"
if LANE:
    names = sorted(n for n in M.gate_bodies() if re.match(r"^Specie\.Extracted\.MsgLane\.ogc\d+$", n))
driver = "BuilderLaneCheck" if LANE else "BuilderGateCheck"
gate_set = "message-lane" if LANE else "owed"
gl = "[" + ",\n  ".join('("%s", %s)' % (n if LANE else n.removeprefix("Specie.Extracted."), n) for n in names) + "]"
src = '''import Specie.Machines.GateLedger
import Specie.Machines.LayoutJoint

/-!
Evaluates every %s AIR gate on every trace row and reports nonzero residues.
The default uses the Lean column builder. Pass `rust` to read the Rust builder's cells directly.
Run from formal/ with `lake env lean --run drivers/%s.lean <trace file> [rust]`.
-/

open Specie.Trace Specie.Machines.ColBuilder

def P : Int := 2130706433

def owedGates : List (String × Gate) := %s

def parseRow (l : String) : Array Int :=
  (l.splitOn " ").toArray.filterMap fun s => if s.isEmpty then none else some s.toInt!

def main (args : List String) : IO UInt32 := do
  let ls := (← IO.FS.lines (args.headD "/tmp/builder_trace.txt")).toList
  let hdr := (ls.headD "").splitOn " "
  let T := hdr[0]!.toNat!
  let pis := parseRow (ls.getD 1 "")
  let tr : Array (Array Int) := (ls.drop 2).toArray.map parseRow
  let fr : Nat -> Specie.Trace.Row := fun r c => ((tr.getD r #[]).getD c 0)
  let segs := hdr[3]!.toNat!
  let hh := hdr[4]!.toNat!
  let pp : Nat -> Specie.Trace.Row := fun r k => Specie.Machines.LayoutJoint.ppAll segs hh 0 r k
  let pub : Specie.Trace.Row := fun k => pis.getD k 0
  let useRust := args.getD 1 "" == "rust"
  let tm : Nat -> Specie.Trace.Row := fun r c => if useRust then fr r c else col c fr pp pub r
  let out <- IO.getStdout
  let mut nbad := 0
  for (name, g) in owedGates do
    let mut bad : Nat := 0
    for r in List.range T do
      let v := g (tm r) (tm ((r + 1) %% T)) (pp r) (pp ((r + 1) %% T)) pub (first r) (last T r) (trans T r)
      if v %% P != 0 then bad := bad + 1
    if "__PROGRESS__" == "1" then
      IO.println s!"done {name}: {bad}"; out.flush
    if bad > 0 then
      nbad := nbad + 1
      IO.println s!"VIOLATED {name}: {bad} of {T} rows"; out.flush
  IO.println s!"gates violated: {nbad} of {owedGates.length}"
  return 0
''' % (gate_set, driver, gl)
src = src.replace('"__PROGRESS__" == "1"', 'true' if LANE else 'false')
open(os.path.join(ROOT, f"formal/drivers/{driver}.lean"), "w").write(src.replace("%%", "%"))
print("wrote", driver, len(names), "gates")
