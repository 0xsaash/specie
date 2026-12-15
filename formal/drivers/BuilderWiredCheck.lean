import Specie.Machines.PermWired
import Specie.Machines.ColBuilder
import Specie.Machines.LayoutJoint

/-!
Checks the Poseidon2 permutation wiring against a real trace from the Rust trace builder.
For every permutation block and every trace row, the block's input state is read through the
linear forms of `PermWired` over the builder's own cells (and the `ColBuilder` columns they reach).
That state must reproduce the block's first-round cells and its output lanes in the trace.
Run from formal/ with `lake env lean --run drivers/BuilderWiredCheck.lean <trace>`.
The trace file holds a header line, a public-inputs row, then one line of cells per row.
-/

open Specie.Poseidon2

def P : Int := 2130706433

def toArr (s : St) : Array K := Array.ofFn (fun i : Fin 24 => s i.val)
@[noinline] def ofArr (v : Array K) : St := fun i => v.getD i 0
def begA (x : St) : Nat → Array K
  | 0 => toArr (extLin x)
  | k + 1 => toArr (fullRound (begC k) (ofArr (begA x k)))
def partA (x : St) : Nat → Array K
  | 0 => begA x 4
  | k + 1 => toArr (partRound (partC k) (ofArr (partA x k)))
def endA (x : St) : Nat → Array K
  | 0 => partA x 23
  | k + 1 => toArr (fullRound (endC k) (ofArr (endA x k)))
def permArr (x : St) : Array K := endA x 4

def wiredBlocks : List (Nat × ((Nat → Specie.Machines.PermWired.Row) → (Nat → Specie.Machines.PermWired.Row) → Specie.Machines.PermWired.Row → Nat → St)) :=
  [(72, Specie.Machines.PermWired.wired_72),
  (287, Specie.Machines.PermWired.wired_287),
  (576, Specie.Machines.PermWired.wired_576),
  (791, Specie.Machines.PermWired.wired_791),
  (1078, Specie.Machines.PermWired.wired_1078),
  (1305, Specie.Machines.PermWired.wired_1305),
  (1544, Specie.Machines.PermWired.wired_1544),
  (1774, Specie.Machines.PermWired.wired_1774),
  (2001, Specie.Machines.PermWired.wired_2001),
  (2228, Specie.Machines.PermWired.wired_2228),
  (2443, Specie.Machines.PermWired.wired_2443),
  (2672, Specie.Machines.PermWired.wired_2672),
  (3001, Specie.Machines.PermWired.wired_3001),
  (3216, Specie.Machines.PermWired.wired_3216),
  (3459, Specie.Machines.PermWired.wired_3459),
  (3733, Specie.Machines.PermWired.wired_3733),
  (4158, Specie.Machines.PermWired.wired_4158),
  (4393, Specie.Machines.PermWired.wired_4393),
  (4609, Specie.Machines.PermWired.wired_4609),
  (5551, Specie.Machines.PermWired.wired_5551),
  (6215, Specie.Machines.PermWired.wired_6215),
  (6430, Specie.Machines.PermWired.wired_6430),
  (6645, Specie.Machines.PermWired.wired_6645),
  (6891, Specie.Machines.PermWired.wired_6891),
  (7118, Specie.Machines.PermWired.wired_7118),
  (7348, Specie.Machines.PermWired.wired_7348),
  (7575, Specie.Machines.PermWired.wired_7575),
  (7790, Specie.Machines.PermWired.wired_7790),
  (8061, Specie.Machines.PermWired.wired_8061),
  (8276, Specie.Machines.PermWired.wired_8276),
  (8503, Specie.Machines.PermWired.wired_8503)]

def parseRow (l : String) : Array Int :=
  (l.splitOn " ").toArray.filterMap fun s => if s.isEmpty then none else some s.toInt!

def main (args : List String) : IO UInt32 := do
  let ls := (← IO.FS.lines (args.headD "/tmp/builder_trace.txt")).toList
  let hdr := (ls.headD "").splitOn " "
  let T := hdr[0]!.toNat!
  let W := hdr[1]!.toNat!
  let pis := parseRow (ls.getD 1 "")
  let tr : Array (Array Int) := (ls.drop 2).toArray.map parseRow
  let segs := hdr[3]!.toNat!
  let hh := hdr[4]!.toNat!
  let fr : Nat -> Specie.Machines.ColBuilder.Row := fun r c => ((tr.getD r #[]).getD c 0)
  let pp : Nat -> Specie.Machines.ColBuilder.Row := fun r k => Specie.Machines.LayoutJoint.ppAll segs hh 0 r k
  let pub : Specie.Machines.ColBuilder.Row := fun k => pis.getD k 0
  let out <- IO.getStdout
  let mut bad := 0
  let mut checked := 0
  for (b, wf) in wiredBlocks do
    if b + 215 > W then continue
    let mut inBad := 0
    let mut outBad := 0
    for r in List.range T do
      let x := wf fr pp pub r
      let beg := begA x 1
      let o := permArr x
      for i in List.range 24 do
        if ((beg.getD i 0).val : Int) != fr r (b + i) then inBad := inBad + 1
      for i in List.range 12 do
        if ((o.getD i 0).val : Int) != fr r (b + 191 + i) then outBad := outBad + 1
      checked := checked + 1
    if inBad + outBad > 0 then
      bad := bad + 1
      IO.println s!"BLOCK {b}: {inBad} first-round cells and {outBad} output limbs differ"; out.flush
    else
      IO.println s!"block {b}: ok"; out.flush
  IO.println s!"perm wiring check: {checked} block-rows, {bad} blocks differ"
  return 0
