import Specie.Machines.GateLedger
import Specie.Machines.LayoutJoint

/-!
Evaluates every message-lane AIR gate on every trace row and reports nonzero residues.
The default uses the Lean column builder. Pass `rust` to read the Rust builder's cells directly.
Run from formal/ with `lake env lean --run drivers/BuilderLaneCheck.lean <trace file> [rust]`.
-/

open Specie.Trace Specie.Machines.ColBuilder

def P : Int := 2130706433

def owedGates : List (String × Gate) := [("Specie.Extracted.MsgLane.ogc0", Specie.Extracted.MsgLane.ogc0),
  ("Specie.Extracted.MsgLane.ogc1", Specie.Extracted.MsgLane.ogc1),
  ("Specie.Extracted.MsgLane.ogc10", Specie.Extracted.MsgLane.ogc10),
  ("Specie.Extracted.MsgLane.ogc100", Specie.Extracted.MsgLane.ogc100),
  ("Specie.Extracted.MsgLane.ogc101", Specie.Extracted.MsgLane.ogc101),
  ("Specie.Extracted.MsgLane.ogc102", Specie.Extracted.MsgLane.ogc102),
  ("Specie.Extracted.MsgLane.ogc103", Specie.Extracted.MsgLane.ogc103),
  ("Specie.Extracted.MsgLane.ogc104", Specie.Extracted.MsgLane.ogc104),
  ("Specie.Extracted.MsgLane.ogc105", Specie.Extracted.MsgLane.ogc105),
  ("Specie.Extracted.MsgLane.ogc106", Specie.Extracted.MsgLane.ogc106),
  ("Specie.Extracted.MsgLane.ogc107", Specie.Extracted.MsgLane.ogc107),
  ("Specie.Extracted.MsgLane.ogc108", Specie.Extracted.MsgLane.ogc108),
  ("Specie.Extracted.MsgLane.ogc109", Specie.Extracted.MsgLane.ogc109),
  ("Specie.Extracted.MsgLane.ogc11", Specie.Extracted.MsgLane.ogc11),
  ("Specie.Extracted.MsgLane.ogc110", Specie.Extracted.MsgLane.ogc110),
  ("Specie.Extracted.MsgLane.ogc111", Specie.Extracted.MsgLane.ogc111),
  ("Specie.Extracted.MsgLane.ogc112", Specie.Extracted.MsgLane.ogc112),
  ("Specie.Extracted.MsgLane.ogc113", Specie.Extracted.MsgLane.ogc113),
  ("Specie.Extracted.MsgLane.ogc114", Specie.Extracted.MsgLane.ogc114),
  ("Specie.Extracted.MsgLane.ogc115", Specie.Extracted.MsgLane.ogc115),
  ("Specie.Extracted.MsgLane.ogc116", Specie.Extracted.MsgLane.ogc116),
  ("Specie.Extracted.MsgLane.ogc117", Specie.Extracted.MsgLane.ogc117),
  ("Specie.Extracted.MsgLane.ogc118", Specie.Extracted.MsgLane.ogc118),
  ("Specie.Extracted.MsgLane.ogc119", Specie.Extracted.MsgLane.ogc119),
  ("Specie.Extracted.MsgLane.ogc12", Specie.Extracted.MsgLane.ogc12),
  ("Specie.Extracted.MsgLane.ogc120", Specie.Extracted.MsgLane.ogc120),
  ("Specie.Extracted.MsgLane.ogc121", Specie.Extracted.MsgLane.ogc121),
  ("Specie.Extracted.MsgLane.ogc122", Specie.Extracted.MsgLane.ogc122),
  ("Specie.Extracted.MsgLane.ogc123", Specie.Extracted.MsgLane.ogc123),
  ("Specie.Extracted.MsgLane.ogc124", Specie.Extracted.MsgLane.ogc124),
  ("Specie.Extracted.MsgLane.ogc125", Specie.Extracted.MsgLane.ogc125),
  ("Specie.Extracted.MsgLane.ogc126", Specie.Extracted.MsgLane.ogc126),
  ("Specie.Extracted.MsgLane.ogc127", Specie.Extracted.MsgLane.ogc127),
  ("Specie.Extracted.MsgLane.ogc128", Specie.Extracted.MsgLane.ogc128),
  ("Specie.Extracted.MsgLane.ogc129", Specie.Extracted.MsgLane.ogc129),
  ("Specie.Extracted.MsgLane.ogc13", Specie.Extracted.MsgLane.ogc13),
  ("Specie.Extracted.MsgLane.ogc130", Specie.Extracted.MsgLane.ogc130),
  ("Specie.Extracted.MsgLane.ogc131", Specie.Extracted.MsgLane.ogc131),
  ("Specie.Extracted.MsgLane.ogc132", Specie.Extracted.MsgLane.ogc132),
  ("Specie.Extracted.MsgLane.ogc133", Specie.Extracted.MsgLane.ogc133),
  ("Specie.Extracted.MsgLane.ogc134", Specie.Extracted.MsgLane.ogc134),
  ("Specie.Extracted.MsgLane.ogc135", Specie.Extracted.MsgLane.ogc135),
  ("Specie.Extracted.MsgLane.ogc136", Specie.Extracted.MsgLane.ogc136),
  ("Specie.Extracted.MsgLane.ogc137", Specie.Extracted.MsgLane.ogc137),
  ("Specie.Extracted.MsgLane.ogc138", Specie.Extracted.MsgLane.ogc138),
  ("Specie.Extracted.MsgLane.ogc14", Specie.Extracted.MsgLane.ogc14),
  ("Specie.Extracted.MsgLane.ogc15", Specie.Extracted.MsgLane.ogc15),
  ("Specie.Extracted.MsgLane.ogc16", Specie.Extracted.MsgLane.ogc16),
  ("Specie.Extracted.MsgLane.ogc17", Specie.Extracted.MsgLane.ogc17),
  ("Specie.Extracted.MsgLane.ogc18", Specie.Extracted.MsgLane.ogc18),
  ("Specie.Extracted.MsgLane.ogc19", Specie.Extracted.MsgLane.ogc19),
  ("Specie.Extracted.MsgLane.ogc2", Specie.Extracted.MsgLane.ogc2),
  ("Specie.Extracted.MsgLane.ogc20", Specie.Extracted.MsgLane.ogc20),
  ("Specie.Extracted.MsgLane.ogc21", Specie.Extracted.MsgLane.ogc21),
  ("Specie.Extracted.MsgLane.ogc22", Specie.Extracted.MsgLane.ogc22),
  ("Specie.Extracted.MsgLane.ogc23", Specie.Extracted.MsgLane.ogc23),
  ("Specie.Extracted.MsgLane.ogc24", Specie.Extracted.MsgLane.ogc24),
  ("Specie.Extracted.MsgLane.ogc25", Specie.Extracted.MsgLane.ogc25),
  ("Specie.Extracted.MsgLane.ogc26", Specie.Extracted.MsgLane.ogc26),
  ("Specie.Extracted.MsgLane.ogc27", Specie.Extracted.MsgLane.ogc27),
  ("Specie.Extracted.MsgLane.ogc28", Specie.Extracted.MsgLane.ogc28),
  ("Specie.Extracted.MsgLane.ogc29", Specie.Extracted.MsgLane.ogc29),
  ("Specie.Extracted.MsgLane.ogc3", Specie.Extracted.MsgLane.ogc3),
  ("Specie.Extracted.MsgLane.ogc30", Specie.Extracted.MsgLane.ogc30),
  ("Specie.Extracted.MsgLane.ogc31", Specie.Extracted.MsgLane.ogc31),
  ("Specie.Extracted.MsgLane.ogc32", Specie.Extracted.MsgLane.ogc32),
  ("Specie.Extracted.MsgLane.ogc33", Specie.Extracted.MsgLane.ogc33),
  ("Specie.Extracted.MsgLane.ogc34", Specie.Extracted.MsgLane.ogc34),
  ("Specie.Extracted.MsgLane.ogc35", Specie.Extracted.MsgLane.ogc35),
  ("Specie.Extracted.MsgLane.ogc36", Specie.Extracted.MsgLane.ogc36),
  ("Specie.Extracted.MsgLane.ogc37", Specie.Extracted.MsgLane.ogc37),
  ("Specie.Extracted.MsgLane.ogc38", Specie.Extracted.MsgLane.ogc38),
  ("Specie.Extracted.MsgLane.ogc39", Specie.Extracted.MsgLane.ogc39),
  ("Specie.Extracted.MsgLane.ogc4", Specie.Extracted.MsgLane.ogc4),
  ("Specie.Extracted.MsgLane.ogc40", Specie.Extracted.MsgLane.ogc40),
  ("Specie.Extracted.MsgLane.ogc41", Specie.Extracted.MsgLane.ogc41),
  ("Specie.Extracted.MsgLane.ogc42", Specie.Extracted.MsgLane.ogc42),
  ("Specie.Extracted.MsgLane.ogc43", Specie.Extracted.MsgLane.ogc43),
  ("Specie.Extracted.MsgLane.ogc44", Specie.Extracted.MsgLane.ogc44),
  ("Specie.Extracted.MsgLane.ogc45", Specie.Extracted.MsgLane.ogc45),
  ("Specie.Extracted.MsgLane.ogc46", Specie.Extracted.MsgLane.ogc46),
  ("Specie.Extracted.MsgLane.ogc47", Specie.Extracted.MsgLane.ogc47),
  ("Specie.Extracted.MsgLane.ogc48", Specie.Extracted.MsgLane.ogc48),
  ("Specie.Extracted.MsgLane.ogc49", Specie.Extracted.MsgLane.ogc49),
  ("Specie.Extracted.MsgLane.ogc5", Specie.Extracted.MsgLane.ogc5),
  ("Specie.Extracted.MsgLane.ogc50", Specie.Extracted.MsgLane.ogc50),
  ("Specie.Extracted.MsgLane.ogc51", Specie.Extracted.MsgLane.ogc51),
  ("Specie.Extracted.MsgLane.ogc52", Specie.Extracted.MsgLane.ogc52),
  ("Specie.Extracted.MsgLane.ogc53", Specie.Extracted.MsgLane.ogc53),
  ("Specie.Extracted.MsgLane.ogc54", Specie.Extracted.MsgLane.ogc54),
  ("Specie.Extracted.MsgLane.ogc55", Specie.Extracted.MsgLane.ogc55),
  ("Specie.Extracted.MsgLane.ogc56", Specie.Extracted.MsgLane.ogc56),
  ("Specie.Extracted.MsgLane.ogc57", Specie.Extracted.MsgLane.ogc57),
  ("Specie.Extracted.MsgLane.ogc58", Specie.Extracted.MsgLane.ogc58),
  ("Specie.Extracted.MsgLane.ogc59", Specie.Extracted.MsgLane.ogc59),
  ("Specie.Extracted.MsgLane.ogc6", Specie.Extracted.MsgLane.ogc6),
  ("Specie.Extracted.MsgLane.ogc60", Specie.Extracted.MsgLane.ogc60),
  ("Specie.Extracted.MsgLane.ogc61", Specie.Extracted.MsgLane.ogc61),
  ("Specie.Extracted.MsgLane.ogc62", Specie.Extracted.MsgLane.ogc62),
  ("Specie.Extracted.MsgLane.ogc63", Specie.Extracted.MsgLane.ogc63),
  ("Specie.Extracted.MsgLane.ogc64", Specie.Extracted.MsgLane.ogc64),
  ("Specie.Extracted.MsgLane.ogc65", Specie.Extracted.MsgLane.ogc65),
  ("Specie.Extracted.MsgLane.ogc66", Specie.Extracted.MsgLane.ogc66),
  ("Specie.Extracted.MsgLane.ogc67", Specie.Extracted.MsgLane.ogc67),
  ("Specie.Extracted.MsgLane.ogc68", Specie.Extracted.MsgLane.ogc68),
  ("Specie.Extracted.MsgLane.ogc69", Specie.Extracted.MsgLane.ogc69),
  ("Specie.Extracted.MsgLane.ogc7", Specie.Extracted.MsgLane.ogc7),
  ("Specie.Extracted.MsgLane.ogc70", Specie.Extracted.MsgLane.ogc70),
  ("Specie.Extracted.MsgLane.ogc71", Specie.Extracted.MsgLane.ogc71),
  ("Specie.Extracted.MsgLane.ogc72", Specie.Extracted.MsgLane.ogc72),
  ("Specie.Extracted.MsgLane.ogc73", Specie.Extracted.MsgLane.ogc73),
  ("Specie.Extracted.MsgLane.ogc74", Specie.Extracted.MsgLane.ogc74),
  ("Specie.Extracted.MsgLane.ogc75", Specie.Extracted.MsgLane.ogc75),
  ("Specie.Extracted.MsgLane.ogc76", Specie.Extracted.MsgLane.ogc76),
  ("Specie.Extracted.MsgLane.ogc77", Specie.Extracted.MsgLane.ogc77),
  ("Specie.Extracted.MsgLane.ogc78", Specie.Extracted.MsgLane.ogc78),
  ("Specie.Extracted.MsgLane.ogc79", Specie.Extracted.MsgLane.ogc79),
  ("Specie.Extracted.MsgLane.ogc8", Specie.Extracted.MsgLane.ogc8),
  ("Specie.Extracted.MsgLane.ogc80", Specie.Extracted.MsgLane.ogc80),
  ("Specie.Extracted.MsgLane.ogc81", Specie.Extracted.MsgLane.ogc81),
  ("Specie.Extracted.MsgLane.ogc82", Specie.Extracted.MsgLane.ogc82),
  ("Specie.Extracted.MsgLane.ogc83", Specie.Extracted.MsgLane.ogc83),
  ("Specie.Extracted.MsgLane.ogc84", Specie.Extracted.MsgLane.ogc84),
  ("Specie.Extracted.MsgLane.ogc85", Specie.Extracted.MsgLane.ogc85),
  ("Specie.Extracted.MsgLane.ogc86", Specie.Extracted.MsgLane.ogc86),
  ("Specie.Extracted.MsgLane.ogc87", Specie.Extracted.MsgLane.ogc87),
  ("Specie.Extracted.MsgLane.ogc88", Specie.Extracted.MsgLane.ogc88),
  ("Specie.Extracted.MsgLane.ogc89", Specie.Extracted.MsgLane.ogc89),
  ("Specie.Extracted.MsgLane.ogc9", Specie.Extracted.MsgLane.ogc9),
  ("Specie.Extracted.MsgLane.ogc90", Specie.Extracted.MsgLane.ogc90),
  ("Specie.Extracted.MsgLane.ogc91", Specie.Extracted.MsgLane.ogc91),
  ("Specie.Extracted.MsgLane.ogc92", Specie.Extracted.MsgLane.ogc92),
  ("Specie.Extracted.MsgLane.ogc93", Specie.Extracted.MsgLane.ogc93),
  ("Specie.Extracted.MsgLane.ogc94", Specie.Extracted.MsgLane.ogc94),
  ("Specie.Extracted.MsgLane.ogc95", Specie.Extracted.MsgLane.ogc95),
  ("Specie.Extracted.MsgLane.ogc96", Specie.Extracted.MsgLane.ogc96),
  ("Specie.Extracted.MsgLane.ogc97", Specie.Extracted.MsgLane.ogc97),
  ("Specie.Extracted.MsgLane.ogc98", Specie.Extracted.MsgLane.ogc98),
  ("Specie.Extracted.MsgLane.ogc99", Specie.Extracted.MsgLane.ogc99)]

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
      let v := g (tm r) (tm ((r + 1) % T)) (pp r) (pp ((r + 1) % T)) pub (first r) (last T r) (trans T r)
      if v % P != 0 then bad := bad + 1
    if true then
      IO.println s!"done {name}: {bad}"; out.flush
    if bad > 0 then
      nbad := nbad + 1
      IO.println s!"VIOLATED {name}: {bad} of {T} rows"; out.flush
  IO.println s!"gates violated: {nbad} of {owedGates.length}"
  return 0
