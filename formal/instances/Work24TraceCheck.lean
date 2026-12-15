/-!
Bounded feasibility check: can the Lean kernel evaluate work24 AIR gates on a real trace row?
It loads one production-built row (1892 columns, 272 public inputs) from Work24TraceData.lean.
It checks three gates of different shapes: a booleanity gate (ogc79), a public-input binding
(ogc2484), and the large division/product identity (ogc0), each reduced modulo the KoalaBear prime.
A control (boolGate_rejects_invalid) perturbs one cell and requires the same gate to fail.
This does NOT establish WorkFieldTraceOf: the other gates, all rows and canonicity are not covered.
The file sits outside formal/Specie/ so its decides stay out of the corpus build, and it has no
imports because it is concatenated after Work24TraceData.lean:
cat Work24TraceData.lean Work24TraceCheck.lean > /tmp/w24.lean && lake env lean /tmp/w24.lean
-/

set_option maxRecDepth 1000000

namespace Specie.Work24TraceCheck

open Specie.Trace
open Specie.Lift

def t : Specie.Trace.Trace where
  T := Specie.Work24TraceData.rows
  main := fun _ c => Specie.Work24TraceData.rowCells.getD c 0
  pp := fun _ _ => 0
  pub_ := fun i => Specie.Work24TraceData.piCells.getD i 0

theorem dims : Specie.Work24TraceData.rowCells.size = 1892
    ∧ Specie.Work24TraceData.piCells.size = 272
    ∧ Specie.Work24TraceData.rows = 1 := by decide

theorem satModP_one_row {g : Specie.Trace.Gate}
    (h : g (t.main 0) (t.main 0) (t.pp 0) (t.pp 0) t.pub_ 1 1 0 % 2130706433 = 0) :
    SatModP t g := by
  intro r hr
  have h0 : r = 0 := by
    have : t.T = 1 := by decide
    omega
  subst h0
  simpa using h

theorem ogc79_holds : SatModP t Specie.Extracted.Work.ogc79 :=
  satModP_one_row (by decide)

theorem ogc2484_holds : SatModP t Specie.Extracted.Work.ogc2484 :=
  satModP_one_row (by decide)

theorem ogc0_holds : SatModP t Specie.Extracted.Work.ogc0 :=
  satModP_one_row (by decide)

def tBad : Specie.Trace.Trace where
  T := Specie.Work24TraceData.rows
  main := fun _ c => if c = 0 then 2 else Specie.Work24TraceData.rowCells.getD c 0
  pp := fun _ _ => 0
  pub_ := fun i => Specie.Work24TraceData.piCells.getD i 0

theorem boolGate_rejects_invalid :
    Specie.Extracted.Work.ogc79 (tBad.main 0) (tBad.main 0) (tBad.pp 0) (tBad.pp 0) tBad.pub_ 1 1 0
      % 2130706433 ≠ 0 := by decide

end Specie.Work24TraceCheck
