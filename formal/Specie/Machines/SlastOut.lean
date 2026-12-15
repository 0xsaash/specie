import Specie.Gen.ExtractedSlastOut
import Specie.Gen.ExtractedOpSelectors
import Specie.Gen.ExtractedPaddingTail
import Specie.Machines.TraceSemantics
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Shows that a lock segment's rows are never a last output in the block AIR trace.
From the op-class partition ISACT = DEL + INS + SLOCKW + SREGW + MAT,
OUT = INS*(1 - SCB - SCB2 - SREL), SLASTOUT = (SDIGFOLD - SLF)*OUT*(1 - HASNEXT)
and the booleanity of the selectors, a row with
SLOCKW = 1 has INS = 0, hence OUT = 0 and SLASTOUT = 0.
This discharges the lane-activation hypothesis of the lock-authorization argument: the segment
selector on a lock segment is SLOCKW and nothing else.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.SlastOut

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace

theorem bool_of_gate {x : Int} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · left; exact h
  · right; linarith

/-- On a row with SLOCKW = 1 the partition forces INS = 0. -/
theorem ins_zero_of_lock (t : Trace) (r : Nat) (hT : r < t.T)
    (h0 : Sat t Specie.Extracted.SlastOut.ogc0) (h43 : Sat t Specie.Extracted.SlastOut.ogc46)
    (hdel : Sat t Specie.Extracted.OpSelectors.ogc2) (hmat : Sat t Specie.Extracted.OpSelectors.ogc8)
    (hreg : Sat t Specie.Extracted.OpSelectors.ogc14) (hact : Sat t Specie.Extracted.PaddingTail.ogc128)
    (hlock : t.main r c_SLOCKW = 1) : t.main r c_INS = 0 := by
  have p := h0.row r hT; simp only [Specie.Extracted.SlastOut.ogc0] at p
  have bi := bool_of_gate (by have := h43.row r hT; simp only [Specie.Extracted.SlastOut.ogc46] at this; linear_combination this)
  have bd := bool_of_gate (by have := hdel.row r hT; simp only [Specie.Extracted.OpSelectors.ogc2] at this; linear_combination this)
  have bm := bool_of_gate (by have := hmat.row r hT; simp only [Specie.Extracted.OpSelectors.ogc8] at this; linear_combination this)
  have br := bool_of_gate (by have := hreg.row r hT; simp only [Specie.Extracted.OpSelectors.ogc14] at this; linear_combination this)
  have ba := bool_of_gate (by have := hact.row r hT; simp only [Specie.Extracted.PaddingTail.ogc128] at this; linear_combination this)
  rw [hlock] at p
  rcases bi with hi | hi <;> rcases bd with hd | hd <;> rcases bm with hm | hm <;> rcases br with hr | hr <;>
    rcases ba with ha | ha <;> linarith

/-- A lock segment's rows are not last outputs: SLOCKW = 1 implies SLASTOUT = 0. -/
theorem slastout_zero_of_lock (t : Trace) (r : Nat) (hT : r < t.T)
    (h0 : Sat t Specie.Extracted.SlastOut.ogc0) (h43 : Sat t Specie.Extracted.SlastOut.ogc46)
    (h45 : Sat t Specie.Extracted.SlastOut.ogc48) (h47 : Sat t Specie.Extracted.SlastOut.ogc52)
    (hdel : Sat t Specie.Extracted.OpSelectors.ogc2) (hmat : Sat t Specie.Extracted.OpSelectors.ogc8)
    (hreg : Sat t Specie.Extracted.OpSelectors.ogc14) (hact : Sat t Specie.Extracted.PaddingTail.ogc128)
    (hlock : t.main r c_SLOCKW = 1) : t.main r c_SLASTOUT = 0 := by
  have hins := ins_zero_of_lock t r hT h0 h43 hdel hmat hreg hact hlock
  have hout : t.main r c_OUT = 0 := by
    have := h45.row r hT; simp only [Specie.Extracted.SlastOut.ogc48, hins] at this; linarith
  have := h47.row r hT; simp only [Specie.Extracted.SlastOut.ogc52, hout] at this; linarith

end Specie.Machines.SlastOut
