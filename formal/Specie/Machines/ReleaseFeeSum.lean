import Specie.Gen.AirColumnSymbols
import Specie.Gen.ExtractedReleaseFeeAccum
import Specie.Machines.LiftCore
import Mathlib.Tactic

/-!
Release fee accumulation in the block trace. Off release rows the gross lanes and both fee limbs
are zero; at a release commit row the limb gates identify the gross with the net coin amount plus
the fee. The low and high running fee sums telescope over the segments, so at the final segment
end the coinbase gate sees the fees of every segment, including the last.
-/

namespace Specie.Machines.ReleaseFeeSum

open Specie.Trace Specie.AirCol Specie.Extracted.ReleaseFeeAccum

/-- Seed and transition equations for the low and high running fee sums. -/
def accumulatorGates : List Gate := [ogc14, ogc15, ogc24, ogc25, ogc26, ogc27]

def fee (t : Trace) (r : Nat) : Int :=
  t.main r c_RELF_LO + 65536 * t.main r c_RELF_HI

def gross (t : Trace) (r : Nat) : Int :=
  t.main r c_RELG_LO + 65536 * t.main r c_RELG_HI

/-- On an ordinary operation the gross lanes are zero as integers. -/
theorem gross_limbs_off_release {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t)
    (lo : Specie.Lift.SatModP t ogc5) (hi : Specie.Lift.SatModP t ogc6)
    (r : Nat) (hr : r < t.T) (off : t.main r c_SRELW = 0) :
    t.main r c_RELG_LO = 0 ∧ t.main r c_RELG_HI = 0 := by
  have hlo := lo r hr
  have hhi := hi r hr
  have clo := C.main r c_RELG_LO
  have chi := C.main r c_RELG_HI
  simp only [ogc5, ogc6, off, sub_zero, one_mul] at hlo hhi
  constructor <;> omega

/-- An inactive release selector forces both fee limbs to zero. -/
theorem fee_off_release (t : Trace) (hlo : Sat t ogc7) (hhi : Sat t ogc8)
    (r : Nat) (hr : r < t.T) (off : t.main r c_SRELW = 0) : fee t r = 0 := by
  have lo := hlo.row r hr
  have hi := hhi.row r hr
  simp [ogc7, ogc8, off] at lo hi
  simp [fee, lo, hi]

/-- At the release commit row, gross equals the net coin amount plus the fee. -/
theorem net_add_fee (t : Trace) (hlo : Sat t ogc2) (hhi : Sat t ogc3)
    (r : Nat) (hr : r < t.T) (sc0 : t.pp r 0 = 1) (rel : t.main r c_SRELW = 1) :
    t.main r c_INO + 65536 * t.main r c_INO_1 + fee t r = gross t r := by
  have lo := hlo.row r hr
  have hi := hhi.row r hr
  simp only [ogc2, ogc3, sc0, rel, one_mul] at lo hi
  unfold fee gross
  linear_combination lo + 65536 * hi

/-- Fees of completed segments strictly before row `r`. -/
def priorFees (t : Trace) : Nat → Int
  | 0 => 0
  | r + 1 => priorFees t r + t.pp r 3 * fee t r

/-- The hold and advance rules telescope on any prefix of the trace. -/
theorem accumulated (t : Trace) (hs : SatAll t accumulatorGates) (r : Nat) (hr : r < t.T) :
    t.main r c_AREL + 65536 * t.main r c_AREL_1 = priorFees t r := by
  induction r with
  | zero =>
    have lo := (hs ogc14 (by simp [accumulatorGates])).row 0 hr
    have hi := (hs ogc15 (by simp [accumulatorGates])).row 0 hr
    simp [ogc14, ogc15, first] at lo hi
    simp [lo, hi, priorFees]
  | succ r ih =>
    have holdLo := (hs ogc24 (by simp [accumulatorGates])).interior r hr
    have holdHi := (hs ogc25 (by simp [accumulatorGates])).interior r hr
    have stepLo := (hs ogc26 (by simp [accumulatorGates])).interior r hr
    have stepHi := (hs ogc27 (by simp [accumulatorGates])).interior r hr
    simp only [ogc24, ogc25, ogc26, ogc27, one_mul] at holdLo holdHi stepLo stepHi
    rw [priorFees, ← ih (by omega)]
    unfold fee
    linear_combination holdLo + stepLo + 65536 * holdHi + 65536 * stepHi

/-- At the final segment end the coinbase gate includes every segment's fee. -/
theorem total_at_segment_end (t : Trace) (hs : SatAll t accumulatorGates)
    (r : Nat) (hr : r < t.T) (lastSegRow : t.pp r 3 = 1) :
    (t.main r c_AREL + t.main r c_RELF_LO) +
      65536 * (t.main r c_AREL_1 + t.main r c_RELF_HI) = priorFees t (r + 1) := by
  rw [priorFees, lastSegRow, one_mul, ← accumulated t hs r hr]
  unfold fee
  ring

end Specie.Machines.ReleaseFeeSum
