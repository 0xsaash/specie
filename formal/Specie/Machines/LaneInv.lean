import Specie.Gen.ColCongr
import Specie.Machines.ConstructProbe
import Specie.Machines.KoalaLift
import Specie.Gen.ExtractedMsgLane

/-!
Zero-flag gadget inverse: the witness lane makes Specie.Extracted.MsgLane.ogc0 hold, (7 - S) *
MWINV = 1 - MWZ.

S is the sum of a register's top seven bits (builder columns 3714..3720) and MWZ (column 5420) is
[S = 7]. MWINV (column 5421) is the witness lane that holds (7 - S)^-1 when S < 7 and is free
otherwise. Since 1 <= 7 - S <= 7 there, the inverse comes from a table of seven residues. The lane
is a function of S, hence of the wiring, and no wired form reads column 5421, so the wiring stays
a fixed point (Specie.Gen.WiredInst.fixed_off).
-/

set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

namespace Specie.Machines.LaneInv

open Specie.Machines.ColBuilder Specie.Machines.ConstructProbe

/-- The inverse of m modulo p for m = 1..7, and 0 elsewhere. -/
def invTab : Int → Int
  | 1 => 1
  | 2 => 1065353217
  | 3 => 710235478
  | 4 => 1598029825
  | 5 => 1278423860
  | 6 => 355117739
  | 7 => 913159900
  | _ => 0

theorem invTab_spec (m : Int) (h1 : 1 ≤ m) (h7 : m ≤ 7) : (m * invTab m) % 2130706433 = 1 := by
  interval_cases m <;> norm_num [invTab]

/-- The sum of the register's top seven bit columns on row r. -/
def Sbits (X pp : Nat → Row) (pub : Row) (r : Nat) : Int := c3714 X pp pub r + c3715 X pp pub r + c3716 X pp pub r + c3717 X pp pub r + c3718 X pp pub r + c3719 X pp pub r + c3720 X pp pub r

/-- The lane value: the inverse of 7 - S, or 0 when all seven bits are set. -/
def mwinvOf (S : Int) : Int := if S = 7 then 0 else invTab (7 - S)

theorem sbits_off (X0 X1 pp : Nat → Row) (pub : Row) (hoff : ∀ r j, j ≠ 5421 → X1 r j = X0 r j) (r : Nat) :
    Sbits X1 pp pub r = Sbits X0 pp pub r := by
  have e3714 : c3714 X1 pp pub r = c3714 X0 pp pub r :=
    Specie.Gen.ColCongr.cong_c3714 r (fun j hj => hoff r j (by have := Specie.Gen.ColCongr.Now3714; simp [Specie.Gen.ColCongr.Now3714] at hj; omega))
      (fun _ j hj => hoff r j (by simp [Specie.Gen.ColCongr.Seed3714] at hj; omega))
      (fun r' _ j hj => hoff r' j (by simp [Specie.Gen.ColCongr.All3714] at hj; omega))
  have e3715 : c3715 X1 pp pub r = c3715 X0 pp pub r :=
    Specie.Gen.ColCongr.cong_c3715 r (fun j hj => hoff r j (by have := Specie.Gen.ColCongr.Now3715; simp [Specie.Gen.ColCongr.Now3715] at hj; omega))
      (fun _ j hj => hoff r j (by simp [Specie.Gen.ColCongr.Seed3715] at hj; omega))
      (fun r' _ j hj => hoff r' j (by simp [Specie.Gen.ColCongr.All3715] at hj; omega))
  have e3716 : c3716 X1 pp pub r = c3716 X0 pp pub r :=
    Specie.Gen.ColCongr.cong_c3716 r (fun j hj => hoff r j (by have := Specie.Gen.ColCongr.Now3716; simp [Specie.Gen.ColCongr.Now3716] at hj; omega))
      (fun _ j hj => hoff r j (by simp [Specie.Gen.ColCongr.Seed3716] at hj; omega))
      (fun r' _ j hj => hoff r' j (by simp [Specie.Gen.ColCongr.All3716] at hj; omega))
  have e3717 : c3717 X1 pp pub r = c3717 X0 pp pub r :=
    Specie.Gen.ColCongr.cong_c3717 r (fun j hj => hoff r j (by have := Specie.Gen.ColCongr.Now3717; simp [Specie.Gen.ColCongr.Now3717] at hj; omega))
      (fun _ j hj => hoff r j (by simp [Specie.Gen.ColCongr.Seed3717] at hj; omega))
      (fun r' _ j hj => hoff r' j (by simp [Specie.Gen.ColCongr.All3717] at hj; omega))
  have e3718 : c3718 X1 pp pub r = c3718 X0 pp pub r :=
    Specie.Gen.ColCongr.cong_c3718 r (fun j hj => hoff r j (by have := Specie.Gen.ColCongr.Now3718; simp [Specie.Gen.ColCongr.Now3718] at hj; omega))
      (fun _ j hj => hoff r j (by simp [Specie.Gen.ColCongr.Seed3718] at hj; omega))
      (fun r' _ j hj => hoff r' j (by simp [Specie.Gen.ColCongr.All3718] at hj; omega))
  have e3719 : c3719 X1 pp pub r = c3719 X0 pp pub r :=
    Specie.Gen.ColCongr.cong_c3719 r (fun j hj => hoff r j (by have := Specie.Gen.ColCongr.Now3719; simp [Specie.Gen.ColCongr.Now3719] at hj; omega))
      (fun _ j hj => hoff r j (by simp [Specie.Gen.ColCongr.Seed3719] at hj; omega))
      (fun r' _ j hj => hoff r' j (by simp [Specie.Gen.ColCongr.All3719] at hj; omega))
  have e3720 : c3720 X1 pp pub r = c3720 X0 pp pub r :=
    Specie.Gen.ColCongr.cong_c3720 r (fun j hj => hoff r j (by have := Specie.Gen.ColCongr.Now3720; simp [Specie.Gen.ColCongr.Now3720] at hj; omega))
      (fun _ j hj => hoff r j (by simp [Specie.Gen.ColCongr.Seed3720] at hj; omega))
      (fun r' _ j hj => hoff r' j (by simp [Specie.Gen.ColCongr.All3720] at hj; omega))
  simp only [Sbits, e3714, e3715, e3716, e3717, e3718, e3719, e3720]

/-- ogc0 holds modulo p once column 5421 carries the inverse lane. -/
theorem lane_ogc0 (T : Nat) (fr pp : Nat → Row) (pub : Row)
    (hinv : ∀ r, fr r 5421 = mwinvOf (Sbits fr pp pub r)) :
    Specie.Lift.SatModP (traceOfFree T fr pp pub) Specie.Extracted.MsgLane.ogc0 := by
  intro r hr
  simp only [Specie.Extracted.MsgLane.ogc0, traceOfFree]
  rw [Specie.Machines.ColBuilder.col_3714, Specie.Machines.ColBuilder.col_3715, Specie.Machines.ColBuilder.col_3716, Specie.Machines.ColBuilder.col_3717,
    Specie.Machines.ColBuilder.col_3718, Specie.Machines.ColBuilder.col_3719, Specie.Machines.ColBuilder.col_3720, Specie.Machines.ColBuilder.col_5420,
    show Specie.Machines.ColBuilder.col 5421 fr pp pub r = fr r 5421 from rfl, hinv r]
  simp only [Specie.Machines.ColBuilder.c5420, Sbits, mwinvOf]
  have b0 : ∀ v : Int, 0 ≤ v / 1 % 2 ∧ v / 1 % 2 ≤ 1 := fun v => by omega
  split_ifs with h
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hS : 0 ≤ Sbits fr pp pub r ∧ Sbits fr pp pub r ≤ 6 := by
      simp only [Sbits] at *
      simp only [Specie.Machines.ColBuilder.c3714, Specie.Machines.ColBuilder.c3715, Specie.Machines.ColBuilder.c3716, Specie.Machines.ColBuilder.c3717,
        Specie.Machines.ColBuilder.c3718, Specie.Machines.ColBuilder.c3719, Specie.Machines.ColBuilder.c3720] at h ⊢
      omega
    have := invTab_spec (7 - Sbits fr pp pub r) (by omega) (by omega)
    simp only [Sbits] at this
    simp only [zero_add] at *
    omega

end Specie.Machines.LaneInv
