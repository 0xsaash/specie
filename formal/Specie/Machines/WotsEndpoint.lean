import Specie.Gen.ExtractedWots
import Specie.Machines.MsgLaneLift
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
WOTS endpoint selection: which value the chain endpoint takes for each of the four digits.
The AIR runs all three chain steps on every row; the endpoint is a four-way multiplexer on the
two digit bits, derived from the extracted gates under modular satisfaction with canonical
cells:
  digit 0: step-2 output; digit 1: step-1 output;
  digit 2: step-0 output; digit 3: the signature element.
So the chain runs from step `digit` up to but not including step 3. The AIR always computes
steps digit..digit+2, but only the listed output contributes; conflating the two is wrong for
digits 1, 2 and 3.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace Specie.Machines.WotsEndpoint

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Extracted.Wots


/-- The k-th endpoint-selection gate, by stable alias. -/
def eselGate : Nat → Gate
  | 0 => wotsESel0 | 1 => wotsESel1 | 2 => wotsESel2 | 3 => wotsESel3
  | 4 => wotsESel4 | 5 => wotsESel5 | 6 => wotsESel6 | 7 => wotsESel7
  | 8 => wotsESel8 | 9 => wotsESel9 | 10 => wotsESel10 | _ => wotsESel11

/-- What the verified STARK gives for the endpoint region, modulo p on every row. -/
structure EndpointMod (t : Trace) : Prop where
  d0bool : Specie.Machines.MsgLane.SatMod t wotsD0Bool
  d1bool : Specie.Machines.MsgLane.SatMod t wotsD1Bool
  esel : ∀ k, k < 12 → Specie.Machines.MsgLane.SatMod t (eselGate k)

/-- The digit on row r, from its two digit bits. -/
def digit (t : Trace) (r : Nat) : Int := t.main r c_MB_D0 + 2 * t.main r c_MB_D1

variable {t : Trace}

/-- The digit bits are boolean, lifted from the mod-p gates with canonical cells. -/
theorem bits01 (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (M : EndpointMod t)
    (r : Nat) (hr : r < t.T) :
    (t.main r c_MB_D0 = 0 ∨ t.main r c_MB_D0 = 1) ∧ (t.main r c_MB_D1 = 0 ∨ t.main r c_MB_D1 = 1) := by
  constructor
  · have h := M.d0bool r hr
    rw [wotsD0Bool_eq] at h
    have hb := Specie.Machines.MsgLaneLift.lift_bool hp (C.main r c_MB_D0) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
    rcases (by simpa using hb : t.main r c_MB_D0 = 0 ∨ t.main r c_MB_D0 - 1 = 0) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)
  · have h := M.d1bool r hr
    rw [wotsD1Bool_eq] at h
    have hb := Specie.Machines.MsgLaneLift.lift_bool hp (C.main r (c_MB_D0 + 1)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
    rcases (by simpa using hb : t.main r c_MB_D1 = 0 ∨ t.main r c_MB_D1 - 1 = 0) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)

/-- Two canonical cells whose difference vanishes mod p are equal. -/
theorem eq_of_dvd_diff {x y : Int} (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : (2130706433 : Int) ∣ x - y) : x = y := by
  have := Specie.Machines.MsgLaneLift.diff_zero_of_dvd hx hy (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  omega

/-- With boolean selector bits the four-way combination collapses to one source. -/
theorem mux_select {e a b c d x y : Int} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (he : 0 ≤ e ∧ e < 2130706433) (ha : 0 ≤ a ∧ a < 2130706433) (hb : 0 ≤ b ∧ b < 2130706433)
    (hc : 0 ≤ c ∧ c < 2130706433) (hd : 0 ≤ d ∧ d < 2130706433)
    (h : (e - ((1 - x) * (1 - y) * a + x * (1 - y) * b + (1 - x) * y * c + x * y * d)) % 2130706433 = 0) :
    e = (if x = 0 then (if y = 0 then a else c) else (if y = 0 then b else d)) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at h ⊢
  · exact eq_of_dvd_diff he ha h
  · exact eq_of_dvd_diff he hc h
  · exact eq_of_dvd_diff he hb h
  · exact eq_of_dvd_diff he hd h

/-- The column the endpoint takes its value from, given the two digit bits. -/
def selected (d0 d1 : Int) : Nat :=
  if d0 = 0 then (if d1 = 0 then c_MB_P3_191 else c_MB_P1_191) else (if d1 = 0 then c_MB_P2_191 else c_MB_A0)

/-- Each endpoint limb equals the matching limb of the source its digit selects. -/
theorem endpoint_limb (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (M : EndpointMod t)
    (r : Nat) (hr : r < t.T) (k : Nat) (hk : k < 12) :
    t.main r ((c_MB_D0 + 2) + k)
      = (if t.main r c_MB_D0 = 0 then (if t.main r c_MB_D1 = 0 then t.main r (c_MB_P3_191 + k) else t.main r (c_MB_P1_191 + k))
         else (if t.main r c_MB_D1 = 0 then t.main r (c_MB_P2_191 + k) else t.main r (c_MB_A0 + k))) := by
  obtain ⟨h0, h1⟩ := bits01 hp C M r hr
  interval_cases k
  · have h := M.esel 0 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel0_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 2)) (C.main r c_MB_P3_191) (C.main r c_MB_P2_191)
      (C.main r c_MB_P1_191) (C.main r c_MB_A0) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 1 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel1_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 3)) (C.main r (c_MB_P3_191 + 1)) (C.main r (c_MB_P2_191 + 1))
      (C.main r (c_MB_P1_191 + 1)) (C.main r (c_MB_A0 + 1)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 2 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel2_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 4)) (C.main r (c_MB_P3_191 + 2)) (C.main r (c_MB_P2_191 + 2))
      (C.main r (c_MB_P1_191 + 2)) (C.main r (c_MB_A0 + 2)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 3 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel3_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 5)) (C.main r (c_MB_P3_191 + 3)) (C.main r (c_MB_P2_191 + 3))
      (C.main r (c_MB_P1_191 + 3)) (C.main r (c_MB_A0 + 3)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 4 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel4_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 6)) (C.main r (c_MB_P3_191 + 4)) (C.main r (c_MB_P2_191 + 4))
      (C.main r (c_MB_P1_191 + 4)) (C.main r (c_MB_A0 + 4)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 5 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel5_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 7)) (C.main r (c_MB_P3_191 + 5)) (C.main r (c_MB_P2_191 + 5))
      (C.main r (c_MB_P1_191 + 5)) (C.main r (c_MB_A0 + 5)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 6 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel6_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 8)) (C.main r (c_MB_P3_191 + 6)) (C.main r (c_MB_P2_191 + 6))
      (C.main r (c_MB_P1_191 + 6)) (C.main r (c_MB_A0 + 6)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 7 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel7_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 9)) (C.main r (c_MB_P3_191 + 7)) (C.main r (c_MB_P2_191 + 7))
      (C.main r (c_MB_P1_191 + 7)) (C.main r (c_MB_A0 + 7)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 8 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel8_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 10)) (C.main r (c_MB_P3_191 + 8)) (C.main r (c_MB_P2_191 + 8))
      (C.main r (c_MB_P1_191 + 8)) (C.main r (c_MB_A0 + 8)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 9 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel9_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D0 + 11)) (C.main r (c_MB_P3_191 + 9)) (C.main r (c_MB_P2_191 + 9))
      (C.main r (c_MB_P1_191 + 9)) (C.main r (c_MB_A0 + 9)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 10 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel10_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_D1 + 11)) (C.main r (c_MB_P3_191 + 10)) (C.main r (c_MB_P2_191 + 10))
      (C.main r (c_MB_P1_191 + 10)) (C.main r (c_MB_A0 + 10)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
  · have h := M.esel 11 (by norm_num) r hr
    simp only [eselGate] at h; rw [wotsESel11_eq] at h
    exact mux_select h0 h1 (C.main r (c_MB_E + 11)) (C.main r (c_MB_P3_191 + 11)) (C.main r (c_MB_P2_191 + 11))
      (C.main r (c_MB_P1_191 + 11)) (C.main r (c_MB_A0 + 11)) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)

end Specie.Machines.WotsEndpoint
