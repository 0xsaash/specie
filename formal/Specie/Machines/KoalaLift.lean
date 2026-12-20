import Specie.Machines.TraceSemantics
import Specie.Machines.MsgLane
import Specie.Machines.Poseidon2Spec
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality

/-!
Generic half of the field-to-integer lift for AIR gates checked modulo the KoalaBear prime p.

A gate that vanishes mod p is shown to vanish over the integers in one of two ways. A booleanity
gate x*(x-1) is not small (x is only known canonical, so the product can be of order p^2), so it
lifts by primality: p | x*(x-1) forces p | x or p | x-1, and canonicity pins x to 0 or 1
(lift_bool0). Every other gate lifts by size: p | v with |v| < p forces v = 0 (lift_small).

The size bound on a value gate holds only once its cells are known to be bits, so the booleanity
lift always comes first. This module is independent of any one AIR and is the single home of the
mod-p satisfaction predicate (SatModP / SatAllModP) used by the block and work lifts.
-/

namespace Specie.Lift
open Specie.Trace

/-- The KoalaBear prime, the modulus the AIRs are checked over (one definition, in
`Specie.Poseidon2.p`, coerced). -/
def p : Int := Specie.Poseidon2.p

/-- A value gate congruent to zero and smaller in magnitude than p is zero. -/
theorem lift_small (v : Int) (hv : -2130706433 < v ∧ v < 2130706433) (hm : v % 2130706433 = 0) : v = 0 :=
  Int.eq_zero_of_abs_lt_dvd (Int.dvd_of_emod_eq_zero hm) (abs_lt.mpr hv)

/-- x*(x-1) = 0 mod p on a canonical x implies x*(x-1) = 0 over the integers. -/
theorem lift_bool0 (x : Int) (hx : 0 ≤ x ∧ x < 2130706433) (h : x * (x - 1) % 2130706433 = 0) :
    x * (x - 1) = 0 := by
  have hd : ((2130706433 : ℕ) : Int) ∣ x * (x - 1) := by push_cast; exact Int.dvd_of_emod_eq_zero h
  rcases Int.Prime.dvd_mul' Specie.Machines.MsgLane.koala_prime hd with h1 | h1
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt hx.1 (by push_cast; omega) h1; simp [this]
  · by_cases h0 : x = 0
    · simp [h0]
    · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega)
        (by push_cast; omega : x - 1 < ((2130706433 : ℕ) : Int)) h1
      simp [this]

/-- A selector-gated booleanity (g*x)*(x-1), with g in {0,1}, lifts to the integers. -/
theorem lift_gated_bool (g x : Int) (hg : g = 0 ∨ g = 1) (hx : 0 ≤ x ∧ x < 2130706433)
    (h : (g * x) * (x - 1) % 2130706433 = 0) : (g * x) * (x - 1) = 0 := by
  rcases hg with rfl | rfl
  · simp
  · simp only [Int.one_mul] at h ⊢; exact lift_bool0 x hx h

/-- A bit (0 or 1) satisfies 0 <= x <= 1, in a form omega can use. -/
theorem bit_le (x : Int) (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ 1 := by rcases h with h | h <;> omega

/-- Gate g vanishes modulo p on every row, which is what the STARK enforces. -/
def SatModP (t : Trace) (g : Gate) : Prop :=
  ∀ r, r < t.T →
    g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_
      (first r) (last t.T r) (trans t.T r) % 2130706433 = 0

def SatAllModP (t : Trace) (gs : List Gate) : Prop := ∀ g, g ∈ gs → SatModP t g

end Specie.Lift
