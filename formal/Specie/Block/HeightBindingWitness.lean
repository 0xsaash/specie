import Specie.Machines.CV1HeightBinding

/-!
The height limb binding is inhabited.

`CV1.HeightLimbBinding` is the one field of `FoldWelds` and `StateWelds` that is not a projection of
a public input. It says the header's height has a 31-bit decomposition written by the circuit's
`split_le`, whose pattern is below the field prime, and whose two limbs are the public cells
`pub_ 118` and `pub_ 119`. Downstream results read the range and the weld off that structure, so
this module exhibits a term of the type, using the height's own binary digits (`bitOf`).
The band condition holds because the 31-bit patterns in [p, 2^31) have all seven high bits set and
a nonzero low part; for a height below p a high bit is clear or the low 24 bits vanish.
-/

set_option linter.unusedVariables false

namespace Specie.Block.HeightBindingWitness

open Specie.Trace Specie.CV1

/-- The height's binary digits. -/
def bitOf (hgt : Int) : Nat → Int := fun i => (hgt / 2 ^ i) % 2

theorem bitOf_01 (hgt : Int) (i : Nat) : bitOf hgt i = 0 ∨ bitOf hgt i = 1 := by
  unfold bitOf
  exact Int.emod_two_eq_zero_or_one _

/-- A height below the prime equals the weighted sum of its digit limbs. -/
theorem bitOf_decomp (hgt : Int) (h0 : 0 ≤ hgt) (h1 : hgt < 2130706433) :
    hgt = bitSumLo (bitOf hgt) + 65536 * bitSumHi (bitOf hgt) := by
  simp only [bitSumLo, bitSumHi, bitOf]
  norm_num
  omega

/-- Below the prime, a high bit is clear or the low 24 bits are zero. -/
theorem bitOf_band (hgt : Int) (h0 : 0 ≤ hgt) (h1 : hgt < 2130706433) :
    (bitOf hgt 24 * bitOf hgt 25 * bitOf hgt 26 * bitOf hgt 27 * bitOf hgt 28 * bitOf hgt 29
      * bitOf hgt 30) * bitSumLow24 (bitOf hgt) = 0 := by
  rcases le_or_gt 2130706432 hgt with hmax | hlo
  ·
    have hz : bitSumLow24 (bitOf hgt) = 0 := by
      simp only [bitSumLow24, bitOf]
      norm_num
      omega
    rw [hz, mul_zero]
  ·
    have hsome : bitOf hgt 24 = 0 ∨ bitOf hgt 25 = 0 ∨ bitOf hgt 26 = 0 ∨ bitOf hgt 27 = 0
        ∨ bitOf hgt 28 = 0 ∨ bitOf hgt 29 = 0 ∨ bitOf hgt 30 = 0 := by
      simp only [bitOf]
      norm_num
      omega
    rcases hsome with h | h | h | h | h | h | h <;> rw [h] <;> ring

/-- The binding has a model for any trace whose height cells carry the limbs of a height below p. -/
theorem heightBinding_exists (t : Trace) (hgt : Int) (h0 : 0 ≤ hgt) (h1 : hgt < 2130706433)
    (hlo : t.pub_ 118 = bitSumLo (bitOf hgt)) (hhi : t.pub_ 119 = bitSumHi (bitOf hgt)) :
    ∃ b, HeightLimbBinding t hgt b :=
  ⟨bitOf hgt,
   { bit01 := fun i _ => bitOf_01 hgt i
     band := bitOf_band hgt h0 h1
     height_eq := bitOf_decomp hgt h0 h1
     lo_eq := hlo
     hi_eq := hhi }⟩

end Specie.Block.HeightBindingWitness
