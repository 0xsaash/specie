import Specie.Machines.LiftCore
import Mathlib.Tactic

/-!
Model side of the circuit's height binding: the integer weld and the range, derived.

The circuit ties each height limb to the canonical bits of `new_height` through
`gadgets::c_bind_height_limbs`, using the decomposition `c_canonical_msg_word` computes
(31 `split_le` bits plus the `[p, 2^31)` band check).
From that one premise this file derives the integer equality
`hdr.height = pub 118 + pub 119 * 65536` and the bound `hdr.height < p`,
instead of assuming each separately.
The remaining premise is `height_eq`: the decomposed value is the fold's recursive depth, which
is the height the model means. It is stated, not proved.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.CV1

open Specie.Trace

/-- The low limb the circuit binds: bits 0 to 15 as an integer. -/
def bitSumLo (b : Nat → Int) : Int :=
  b 0 * 1 + b 1 * 2 + b 2 * 4 + b 3 * 8 + b 4 * 16 + b 5 * 32 + b 6 * 64 + b 7 * 128
  + b 8 * 256 + b 9 * 512 + b 10 * 1024 + b 11 * 2048 + b 12 * 4096 + b 13 * 8192
  + b 14 * 16384 + b 15 * 32768

/-- The high limb the circuit binds: bits 16 to 30 as an integer. -/
def bitSumHi (b : Nat → Int) : Int :=
  b 16 * 1 + b 17 * 2 + b 18 * 4 + b 19 * 8 + b 20 * 16 + b 21 * 32 + b 22 * 64 + b 23 * 128
  + b 24 * 256 + b 25 * 512 + b 26 * 1024 + b 27 * 2048 + b 28 * 4096 + b 29 * 8192
  + b 30 * 16384

/-- The low 24 bits as an integer, the part the band check multiplies. -/
def bitSumLow24 (b : Nat → Int) : Int :=
  b 0 * 1 + b 1 * 2 + b 2 * 4 + b 3 * 8 + b 4 * 16 + b 5 * 32 + b 6 * 64 + b 7 * 128
  + b 8 * 256 + b 9 * 512 + b 10 * 1024 + b 11 * 2048 + b 12 * 4096 + b 13 * 8192
  + b 14 * 16384 + b 15 * 32768 + b 16 * 65536 + b 17 * 131072 + b 18 * 262144
  + b 19 * 524288 + b 20 * 1048576 + b 21 * 2097152 + b 22 * 4194304 + b 23 * 8388608

/-- The premise the circuit supplies: bits of the height and the two limb public inputs. -/
structure HeightLimbBinding (t : Trace) (hgt : Int) (b : Nat → Int) : Prop where
  bit01 : ∀ i, i < 31 → b i = 0 ∨ b i = 1
  band : (b 24 * b 25 * b 26 * b 27 * b 28 * b 29 * b 30) * bitSumLow24 b = 0
  height_eq : hgt = bitSumLo b + 65536 * bitSumHi b
  lo_eq : t.pub_ 118 = bitSumLo b
  hi_eq : t.pub_ 119 = bitSumHi b

variable {t : Trace} {hgt : Int} {b : Nat → Int}

/-- The integer weld: the height equals the low limb plus 65536 times the high limb. -/
theorem weld_of_binding (B : HeightLimbBinding t hgt b) :
    hgt = t.pub_ 118 + t.pub_ 119 * 65536 := by
  rw [B.lo_eq, B.hi_eq, B.height_eq]; ring

/-- Both limbs are in range: low below 65536, high below 32768. -/
theorem limbs_range (B : HeightLimbBinding t hgt b) :
    (0 ≤ t.pub_ 118 ∧ t.pub_ 118 < 65536) ∧ (0 ≤ t.pub_ 119 ∧ t.pub_ 119 < 32768) := by
  have h := fun i (hi : i < 31) => Specie.Machines.LiftCore.b01_range (B.bit01 i hi)
  have b0 := h 0 (by omega); have b1 := h 1 (by omega); have b2 := h 2 (by omega)
  have b3 := h 3 (by omega); have b4 := h 4 (by omega); have b5 := h 5 (by omega)
  have b6 := h 6 (by omega); have b7 := h 7 (by omega); have b8 := h 8 (by omega)
  have b9 := h 9 (by omega); have b10 := h 10 (by omega); have b11 := h 11 (by omega)
  have b12 := h 12 (by omega); have b13 := h 13 (by omega); have b14 := h 14 (by omega)
  have b15 := h 15 (by omega); have b16 := h 16 (by omega); have b17 := h 17 (by omega)
  have b18 := h 18 (by omega); have b19 := h 19 (by omega); have b20 := h 20 (by omega)
  have b21 := h 21 (by omega); have b22 := h 22 (by omega); have b23 := h 23 (by omega)
  have b24 := h 24 (by omega); have b25 := h 25 (by omega); have b26 := h 26 (by omega)
  have b27 := h 27 (by omega); have b28 := h 28 (by omega); have b29 := h 29 (by omega)
  have b30 := h 30 (by omega)
  rw [B.lo_eq, B.hi_eq]
  simp only [bitSumLo, bitSumHi]
  omega

theorem range_of_binding (B : HeightLimbBinding t hgt b) :
    0 ≤ hgt ∧ hgt < 2130706433 := by
  have h := fun i (hi : i < 31) => Specie.Machines.LiftCore.b01_range (B.bit01 i hi)
  have e0 := h 0 (by omega); have e1 := h 1 (by omega); have e2 := h 2 (by omega)
  have e3 := h 3 (by omega); have e4 := h 4 (by omega); have e5 := h 5 (by omega)
  have e6 := h 6 (by omega); have e7 := h 7 (by omega); have e8 := h 8 (by omega)
  have e9 := h 9 (by omega); have e10 := h 10 (by omega); have e11 := h 11 (by omega)
  have e12 := h 12 (by omega); have e13 := h 13 (by omega); have e14 := h 14 (by omega)
  have e15 := h 15 (by omega); have e16 := h 16 (by omega); have e17 := h 17 (by omega)
  have e18 := h 18 (by omega); have e19 := h 19 (by omega); have e20 := h 20 (by omega)
  have e21 := h 21 (by omega); have e22 := h 22 (by omega); have e23 := h 23 (by omega)
  have e24 := h 24 (by omega); have e25 := h 25 (by omega); have e26 := h 26 (by omega)
  have e27 := h 27 (by omega); have e28 := h 28 (by omega); have e29 := h 29 (by omega)
  have e30 := h 30 (by omega)
  have hb := B.band
  rw [B.height_eq]
  simp only [bitSumLo, bitSumHi, bitSumLow24] at hb ⊢
  rcases mul_eq_zero.mp hb with hP | hL
  · rcases mul_eq_zero.mp hP with hP5 | h30
    · rcases mul_eq_zero.mp hP5 with hP4 | h29
      · rcases mul_eq_zero.mp hP4 with hP3 | h28
        · rcases mul_eq_zero.mp hP3 with hP2 | h27
          · rcases mul_eq_zero.mp hP2 with hP1 | h26
            · rcases mul_eq_zero.mp hP1 with h24 | h25
              · omega
              · omega
            · omega
          · omega
        · omega
      · omega
    · omega
  · omega

/-- The integer weld and the range bound, together, from the one binding premise. -/
theorem weld_and_range (B : HeightLimbBinding t hgt b) :
    hgt = t.pub_ 118 + t.pub_ 119 * 65536 ∧ (0 ≤ hgt ∧ hgt < 2130706433) :=
  ⟨weld_of_binding B, range_of_binding B⟩

/-- The integer weld implies the congruence a field-only weld would give. -/
theorem congr_of_binding (B : HeightLimbBinding t hgt b) :
    (2130706433 : Int) ∣ (t.pub_ 118 + t.pub_ 119 * 65536 - hgt) := by
  rw [weld_of_binding B]; exact ⟨0, by ring⟩

-- spec: rule:cbsalt

/-- The spec's height field element: truncate to 32 bits, then reduce mod p. -/
def specHeightCell (h : Int) : Int := h % 4294967296 % 2130706433

/-- For heights in [0, p) the spec's height element equals the raw height. -/
theorem specHeightCell_eq_of_range {h : Int} (h0 : 0 ≤ h) (h1 : h < 2130706433) :
    specHeightCell h = h := by
  unfold specHeightCell
  rw [Int.emod_eq_of_lt h0 (by omega : h < 4294967296)]
  exact Int.emod_eq_of_lt h0 h1

/-- A block proof's height is in range by the binding, so the spec cell equals it. -/
theorem specHeightCell_eq_of_binding (B : HeightLimbBinding t hgt b) : specHeightCell hgt = hgt :=
  let ⟨h0, h1⟩ := range_of_binding B
  specHeightCell_eq_of_range h0 h1

theorem specHeightCell_differs_above_2_32 :
    specHeightCell 4294967296 ≠ 4294967296 % 2130706433 := by
  norm_num [specHeightCell]

end Specie.CV1
