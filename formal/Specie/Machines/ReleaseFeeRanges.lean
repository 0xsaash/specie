import Specie.Machines.ReleaseFeeSum
import Specie.Machines.AccumulatorRanges
import Specie.Gen.ExtractedReleaseFeeAccum

/-!
Range bounds for the release-fee accumulator of the block AIR, from modular satisfaction of the
extracted constraints. Each 16-bit fee limb is loaded at its segment start and held to the last
row; the running sums are bounded by induction through the modular accumulator, adding a fee
only at real segment ends, so a padded suffix does not break the bound. With a bounded segment
count this shows the accumulator's field equations hold exactly over the integers.
-/

namespace Specie.Machines.ReleaseFeeRanges

open Specie.Trace Specie.Layout Specie.Machines.LiftCore Specie.Machines.DerivedRanges
open Specie.Extracted.ReleaseFeeAccum Specie.Lift Specie.AirCol

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {t : Trace} {segs h : Nat}

private theorem held_range (L : Layout segs h t.pp) (x : Nat → Int)
    (load : ∀ r, r < t.T → t.pp r 0 = 1 → 0 ≤ x r ∧ x r ≤ 65535)
    (hold : ∀ r, r+1 < t.T → t.pp r 3 = 0 → x (r+1) = x r)
    (r : Nat) (hr : r < t.T) (active : r < segs*h) : 0 ≤ x r ∧ x r ≤ 65535 := by
  induction r with
  | zero => exact load _ hr (L.sc0_zero active)
  | succ r ih =>
    by_cases start : (r+1) % h = 0
    · exact load _ hr (by rw [L.sc0, if_pos ⟨active, start⟩])
    · have hpos := L.two_le
      have off : t.pp r 3 = 0 := by
        rw [L.smlast, if_neg]
        intro ⟨_, lastRow⟩
        have : r % h + 1 = h := by omega
        exact start (by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < h), this, Nat.mod_self])
      rw [hold r hr off]
      exact ih (by omega) (by omega)

private theorem sum_range (C : Canon t) (L : Layout segs h t.pp) (a x : Nat)
    (limb : ∀ r, r < t.T → r < segs*h → 0 ≤ t.main r x ∧ t.main r x ≤ 65535)
    (seed : 0 < t.T → t.main 0 a % 2130706433 = 0)
    (hold : ∀ r, r+1 < t.T → t.pp r 3 = 0 → (t.main (r+1) a - t.main r a) % 2130706433 = 0)
    (step : ∀ r, r+1 < t.T → t.pp r 3 = 1 → (t.main (r+1) a - t.main r a - t.main r x) % 2130706433 = 0)
    (size : (segs : Int) ≤ 13797) (r : Nat) (hr : r < t.T) :
    0 ≤ t.main r a ∧ t.main r a ≤ 65535 * (segs : Int) := by
  let incr := fun i => if i < segs*h then t.main i x else 0
  have bounds (i : Nat) (hi : i < t.T) : 0 ≤ incr i ∧ incr i ≤ 65535 := by
    dsimp [incr]; split_ifs with h
    · exact limb i hi h
    · omega
  have key := AccumulatorRanges.acc_core L 65535 (by decide)
    (fun i => t.main i a) incr bounds (fun pos => by
      have := C.main 0 a
      exact lift1 C.prime (seed pos) (by omega))
    (fun i hi on nonneg prior => by
      have active : i < segs*h := by
        by_contra hp
        rw [L.smlast_padding i (by omega)] at on
        contradiction
      have := C.main (i+1) a
      obtain ⟨_, _⟩ := limb i (by omega) active
      have eq := lift1 C.prime (step i hi on) (by omega)
      simp only [incr, if_pos active]; omega)
    (fun i hi off nonneg prior => by
      have zero : t.pp i 3 = 0 := by
        rw [L.smlast] at off ⊢
        split_ifs at * <;> simp_all
      have := C.main (i+1) a
      have eq := lift1 C.prime (hold i hi zero) (by omega)
      omega)
  exact ⟨(key r hr).1, (key r hr).2.2⟩

def rangeGates : List Gate := [Specie.Extracted.ReleaseFeeAccum.ogc12, Specie.Extracted.ReleaseFeeAccum.ogc13, Specie.Extracted.ReleaseFeeAccum.ogc14, Specie.Extracted.ReleaseFeeAccum.ogc15, Specie.Extracted.ReleaseFeeAccum.ogc22, Specie.Extracted.ReleaseFeeAccum.ogc23, Specie.Extracted.ReleaseFeeAccum.ogc24, Specie.Extracted.ReleaseFeeAccum.ogc25, Specie.Extracted.ReleaseFeeAccum.ogc26, Specie.Extracted.ReleaseFeeAccum.ogc27]

/-- The low-limb running fee sum stays within its integer range on every active row. -/
theorem lo_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp)
    (G : SatAllModP t rangeGates) (size : (segs : Int) ≤ 13797)
    (r : Nat) (hr : r < t.T) (active : r < segs*h) :
    0 ≤ t.main r c_AREL + t.main r c_RELF_LO ∧
      t.main r c_AREL + t.main r c_RELF_LO ≤ 65535 * ((segs : Int) + 1) := by
  have limb := held_range L (fun k => t.main k c_RELF_LO) (fun k hk on => by
    have eq := G ogc12 (by simp [rangeGates]) k hk
    simp only [ogc12, on, one_mul] at eq
    have cell := C.main k c_RELF_LO
    have bit0 := b01_range (B.b 6127 (by decide) k hk)
    have bit1 := b01_range (B.b 6128 (by decide) k hk)
    have bit2 := b01_range (B.b 6129 (by decide) k hk)
    have bit3 := b01_range (B.b 6130 (by decide) k hk)
    have bit4 := b01_range (B.b 6131 (by decide) k hk)
    have bit5 := b01_range (B.b 6132 (by decide) k hk)
    have bit6 := b01_range (B.b 6133 (by decide) k hk)
    have bit7 := b01_range (B.b 6134 (by decide) k hk)
    have bit8 := b01_range (B.b 6135 (by decide) k hk)
    have bit9 := b01_range (B.b 6136 (by decide) k hk)
    have bit10 := b01_range (B.b 6137 (by decide) k hk)
    have bit11 := b01_range (B.b 6138 (by decide) k hk)
    have bit12 := b01_range (B.b 6139 (by decide) k hk)
    have bit13 := b01_range (B.b 6140 (by decide) k hk)
    have bit14 := b01_range (B.b 6141 (by decide) k hk)
    have bit15 := b01_range (B.b 6142 (by decide) k hk)
    have exactLimb := lift1 C.prime eq (by omega)
    exact ⟨by omega, by omega⟩) (fun k hk off => by
    have eq := modp_interior (G ogc22 (by simp [rangeGates])) k hk
    simp only [ogc22, off, sub_zero, one_mul] at eq
    have c := C.main k c_RELF_LO; have d := C.main (k+1) c_RELF_LO
    have := lift1 C.prime eq (by omega)
    omega)
  have acc := sum_range C L c_AREL c_RELF_LO limb
    (fun pos => by simpa [ogc14] using modp_first (G ogc14 (by simp [rangeGates])) pos)
    (fun k hk off => by simpa [ogc24, off] using modp_interior (G ogc24 (by simp [rangeGates])) k hk)
    (fun k hk on => by simpa [ogc26, on] using modp_interior (G ogc26 (by simp [rangeGates])) k hk)
    size r hr
  have := limb r hr active
  omega

/-- The high-limb running fee sum stays within its integer range on every active row. -/
theorem hi_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp)
    (G : SatAllModP t rangeGates) (size : (segs : Int) ≤ 13797)
    (r : Nat) (hr : r < t.T) (active : r < segs*h) :
    0 ≤ t.main r c_AREL_1 + t.main r c_RELF_HI ∧
      t.main r c_AREL_1 + t.main r c_RELF_HI ≤ 65535 * ((segs : Int) + 1) := by
  have limb := held_range L (fun k => t.main k c_RELF_HI) (fun k hk on => by
    have eq := G ogc13 (by simp [rangeGates]) k hk
    simp only [ogc13, on, one_mul] at eq
    have cell := C.main k c_RELF_HI
    have bit0 := b01_range (B.b 6143 (by decide) k hk)
    have bit1 := b01_range (B.b 6144 (by decide) k hk)
    have bit2 := b01_range (B.b 6145 (by decide) k hk)
    have bit3 := b01_range (B.b 6146 (by decide) k hk)
    have bit4 := b01_range (B.b 6147 (by decide) k hk)
    have bit5 := b01_range (B.b 6148 (by decide) k hk)
    have bit6 := b01_range (B.b 6149 (by decide) k hk)
    have bit7 := b01_range (B.b 6150 (by decide) k hk)
    have bit8 := b01_range (B.b 6151 (by decide) k hk)
    have bit9 := b01_range (B.b 6152 (by decide) k hk)
    have bit10 := b01_range (B.b 6153 (by decide) k hk)
    have bit11 := b01_range (B.b 6154 (by decide) k hk)
    have bit12 := b01_range (B.b 6155 (by decide) k hk)
    have bit13 := b01_range (B.b 6156 (by decide) k hk)
    have bit14 := b01_range (B.b 6157 (by decide) k hk)
    have bit15 := b01_range (B.b 6158 (by decide) k hk)
    have exactLimb := lift1 C.prime eq (by omega)
    exact ⟨by omega, by omega⟩) (fun k hk off => by
    have eq := modp_interior (G ogc23 (by simp [rangeGates])) k hk
    simp only [ogc23, off, sub_zero, one_mul] at eq
    have c := C.main k c_RELF_HI; have d := C.main (k+1) c_RELF_HI
    have := lift1 C.prime eq (by omega)
    omega)
  have acc := sum_range C L c_AREL_1 c_RELF_HI limb
    (fun pos => by simpa [ogc15] using modp_first (G ogc15 (by simp [rangeGates])) pos)
    (fun k hk off => by simpa [ogc25, off] using modp_interior (G ogc25 (by simp [rangeGates])) k hk)
    (fun k hk on => by simpa [ogc27, on] using modp_interior (G ogc27 (by simp [rangeGates])) k hk)
    size r hr
  have := limb r hr active
  omega

/-- The six fee-sum field equations hold over the integers. -/
theorem accumulator_exact (C : Canon t) (B : Bools t) (L : Layout segs h t.pp)
    (G : SatAllModP t rangeGates) (size : (segs : Int) ≤ 13797) :
    SatAll t ReleaseFeeSum.accumulatorGates := by
  intro g hmem r hr
  simp only [ReleaseFeeSum.accumulatorGates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq := G ogc14 (by simp [rangeGates]) r hr
    by_cases zero : r = 0
    · subst r
      have := C.main 0 c_AREL
      simp only [ogc14, first_zero, one_mul] at eq ⊢
      omega
    · simp [ogc14, first, zero]
  · have eq := G ogc15 (by simp [rangeGates]) r hr
    by_cases zero : r = 0
    · subst r
      have := C.main 0 c_AREL_1
      simp only [ogc15, first_zero, one_mul] at eq ⊢
      omega
    · simp [ogc15, first, zero]
  · by_cases inside : r+1 < t.T
    · have eq := modp_interior (G ogc24 (by simp [rangeGates])) r inside
      have ca := C.main r c_AREL
      have cn := C.main (r+1) c_AREL
      simp only [ogc24, nextRow_of_lt inside, trans_of_lt inside, one_mul] at eq ⊢
      rcases C.pp01 r 3 (by decide) with off | on
      · simp only [off, sub_zero, one_mul] at eq ⊢
        exact lift1 C.prime eq (by omega)
      · simp [on]
    · simp [ogc24, Specie.Trace.trans, inside]
  · by_cases inside : r+1 < t.T
    · have eq := modp_interior (G ogc25 (by simp [rangeGates])) r inside
      have ca := C.main r c_AREL_1
      have cn := C.main (r+1) c_AREL_1
      simp only [ogc25, nextRow_of_lt inside, trans_of_lt inside, one_mul] at eq ⊢
      rcases C.pp01 r 3 (by decide) with off | on
      · simp only [off, sub_zero, one_mul] at eq ⊢
        exact lift1 C.prime eq (by omega)
      · simp [on]
    · simp [ogc25, Specie.Trace.trans, inside]
  · by_cases inside : r+1 < t.T
    · have eq := modp_interior (G ogc26 (by simp [rangeGates])) r inside
      have ca := C.main r c_AREL
      have cn := C.main (r+1) c_AREL
      simp only [ogc26, nextRow_of_lt inside, trans_of_lt inside, one_mul] at eq ⊢
      rcases C.pp01 r 3 (by decide) with off | on
      · simp [off]
      · have active : r < segs*h := by
          by_contra hp
          rw [L.smlast_padding r (by omega)] at on
          contradiction
        have bounds := lo_range C B L G size r hr active
        simp only [on, one_mul] at eq ⊢
        exact lift1 C.prime eq (by omega)
    · simp [ogc26, Specie.Trace.trans, inside]
  · by_cases inside : r+1 < t.T
    · have eq := modp_interior (G ogc27 (by simp [rangeGates])) r inside
      have ca := C.main r c_AREL_1
      have cn := C.main (r+1) c_AREL_1
      simp only [ogc27, nextRow_of_lt inside, trans_of_lt inside, one_mul] at eq ⊢
      rcases C.pp01 r 3 (by decide) with off | on
      · simp [off]
      · have active : r < segs*h := by
          by_contra hp
          rw [L.smlast_padding r (by omega)] at on
          contradiction
        have bounds := hi_range C B L G size r hr active
        simp only [on, one_mul] at eq ⊢
        exact lift1 C.prime eq (by omega)
    · simp [ogc27, Specie.Trace.trans, inside]

end Specie.Machines.ReleaseFeeRanges
