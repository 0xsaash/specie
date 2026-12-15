import Specie.Gen.ExtractedPlacement
import Specie.Machines.TraceSemantics
import Specie.Machines.CanonicalLayout
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Row-level placement: the slot limbs an S-op segment records are the binary index of its Merkle path.

The recorded limbs (`IDXLO_W` / `IDXHI_W`) enter the op-digest leaf at limbs 2/3, hence
`executionRoot`, hence the node's placement check. Here they are shown to equal the index formed by
the `BIT` column that `StateRail` / `RprevRail` fold on. The proof uses the extracted `placement`
gates (`Specie.Gen.ExtractedPlacement.gc*`) under `Sat` and `Layout`: reset on the first commit row,
hold over the commit rows, advance on fold rows (`IDX' = IDX + BIT*2^level`), final on the last
fold row, equality of the held limbs with the final value on an active S-op segment, zero on
coinbase / lock / register segments and padding, and constancy within a segment.
Result (`recorded_slot`): on an active S-op segment `j`, `IDXLO_W + 2^16*IDXHI_W` is the sum over
`l < h-2` of `BIT(j*h+2+l)*2^l` on every row of the segment: levels 0..15 in the lo limb, 16..h-3
in the hi limb.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.Placement

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Extracted.Placement

variable {t : Trace} {segs h : Nat}

/-- Sum of the first `m` path bits of segment `j`, lo levels 0..15, weighted by `2^l`. -/
def idxLo (t : Trace) (j h : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => idxLo t j h m + (if m < 16 then t.main (j * h + 2 + m) c_BIT * 2 ^ m else 0)
/-- Sum of the first `m` path bits of segment `j`, hi levels 16.., weighted by `2^(l-16)`. -/
def idxHi (t : Trace) (j h : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => idxHi t j h m + (if 16 ≤ m then t.main (j * h + 2 + m) c_BIT * 2 ^ (m - 16) else 0)

/-- On fold row `k` the accumulators hold the first `k` levels of the path index. -/
theorem accumulators (L : Layout segs h t.pp) (hs : SatAll t [ogc8, ogc9, ogc10, ogc11, ogc13, ogc14]) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ k, k ≤ h - 3 → t.main (j * h + 2 + k) c_IDXLO = idxLo t j h k ∧ t.main (j * h + 2 + k) c_IDXHI = idxHi t j h k := by
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hsc0 : t.pp (j * h) 0 = 1 := by rw [L.sc0]; simp [Nat.mul_mod_left]; omega
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by rw [L.sc1]; simp [hmod 1 (by omega)]; omega
  have hsc1' : t.pp (j * h + 1) 0 = 0 := by rw [L.sc0]; simp [hmod 1 (by omega)]
  have r0lo : t.main (j * h) c_IDXLO = 0 := by have := (hs ogc13 (by simp)).row (j * h) (by omega); simp only [ogc13, hsc0] at this; linarith
  have r0hi : t.main (j * h) c_IDXHI = 0 := by have := (hs ogc14 (by simp)).row (j * h) (by omega); simp only [ogc14, hsc0] at this; linarith
  have r1lo : t.main (j * h + 1) c_IDXLO = 0 := by
    have := (hs ogc8 (by simp)).interior (j * h) (by omega); simp only [ogc8, hsc0] at this
    have h0 : t.pp (j * h) 1 = 0 := by rw [L.sc1]; simp [Nat.mul_mod_left]
    rw [h0] at this; linarith
  have r1hi : t.main (j * h + 1) c_IDXHI = 0 := by
    have := (hs ogc9 (by simp)).interior (j * h) (by omega); simp only [ogc9, hsc0] at this
    have h0 : t.pp (j * h) 1 = 0 := by rw [L.sc1]; simp [Nat.mul_mod_left]
    rw [h0] at this; linarith
  have r2lo : t.main (j * h + 2) c_IDXLO = 0 := by
    have := (hs ogc8 (by simp)).interior (j * h + 1) (by omega); simp only [ogc8, hsc1, hsc1'] at this; linarith
  have r2hi : t.main (j * h + 2) c_IDXHI = 0 := by
    have := (hs ogc9 (by simp)).interior (j * h + 1) (by omega); simp only [ogc9, hsc1, hsc1'] at this; linarith
  intro k
  induction k with
  | zero => intro _; simp only [idxLo, idxHi, Nat.add_zero]; exact ⟨r2lo, r2hi⟩
  | succ k ih =>
    intro hk
    obtain ⟨plo, phi⟩ := ih (by omega)
    have hf : t.pp (j * h + 2 + k) 39 = 1 := by
      rw [L.fmid]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp [hmod (2 + k) (by omega)]; omega
    have hplo : t.pp (j * h + 2 + k) 37 = if k < 16 then 2 ^ k else 0 := by
      rw [L.plo]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp only [hmod (2 + k) (by omega)]
      by_cases hk16 : k < 16
      · rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos hk16]; congr 1; omega
      · rw [if_neg (by omega), if_neg hk16]
    have hphi : t.pp (j * h + 2 + k) 38 = if 16 ≤ k then 2 ^ (k - 16) else 0 := by
      rw [L.phi]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp only [hmod (2 + k) (by omega)]
      by_cases hk16 : 16 ≤ k
      · rw [if_pos ⟨by omega, by omega⟩, if_pos hk16]; congr 1; omega
      · rw [if_neg (by omega), if_neg hk16]
    have a1 := (hs ogc10 (by simp)).interior (j * h + 2 + k) (by omega)
    have a2 := (hs ogc11 (by simp)).interior (j * h + 2 + k) (by omega)
    simp only [ogc10, ogc11, hf] at a1 a2
    rw [show j * h + 2 + (k + 1) = j * h + 2 + k + 1 by omega]
    simp only [idxLo, idxHi]
    rw [hplo] at a1; rw [hphi] at a2
    constructor
    · rw [← plo]; push_cast at a1 ⊢; split_ifs at a1 ⊢ <;> linarith
    · rw [← phi]; push_cast at a2 ⊢; split_ifs at a2 ⊢ <;> linarith

/-- On an active S-op segment the held slot limbs equal the full path index. -/
theorem recorded_slot (L : Layout segs h t.pp) (hs : SatAll t [ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc13, ogc14, ogc15, ogc16]) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) (hsop : t.main (j * h + h - 1) c_SOPW = 1) :
    t.main (j * h + h - 1) c_IDXLO_W = idxLo t j h (h - 2) ∧ t.main (j * h + h - 1) c_IDXHI_W = idxHi t j h (h - 2) := by
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have sub : SatAll t [ogc8, ogc9, ogc10, ogc11, ogc13, ogc14] := fun g hg => hs g (by simp at hg; rcases hg with h|h|h|h|h|h <;> simp [h])
  obtain ⟨plo, phi⟩ := accumulators L sub h3 j hj hT (h - 3) le_rfl
  have e : j * h + 2 + (h - 3) = j * h + h - 1 := by omega
  rw [e] at plo phi
  have hl : t.pp (j * h + h - 1) 3 = 1 := by rw [L.smlast]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp [hmod (h - 1) (by omega)]; omega
  have hplo : t.pp (j * h + h - 1) 37 = if h - 3 < 16 then 2 ^ (h - 3) else 0 := by
    rw [L.plo]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp only [hmod (h - 1) (by omega)]
    by_cases hk16 : h - 3 < 16
    · rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos hk16]; first | (congr 1; omega) | rfl
    · rw [if_neg (by omega), if_neg hk16]
  have hphi : t.pp (j * h + h - 1) 38 = if 16 ≤ h - 3 then 2 ^ (h - 3 - 16) else 0 := by
    rw [L.phi]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp only [hmod (h - 1) (by omega)]
    by_cases hk16 : 16 ≤ h - 3
    · rw [if_pos ⟨by omega, by omega⟩, if_pos hk16]; first | (congr 1; omega) | rfl
    · rw [if_neg (by omega), if_neg hk16]
  have f1 := (hs ogc15 (by simp)).row (j * h + h - 1) (by omega); have f2 := (hs ogc16 (by simp)).row (j * h + h - 1) (by omega)
  have w1 := (hs ogc4 (by simp)).row (j * h + h - 1) (by omega); have w2 := (hs ogc5 (by simp)).row (j * h + h - 1) (by omega)
  simp only [ogc15, ogc16, ogc4, ogc5, hl, hsop] at f1 f2 w1 w2
  rw [hplo] at f1; rw [hphi] at f2
  rw [show h - 2 = (h - 3) + 1 by omega]; simp only [idxLo, idxHi]; rw [e]
  constructor
  · rw [← plo]; push_cast at f1 ⊢; split_ifs at f1 ⊢ <;> linarith
  · rw [← phi]; push_cast at f2 ⊢; split_ifs at f2 ⊢ <;> linarith

/-- Non-S-op segments and padding rows record zero slot limbs. -/
theorem non_s_zero (hs : SatAll t [ogc0, ogc1, ogc2, ogc3]) (r : Nat) (hT : r < t.T)
    (h : t.pp r 6 + t.main r c_SCB2 + t.main r c_SLOCKW + t.main r c_SREGW = 1 ∨ t.main r c_ISACT = 0) :
    t.main r c_IDXLO_W = 0 ∧ t.main r c_IDXHI_W = 0 := by
  have a := (hs ogc0 (by simp)).row r hT; have b := (hs ogc1 (by simp)).row r hT
  have c := (hs ogc2 (by simp)).row r hT; have d := (hs ogc3 (by simp)).row r hT
  simp only [ogc0, ogc1, ogc2, ogc3] at a b c d
  rcases h with h | h
  · rw [h] at a b; constructor <;> linarith
  · rw [h] at c d; constructor <;> linarith

end Specie.Machines.Placement
