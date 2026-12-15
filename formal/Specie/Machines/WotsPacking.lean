import Specie.Gen.ExtractedWots
import Specie.Machines.MsgLaneLift
import Specie.Machines.WotsEndpoint
import Specie.Gen.AirColumnSymbols
import Mathlib.Tactic

/-!
WOTS message packing: the 16 signed message words are base-4 packings of 8 digits each.

`multi_wots_batch24` packs the 128 message digits 8 to a word, least significant digit first:
  WACC = 0              at a word's first row
  WACC' = WACC + d*4^(local%8)  on its next 6 rows
  WORD  = WACC + d*4^7  at its last row
so `WORD = sum_{m<8} d(m)*4^m`, exactly a 16-bit value (bound `4^8 - 1 = 65535`). The expansion
outputs are full-field elements, so the weld to the message must compare the LOW 16 BITS; this
file shows the word is the digit sum and lies in [0, 65535], not the weld itself.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.WotsPacking

open Specie.Trace Specie.Extracted.Wots Specie.AirCol

/-- Digits per packed word. -/
def PER_WORD : Nat := 8

/-- Base-4 packing of the first m digits of the word starting at row wb, low digit first. -/
def pk (d : Nat → Int) (wb : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => pk d wb m + d (wb + m) * 4 ^ m

/-- With digits in {0,1,2,3}, a packing of m digits lies in [0, 4^m - 1]. -/
theorem pk_bounds {d : Nat → Int} {wb : Nat} : ∀ m, (∀ i, i < m → 0 ≤ d (wb + i) ∧ d (wb + i) ≤ 3) →
    0 ≤ pk d wb m ∧ pk d wb m ≤ 4 ^ m - 1 := by
  intro m
  induction m with
  | zero => intro _; simp [pk]
  | succ m ih =>
    intro hd
    obtain ⟨h0, h1⟩ := ih (fun i hi => hd i (by omega))
    have hb := hd m (by omega)
    have hp : (0 : Int) < 4 ^ m := by positivity
    constructor
    · simp only [pk]; nlinarith [hb.1]
    · simp only [pk, pow_succ]; nlinarith [hb.2]

/-- Re-indexes a packing by an absolute base row. -/
theorem pk_shift (d : Nat → Int) (base wb m : Nat) :
    pk d (base + wb) m = pk (fun i => d (base + i)) wb m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pk, ih, show base + wb + m = base + (wb + m) from by omega]

variable {t : Trace}

/-- What the verified STARK gives for the packing region, mod p on every row. -/
structure PackingMod (t : Trace) : Prop where
  reset : Specie.Machines.MsgLane.SatMod t wotsWaccReset
  advance : Specie.Machines.MsgLane.SatMod t wotsWaccAdvance
  wordEnd : Specie.Machines.MsgLane.SatMod t wotsWordPack

/-- Fixed preprocessed rows of a word whose first digit sits at absolute row wb. -/
structure WordLayout (t : Trace) (wb : Nat) : Prop where
  rows : wb + 7 < t.T
  wstart : t.pp wb 48 = 1
  wadv : ∀ m, m < 7 → t.pp (wb + m) 49 = 1
  wend : t.pp (wb + 7) 52 = 1
  wcoef : ∀ m, m ≤ 7 → t.pp (wb + m) 50 = 4 ^ m

/-- The digit on an absolute row. -/
def dgt (t : Trace) (r : Nat) : Int := Specie.Machines.WotsEndpoint.digit t r

theorem dgt_bounds (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (M : Specie.Machines.WotsEndpoint.EndpointMod t)
    {r : Nat} (hr : r < t.T) : 0 ≤ dgt t r ∧ dgt t r ≤ 3 := by
  have hb := Specie.Machines.WotsEndpoint.bits01 hp C M r hr
  simp only [dgt, Specie.Machines.WotsEndpoint.digit]
  rcases hb.1 with h1 | h1 <;> rcases hb.2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- Two canonical values congruent mod p are equal. -/
theorem eq_of_mod {x y : Int} (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : (x - y) % 2130706433 = 0) : x = y :=
  Specie.Machines.WotsEndpoint.eq_of_dvd_diff hx hy (Int.dvd_of_emod_eq_zero h)

/-- At offset m <= 7 in a word, WACC is the base-4 packing of its first m digits. -/
theorem wacc_prefix (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (M : Specie.Machines.WotsEndpoint.EndpointMod t)
    (S : PackingMod t) {wb : Nat} (L : WordLayout t wb) :
    ∀ m, m ≤ 7 → t.main (wb + m) c_MB_WACC = pk (dgt t) wb m := by
  have hrows := L.rows
  intro m
  induction m with
  | zero =>
    intro _
    have h := S.reset wb (by omega)
    rw [wotsWaccReset_eq, L.wstart, one_mul] at h
    refine eq_of_mod (by simpa [Specie.Machines.MsgLane.KOALA_P] using C.main wb c_MB_WACC) (by norm_num [pk]) ?_
    simpa [pk, Specie.Machines.MsgLane.KOALA_P] using h
  | succ m ih =>
    intro hm
    have hm' : m ≤ 7 := by omega
    have hl := ih hm'
    have h := S.advance (wb + m) (by omega)
    rw [wotsWaccAdvance_eq] at h
    have hnext : nextRow t.T (wb + m) = wb + m + 1 := Nat.mod_eq_of_lt (by omega)
    have htr : Specie.Trace.trans t.T (wb + m) = 1 := by
      simp only [Specie.Trace.trans, if_pos (show wb + m + 1 < t.T by omega)]
    rw [hnext, htr, one_mul, L.wadv m (by omega), one_mul, L.wcoef m hm'] at h
    have hd : t.main (wb + m) c_MB_D0 + t.main (wb + m) c_MB_D1 * 2 = dgt t (wb + m) := by
      simp only [dgt, Specie.Machines.WotsEndpoint.digit]; ring
    rw [hd, hl] at h
    rw [show wb + (m + 1) = wb + m + 1 from by omega]
    have hb := pk_bounds (d := dgt t) (wb := wb) (m + 1)
      (fun i hi => dgt_bounds hp C M (show wb + i < t.T by omega))
    have h4 : (4 : Int) ^ (m + 1) - 1 ≤ 65535 := by
      have : (4 : Int) ^ (m + 1) ≤ 4 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢; linarith
    refine eq_of_mod (by simpa using C.main (wb + m + 1) c_MB_WACC)
      (by constructor <;> [linarith [hb.1]; linarith [hb.2]]) ?_
    have : t.main (wb + m + 1) c_MB_WACC - pk (dgt t) wb (m + 1)
         = t.main (wb + m + 1) c_MB_WACC - pk (dgt t) wb m - dgt t (wb + m) * 4 ^ m := by
      simp only [pk]; ring
    rw [this]
    simpa [Specie.Machines.MsgLane.KOALA_P] using h

/-- At a word's last row, WORD is the integer base-4 packing of its 8 digits. -/
theorem word_packed (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (M : Specie.Machines.WotsEndpoint.EndpointMod t)
    (S : PackingMod t) {wb : Nat} (L : WordLayout t wb) :
    t.main (wb + 7) c_MB_WORD = pk (dgt t) wb 8 := by
  have hrows := L.rows
  have h := S.wordEnd (wb + 7) (by omega)
  rw [wotsWordPack_eq, L.wend, one_mul, L.wcoef 7 (by omega)] at h
  have hd : t.main (wb + 7) c_MB_D0 + t.main (wb + 7) c_MB_D1 * 2 = dgt t (wb + 7) := by
    simp only [dgt, Specie.Machines.WotsEndpoint.digit]; ring
  rw [hd, wacc_prefix hp C M S L 7 (by omega)] at h
  have hb := pk_bounds (d := dgt t) (wb := wb) 8
    (fun i hi => dgt_bounds hp C M (show wb + i < t.T by omega))
  norm_num at hb
  refine eq_of_mod (by simpa using C.main (wb + 7) c_MB_WORD)
    (by constructor <;> [linarith [hb.1]; linarith [hb.2]]) ?_
  have : t.main (wb + 7) c_MB_WORD - pk (dgt t) wb 8
       = t.main (wb + 7) c_MB_WORD - pk (dgt t) wb 7 - dgt t (wb + 7) * 4 ^ 7 := by
    simp only [pk]; ring
  rw [this]
  simpa [Specie.Machines.MsgLane.KOALA_P] using h

/-- The packed word is a 16-bit value in [0, 65535]. -/
theorem word_range (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (M : Specie.Machines.WotsEndpoint.EndpointMod t)
    (S : PackingMod t) {wb : Nat} (L : WordLayout t wb) :
    0 ≤ t.main (wb + 7) c_MB_WORD ∧ t.main (wb + 7) c_MB_WORD ≤ 65535 := by
  have hrows := L.rows
  rw [word_packed hp C M S L]
  have hb := pk_bounds (d := dgt t) (wb := wb) 8
    (fun i hi => dgt_bounds hp C M (show wb + i < t.T by omega))
  norm_num at hb
  exact ⟨hb.1, hb.2⟩

end Specie.Machines.WotsPacking
