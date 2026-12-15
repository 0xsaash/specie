import Specie.Gen.ExtractedLockContent
import Specie.Machines.TraceSemantics
import Specie.Machines.CanonicalLayout
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Lock content: the words that the lock-side digest folds are the lock segment's executed fields.
Derived from the extracted lock-content gates under satisfaction and the segment layout. For a
lock segment at rows s..s+h-1 with SLOCKW = 1 on its rows:
  - commit-row-0: LWIN is the MINT word, INO[12..24];
  - commit-row-1: LWIN is the CHAIN_ID word, INO[12..24];
  - row h-2 (the next row is the last of the segment): LWIN is LWORD, the AMOUNT word INO[0..12]
    of commit-row-0, carried unchanged by the in-segment hold;
  - register segment row 0: LWIN is the CHAIN_ID word;
  - at a tx end followed by a lock segment: the tx-side lock amount limbs equal INO[0], INO[1].
LockAuth then ties these words to the signed transaction side.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.LockContent

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Extracted.LockContent

/-- A pin sel1*sel2*(x - y) = 0 with both selectors 1 forces x = y. -/
theorem pin_eq {a b x y : Int} (ha : a = 1) (hb : b = 1) (h : a * b * (x - y) = 0) : x = y := by
  subst ha; subst hb; linarith

variable {t : Trace} {segs h : Nat}

/-- Lock commit-row-0: LWIN is the segment's MINT word INO[12..24]. -/
theorem mint_word_pinned (hs : SatAll t [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11]) (s : Nat) (hT : s < t.T)
    (hsc0 : t.pp s 0 = 1) (hlock : t.main s c_SLOCKW = 1) :
    ∀ i, i < 12 → t.main (s) (5396 + i) = t.main (s) (12 + i) := by
  intro i hi; interval_cases i
  · have hg := (hs ogc0 (by simp)).row (s) hT; simp only [ogc0] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc1 (by simp)).row (s) hT; simp only [ogc1] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc2 (by simp)).row (s) hT; simp only [ogc2] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc3 (by simp)).row (s) hT; simp only [ogc3] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc4 (by simp)).row (s) hT; simp only [ogc4] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc5 (by simp)).row (s) hT; simp only [ogc5] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc6 (by simp)).row (s) hT; simp only [ogc6] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc7 (by simp)).row (s) hT; simp only [ogc7] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc8 (by simp)).row (s) hT; simp only [ogc8] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc9 (by simp)).row (s) hT; simp only [ogc9] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc10 (by simp)).row (s) hT; simp only [ogc10] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc11 (by simp)).row (s) hT; simp only [ogc11] at hg; exact pin_eq hsc0 hlock hg

/-- Lock commit-row-0: LWORD is the segment's AMOUNT word INO[0..12]. -/
theorem amount_word_origin (hs : SatAll t [ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23]) (s : Nat) (hT : s < t.T)
    (hsc0 : t.pp s 0 = 1) (hlock : t.main s c_SLOCKW = 1) :
    ∀ i, i < 12 → t.main (s) (5408 + i) = t.main (s) (0 + i) := by
  intro i hi; interval_cases i
  · have hg := (hs ogc12 (by simp)).row (s) hT; simp only [ogc12] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc13 (by simp)).row (s) hT; simp only [ogc13] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc14 (by simp)).row (s) hT; simp only [ogc14] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc15 (by simp)).row (s) hT; simp only [ogc15] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc16 (by simp)).row (s) hT; simp only [ogc16] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc17 (by simp)).row (s) hT; simp only [ogc17] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc18 (by simp)).row (s) hT; simp only [ogc18] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc19 (by simp)).row (s) hT; simp only [ogc19] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc20 (by simp)).row (s) hT; simp only [ogc20] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc21 (by simp)).row (s) hT; simp only [ogc21] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc22 (by simp)).row (s) hT; simp only [ogc22] at hg; exact pin_eq hsc0 hlock hg
  · have hg := (hs ogc23 (by simp)).row (s) hT; simp only [ogc23] at hg; exact pin_eq hsc0 hlock hg

/-- Register commit-row-0: LWIN is the segment's CHAIN_ID word INO[12..24]. -/
theorem register_chain_word_pinned (hs : SatAll t [ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, ogc30, ogc31, ogc32, ogc33, ogc34, ogc35]) (s : Nat) (hT : s < t.T)
    (hsc0 : t.pp s 0 = 1) (hreg : t.main s c_SREGW = 1) :
    ∀ i, i < 12 → t.main (s) (5396 + i) = t.main (s) (12 + i) := by
  intro i hi; interval_cases i
  · have hg := (hs ogc24 (by simp)).row (s) hT; simp only [ogc24] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc25 (by simp)).row (s) hT; simp only [ogc25] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc26 (by simp)).row (s) hT; simp only [ogc26] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc27 (by simp)).row (s) hT; simp only [ogc27] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc28 (by simp)).row (s) hT; simp only [ogc28] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc29 (by simp)).row (s) hT; simp only [ogc29] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc30 (by simp)).row (s) hT; simp only [ogc30] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc31 (by simp)).row (s) hT; simp only [ogc31] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc32 (by simp)).row (s) hT; simp only [ogc32] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc33 (by simp)).row (s) hT; simp only [ogc33] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc34 (by simp)).row (s) hT; simp only [ogc34] at hg; exact pin_eq hsc0 hreg hg
  · have hg := (hs ogc35 (by simp)).row (s) hT; simp only [ogc35] at hg; exact pin_eq hsc0 hreg hg

/-- Lock commit-row-1: LWIN is the segment's CHAIN_ID word INO[12..24]. -/
theorem chain_word_pinned (hs : SatAll t [ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47]) (s : Nat) (hT : s < t.T)
    (hsc1 : t.pp s 1 = 1) (hlock : t.main s c_SLOCKW = 1) :
    ∀ i, i < 12 → t.main (s) (5396 + i) = t.main (s) (12 + i) := by
  intro i hi; interval_cases i
  · have hg := (hs ogc36 (by simp)).row (s) hT; simp only [ogc36] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc37 (by simp)).row (s) hT; simp only [ogc37] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc38 (by simp)).row (s) hT; simp only [ogc38] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc39 (by simp)).row (s) hT; simp only [ogc39] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc40 (by simp)).row (s) hT; simp only [ogc40] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc41 (by simp)).row (s) hT; simp only [ogc41] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc42 (by simp)).row (s) hT; simp only [ogc42] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc43 (by simp)).row (s) hT; simp only [ogc43] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc44 (by simp)).row (s) hT; simp only [ogc44] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc45 (by simp)).row (s) hT; simp only [ogc45] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc46 (by simp)).row (s) hT; simp only [ogc46] at hg; exact pin_eq hsc1 hlock hg
  · have hg := (hs ogc47 (by simp)).row (s) hT; simp only [ogc47] at hg; exact pin_eq hsc1 hlock hg

/-- On the row before a lock segment's last row, LWIN is the carried LWORD. -/
theorem lexp_word_pinned (hs : SatAll t [ogc48, ogc49, ogc50, ogc51, ogc52, ogc53, ogc54, ogc55, ogc56, ogc57, ogc58, ogc59]) (s : Nat) (hT : s + 1 < t.T)
    (hnl : t.pp (s + 1) 3 = 1) (hlock : t.main s c_SLOCKW = 1) :
    ∀ i, i < 12 → t.main (s) (5396 + i) = t.main (s) (5408 + i) := by
  intro i hi; interval_cases i
  · have hg := (hs ogc48 (by simp)).interior (s) hT; simp only [ogc48] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc49 (by simp)).interior (s) hT; simp only [ogc49] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc50 (by simp)).interior (s) hT; simp only [ogc50] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc51 (by simp)).interior (s) hT; simp only [ogc51] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc52 (by simp)).interior (s) hT; simp only [ogc52] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc53 (by simp)).interior (s) hT; simp only [ogc53] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc54 (by simp)).interior (s) hT; simp only [ogc54] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc55 (by simp)).interior (s) hT; simp only [ogc55] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc56 (by simp)).interior (s) hT; simp only [ogc56] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc57 (by simp)).interior (s) hT; simp only [ogc57] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc58 (by simp)).interior (s) hT; simp only [ogc58] at hg; exact pin_eq hnl hlock hg
  · have hg := (hs ogc59 (by simp)).interior (s) hT; simp only [ogc59] at hg; exact pin_eq hnl hlock hg

/-- Inside a segment (TRANS = 1, not last row), LWORD is unchanged in every limb. -/
theorem lword_hold (hs : SatAll t [ogc60, ogc61, ogc62, ogc63, ogc64, ogc65, ogc66, ogc67, ogc68, ogc69, ogc70, ogc71])
    (r : Nat) (hT : r + 1 < t.T) (hnot : t.pp r 3 = 0) :
    ∀ i, i < 12 → t.main (r + 1) (5408 + i) = t.main r (5408 + i) := by
  intro i hi; interval_cases i
  · have hg := (hs ogc60 (by simp)).interior r hT; simp only [ogc60, hnot] at hg; linarith
  · have hg := (hs ogc61 (by simp)).interior r hT; simp only [ogc61, hnot] at hg; linarith
  · have hg := (hs ogc62 (by simp)).interior r hT; simp only [ogc62, hnot] at hg; linarith
  · have hg := (hs ogc63 (by simp)).interior r hT; simp only [ogc63, hnot] at hg; linarith
  · have hg := (hs ogc64 (by simp)).interior r hT; simp only [ogc64, hnot] at hg; linarith
  · have hg := (hs ogc65 (by simp)).interior r hT; simp only [ogc65, hnot] at hg; linarith
  · have hg := (hs ogc66 (by simp)).interior r hT; simp only [ogc66, hnot] at hg; linarith
  · have hg := (hs ogc67 (by simp)).interior r hT; simp only [ogc67, hnot] at hg; linarith
  · have hg := (hs ogc68 (by simp)).interior r hT; simp only [ogc68, hnot] at hg; linarith
  · have hg := (hs ogc69 (by simp)).interior r hT; simp only [ogc69, hnot] at hg; linarith
  · have hg := (hs ogc70 (by simp)).interior r hT; simp only [ogc70, hnot] at hg; linarith
  · have hg := (hs ogc71 (by simp)).interior r hT; simp only [ogc71, hnot] at hg; linarith

/-- LWORD is constant from the segment's first row to its second-to-last row. -/
theorem lword_const (L : Layout segs h t.pp)
    (hs : SatAll t [ogc60, ogc61, ogc62, ogc63, ogc64, ogc65, ogc66, ogc67, ogc68, ogc69, ogc70, ogc71])
    (s : Nat) (hsh : s % h = 0) (hreal : s + h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, s ≤ r → r ≤ s + h - 2 → ∀ i, i < 12 → t.main r (5408 + i) = t.main s (5408 + i) := by
  have h2 := L.two_le
  intro r hsr hr
  induction r with
  | zero => have : s = 0 := by omega
            subst this; intros; rfl
  | succ k ih =>
    by_cases hk : s ≤ k
    · have hkb : k + 1 ≤ s + h - 2 := hr
      have hnot : t.pp k 3 = 0 := by
        rw [L.smlast]; simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro _;
        have : k % h = k - s := by
          obtain ⟨d, hd⟩ : ∃ d, k = s + d := ⟨k - s, by omega⟩
          subst hd
          rw [Nat.add_mod, hsh, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
        omega
      intro i hi
      rw [lword_hold hs k (by omega) hnot i hi]; exact ih hk (by omega) i hi
    · have : s = k + 1 := by omega
      subst this; intros; rfl

/-- The three words LK2D folds on a lock segment are its mint, chain_id and amount words. -/
theorem lock_segment_words (L : Layout segs h t.pp)
    (hs : SatAll t [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11,
                    ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23,
                    ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47,
                    ogc48, ogc49, ogc50, ogc51, ogc52, ogc53, ogc54, ogc55, ogc56, ogc57, ogc58, ogc59,
                    ogc60, ogc61, ogc62, ogc63, ogc64, ogc65, ogc66, ogc67, ogc68, ogc69, ogc70, ogc71])
    (s : Nat) (hsh : s % h = 0) (hreal : s + h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hlock0 : t.main s c_SLOCKW = 1) (hlock1 : t.main (s + 1) c_SLOCKW = 1) (hlock2 : t.main (s + h - 2) c_SLOCKW = 1) :
    (∀ i, i < 12 → t.main s (5396 + i) = t.main s (12 + i)) ∧
    (∀ i, i < 12 → t.main (s + 1) (5396 + i) = t.main (s + 1) (12 + i)) ∧
    (∀ i, i < 12 → t.main (s + h - 2) (5396 + i) = t.main s i) := by
  have h2 := L.two_le
  have sub : ∀ gs : List Gate, (∀ g, g ∈ gs → g ∈ [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11,
                    ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23,
                    ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47,
                    ogc48, ogc49, ogc50, ogc51, ogc52, ogc53, ogc54, ogc55, ogc56, ogc57, ogc58, ogc59,
                    ogc60, ogc61, ogc62, ogc63, ogc64, ogc65, ogc66, ogc67, ogc68, ogc69, ogc70, ogc71]) → SatAll t gs :=
    fun gs hsub g hg => hs g (hsub g hg)
  have hsc0 : t.pp s 0 = 1 := by rw [L.sc0]; simp [hsh]; omega
  have hsc1 : t.pp (s + 1) 1 = 1 := by
    rw [L.sc1]; have : (s + 1) % h = 1 := by rw [Nat.add_mod, hsh, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp [this]; omega
  have hnl : t.pp (s + h - 2 + 1) 3 = 1 := by
    rw [L.smlast]; have e : s + h - 2 + 1 = s + (h - 1) := by omega
    have : (s + (h - 1)) % h = h - 1 := by rw [Nat.add_mod, hsh, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e]; simp [this]; omega
  have hsT : s < t.T := by omega
  have hs1T : s + 1 < t.T := by omega
  have hs2T : s + h - 2 + 1 < t.T := by omega
  have hA : SatAll t [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11] :=
    sub _ (by intro g hg; simp at hg; rcases hg with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h])
  have hB : SatAll t [ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23] :=
    sub _ (by intro g hg; simp at hg; rcases hg with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h])
  have hC : SatAll t [ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47] :=
    sub _ (by intro g hg; simp at hg; rcases hg with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h])
  have hD : SatAll t [ogc48, ogc49, ogc50, ogc51, ogc52, ogc53, ogc54, ogc55, ogc56, ogc57, ogc58, ogc59] :=
    sub _ (by intro g hg; simp at hg; rcases hg with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h])
  have hE : SatAll t [ogc60, ogc61, ogc62, ogc63, ogc64, ogc65, ogc66, ogc67, ogc68, ogc69, ogc70, ogc71] :=
    sub _ (by intro g hg; simp at hg; rcases hg with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h])
  refine ⟨mint_word_pinned hA s hsT hsc0 hlock0, chain_word_pinned hC (s + 1) hs1T hsc1 hlock1, ?_⟩
  intro i hi
  have hw := lexp_word_pinned hD (s + h - 2) hs2T hnl hlock2 i hi
  have hc := lword_const L hE s hsh hreal hT (s + h - 2) (by omega) le_rfl i hi
  have ho := amount_word_origin hB s hsT hsc0 hlock0 i hi
  rw [hw, hc, ho, Nat.zero_add]

/-- At a tx end before a lock segment, the tx-side lock amount limbs equal INO[0], INO[1]. -/
theorem lka_tied (hs : SatAll t [ogc72, ogc73]) (e : Nat) (hT : e + 1 < t.T)
    (hlast : t.pp e 3 = 1) (hlock : t.main (e + 1) c_SLOCKW = 1) :
    t.main e c_LKA = t.main (e + 1) c_INO ∧ t.main e c_LKA_1 = t.main (e + 1) c_INO_1 := by
  have h72 := (hs ogc72 (by simp)).interior e hT
  have h73 := (hs ogc73 (by simp)).interior e hT
  simp only [ogc72, ogc73, hlast, hlock] at h72 h73
  constructor <;> linarith

end Specie.Machines.LockContent
