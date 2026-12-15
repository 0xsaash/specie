import Specie.Gen.ExtractedDigFold
import Specie.Gen.ExtractedAnyDel
import Specie.Machines.TraceSemantics
import Specie.Machines.LockAuth
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
The tx digest is an MD-fold over the CPERM words of the SDIGFOLD rows (authorization, part 2).

The digest the signer commits to is folded in row order over those words, seeded by DIGIN at
the tx's reset row. It is derived from the extracted `dig_fold` gates
(`Specie.Gen.ExtractedDigFold`) under `Sat`, with the Poseidon2 block as the premise
`DigPermFaithful`. Composed with `LockAuth.lock_words_authorized`, every executed lock word lies
inside the signed digest.
Column map: 2977..2988 DIGIN; 2989..3000 DIGACC; 3192..3203 DIGPERM out; 3431..3442 CPERM;
3443 SDIGFOLD; 3444 SDIGRST.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000

namespace Specie.Machines.DigFold

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Extracted.DigFold Specie.Machines.LockAuth

/-- Every gate of the `dig_fold` region. -/
def digGates : List Gate := [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23, ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, ogc30, ogc31, ogc32, ogc33, ogc34, ogc35, ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47]

/-- Premise: the DIGPERM output word is `P DIGIN CPERM` on every row. -/
def DigPermFaithful (t : Trace) (P : Word → Word → Word) : Prop :=
  ∀ r, r < t.T → word t r 3192 = P (word t r 2977) (word t r 3431)

variable {t : Trace} {P : Word → Word → Word}

/-- The CPERM words of the SDIGFOLD rows in `[a, r)`, in row order. -/
def digList (t : Trace) (a : Nat) : Nat → List Word
  | 0 => []
  | r + 1 => digList t a r ++ (if a ≤ r ∧ t.main r c_SDIGFOLD ≠ 0 then [word t r 3431] else [])

/-- Off a reset row, the mux gives DIGIN = DIGACC. -/
theorem digin_off_reset (hs : SatAll t digGates) (r : Nat) (hT : r < t.T) (hrst : t.main r c_SDIGRST = 0) :
    word t r 2977 = word t r 2989 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs ogc0 (by simp [digGates])).row r hT; simp only [ogc0, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc1 (by simp [digGates])).row r hT; simp only [ogc1, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc2 (by simp [digGates])).row r hT; simp only [ogc2, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc3 (by simp [digGates])).row r hT; simp only [ogc3, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc4 (by simp [digGates])).row r hT; simp only [ogc4, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc5 (by simp [digGates])).row r hT; simp only [ogc5, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc6 (by simp [digGates])).row r hT; simp only [ogc6, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc7 (by simp [digGates])).row r hT; simp only [ogc7, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc8 (by simp [digGates])).row r hT; simp only [ogc8, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc9 (by simp [digGates])).row r hT; simp only [ogc9, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc10 (by simp [digGates])).row r hT; simp only [ogc10, hrst] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc11 (by simp [digGates])).row r hT; simp only [ogc11, hrst] at hg; simp at hg ⊢ <;> linarith

/-- On a fold row, DIGACC of the next row is the DIGPERM output. -/
theorem digacc_advance (hs : SatAll t digGates) (r : Nat) (hT : r + 1 < t.T) (hf : t.main r c_SDIGFOLD ≠ 0) :
    word t (r + 1) 2989 = word t r 3192 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs ogc36 (by simp [digGates])).interior r hT; simp only [ogc36] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc37 (by simp [digGates])).interior r hT; simp only [ogc37] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc38 (by simp [digGates])).interior r hT; simp only [ogc38] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc39 (by simp [digGates])).interior r hT; simp only [ogc39] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc40 (by simp [digGates])).interior r hT; simp only [ogc40] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc41 (by simp [digGates])).interior r hT; simp only [ogc41] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc42 (by simp [digGates])).interior r hT; simp only [ogc42] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc43 (by simp [digGates])).interior r hT; simp only [ogc43] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc44 (by simp [digGates])).interior r hT; simp only [ogc44] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc45 (by simp [digGates])).interior r hT; simp only [ogc45] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc46 (by simp [digGates])).interior r hT; simp only [ogc46] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith
  · have hg := (hs ogc47 (by simp [digGates])).interior r hT; simp only [ogc47] at hg; simp at hg; rcases hg with h | h; exact absurd h hf; simp at h ⊢ <;> linarith

/-- Off a fold row, DIGACC is held. -/
theorem digacc_hold (hs : SatAll t digGates) (r : Nat) (hT : r + 1 < t.T) (hf : t.main r c_SDIGFOLD = 0) :
    word t (r + 1) 2989 = word t r 2989 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs ogc24 (by simp [digGates])).interior r hT; simp only [ogc24, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc25 (by simp [digGates])).interior r hT; simp only [ogc25, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc26 (by simp [digGates])).interior r hT; simp only [ogc26, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc27 (by simp [digGates])).interior r hT; simp only [ogc27, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc28 (by simp [digGates])).interior r hT; simp only [ogc28, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc29 (by simp [digGates])).interior r hT; simp only [ogc29, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc30 (by simp [digGates])).interior r hT; simp only [ogc30, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc31 (by simp [digGates])).interior r hT; simp only [ogc31, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc32 (by simp [digGates])).interior r hT; simp only [ogc32, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc33 (by simp [digGates])).interior r hT; simp only [ogc33, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc34 (by simp [digGates])).interior r hT; simp only [ogc34, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc35 (by simp [digGates])).interior r hT; simp only [ogc35, hf] at hg; simp at hg ⊢ <;> linarith

/-- DIGACC is the fold of `P` over the window's CPERM words, seeded by DIGIN at the reset row. -/
theorem digacc_model (F : DigPermFaithful t P) (hs : SatAll t digGates) (a : Nat)
    (hfa : t.main a c_SDIGFOLD ≠ 0) :
    ∀ r, a < r → r < t.T → (∀ q, a < q → q < r → t.main q c_SDIGRST = 0) →
      word t r 2989 = (digList t a r).foldl P (word t a 2977) := by
  intro r har
  induction r with
  | zero => intro; omega
  | succ r ih =>
    intro hT hnorst
    by_cases hra : a = r
    · subst hra
      have hpre : digList t a a = [] := by
        have : ∀ m, m ≤ a → digList t a m = [] := by
          intro m; induction m with
          | zero => intro; rfl
          | succ m ihm => intro hm; simp only [digList]; rw [ihm (by omega)]; simp; omega
        exact this a le_rfl
      simp only [digList, hpre, hfa, le_refl, true_and, ne_eq, not_false_eq_true, if_true, List.nil_append,
        List.foldl_cons, List.foldl_nil]
      rw [digacc_advance hs a hT hfa, F a (by omega)]
    · have har' : a < r := by omega
      have ihr := ih har' (by omega) (fun q h1 h2 => hnorst q h1 (by omega))
      simp only [digList]
      by_cases hf : t.main r c_SDIGFOLD = 0
      · simp only [hf, ne_eq, not_true_eq_false, and_false, if_false, List.append_nil]
        rw [digacc_hold hs r hT hf, ihr]
      · simp only [hf, ne_eq, not_false_eq_true, and_true, if_pos (show a ≤ r by omega), foldl_append_single]
        rw [digacc_advance hs r hT hf, F r (by omega), digin_off_reset hs r (by omega) (hnorst r har' (by omega)), ihr]

/-- A word of the tx-side lock list is the CPERM word of some SLF row. -/
theorem txList_mem (w : Word) : ∀ m, w ∈ txList t m → ∃ f, f < m ∧ t.main f c_SLF ≠ 0 ∧ w = word t f 3431 := by
  intro m; induction m with
  | zero => intro h; simp [txList] at h
  | succ k ih =>
    intro h; simp only [txList, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨f, hf, hs, hw⟩ := ih h; exact ⟨f, by omega, hs, hw⟩
    · by_cases hk : t.main k c_SLF = 0
      · simp [hk] at h
      · simp [hk] at h; exact ⟨k, by omega, hk, h⟩

/-- A fold row's CPERM word is in the dig list of every window containing it. -/
theorem digList_mem (f a : Nat) (haf : a ≤ f) (hf : t.main f c_SDIGFOLD ≠ 0) :
    ∀ r, f < r → word t f 3431 ∈ digList t a r := by
  intro r hr; induction r with
  | zero => omega
  | succ k ih =>
    simp only [digList]
    by_cases hk : f < k
    · exact List.mem_append_left _ (ih hk)
    · have : f = k := by omega
      subst this; simp [haf, hf]

/-- An SLF row is an SDIGFOLD row, given the nonnegativity of the v1 term. -/
theorem slf_row_is_fold_row (hg : Sat t Specie.Extracted.AnyDel.ogc1) (r : Nat) (hT : r < t.T)
    (hslf : t.main r c_SLF ≠ 0) (hslf01 : t.main r c_SLF = 0 ∨ t.main r c_SLF = 1)
    (hnn : 0 ≤ t.pp r 1 * (t.main r c_DEL + t.main r c_OUT * t.main r c_ANYDEL)) : t.main r c_SDIGFOLD ≠ 0 := by
  have h := hg.row r hT; simp only [Specie.Extracted.AnyDel.ogc1] at h
  rcases hslf01 with h0 | h1
  · exact absurd h0 hslf
  · rw [h1] at h; intro hz; rw [hz] at h; linarith

/-- Every windowed lock-list word is among the words the signed digest folds. -/
theorem lock_word_in_signed_digest (F : DigPermFaithful t P) (hs : SatAll t digGates)
    (hg1 : Sat t Specie.Extracted.AnyDel.ogc1)
    (hslf01 : ∀ f, f < t.T → t.main f c_SLF = 0 ∨ t.main f c_SLF = 1)
    (hnn : ∀ f, f < t.T → 0 ≤ t.pp f 1 * (t.main f c_DEL + t.main f c_OUT * t.main f c_ANYDEL))
    (a r : Nat) (har : a < r) (hrT : r < t.T) (hfa : t.main a c_SDIGFOLD ≠ 0) (hnorst : ∀ q, a < q → q < r → t.main q c_SDIGRST = 0)
    (w : Word) (m : Nat) (hw : w ∈ txList t m)
    (hwin : ∀ f, f < m → t.main f c_SLF ≠ 0 → w = word t f 3431 → a ≤ f ∧ f < r) :
    w ∈ digList t a r ∧ word t r 2989 = (digList t a r).foldl P (word t a 2977) := by
  obtain ⟨f, hfm, hslf, rfl⟩ := txList_mem w m hw
  obtain ⟨haf, hfr⟩ := hwin f hfm hslf rfl
  refine ⟨digList_mem f a haf (slf_row_is_fold_row hg1 f (by omega) hslf (hslf01 f (by omega)) (hnn f (by omega))) r hfr, ?_⟩
  exact digacc_model F hs a hfa r har hrT hnorst

end Specie.Machines.DigFold
