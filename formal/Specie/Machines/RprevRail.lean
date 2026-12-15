import Specie.Gen.ExtractedMerkleRails
import Specie.Gen.ExtractedOpStructure
import Specie.Machines.StateRail
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
R_prev rail: every active state-changing segment (delete, insert, matured coinbase) proves
its slot against the block's entering root R (public inputs 0..11), not only the running root.
A third rail RPNODE is seeded on commit-row-1 with the spent leaf's commitment for a delete, or zero
for an insert or matured coinbase (the slot is empty in R). It folds up the same slot path as the
running-root rails, with its own siblings, and is welded to R on the segment's last row.
So a delete spends a leaf that is in R and an insert fills a slot that is empty in R, independent
of the order of the block's other operations; the running root carries the intra-block dependency.
Built from the Merkle-rail and op-structure extractions, assuming the compression perm is faithful.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 8000000

namespace Specie.Machines.RprevRail

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Machines.LockAuth Specie.Machines.StateRail

/-- The extracted gate constraints of the R_prev rail, satisfied on every row of the trace. -/
structure RpSat (t : Trace) : Prop where
  adv : SatAll t [Specie.Extracted.Rails.ogc12, Specie.Extracted.Rails.ogc13, Specie.Extracted.Rails.ogc14, Specie.Extracted.Rails.ogc15, Specie.Extracted.Rails.ogc16, Specie.Extracted.Rails.ogc17, Specie.Extracted.Rails.ogc18, Specie.Extracted.Rails.ogc19, Specie.Extracted.Rails.ogc20, Specie.Extracted.Rails.ogc21, Specie.Extracted.Rails.ogc22, Specie.Extracted.Rails.ogc23]
  seed : SatAll t [Specie.Extracted.Rails.ogc24, Specie.Extracted.Rails.ogc25, Specie.Extracted.Rails.ogc26, Specie.Extracted.Rails.ogc27, Specie.Extracted.Rails.ogc28, Specie.Extracted.Rails.ogc29, Specie.Extracted.Rails.ogc30, Specie.Extracted.Rails.ogc31, Specie.Extracted.Rails.ogc32, Specie.Extracted.Rails.ogc33, Specie.Extracted.Rails.ogc34, Specie.Extracted.Rails.ogc35]
  lo : SatAll t [Specie.Extracted.Rails.ogc48, Specie.Extracted.Rails.ogc49, Specie.Extracted.Rails.ogc50, Specie.Extracted.Rails.ogc51, Specie.Extracted.Rails.ogc52, Specie.Extracted.Rails.ogc53, Specie.Extracted.Rails.ogc54, Specie.Extracted.Rails.ogc55, Specie.Extracted.Rails.ogc56, Specie.Extracted.Rails.ogc57, Specie.Extracted.Rails.ogc58, Specie.Extracted.Rails.ogc59]
  hi : SatAll t [Specie.Extracted.Rails.ogc60, Specie.Extracted.Rails.ogc61, Specie.Extracted.Rails.ogc62, Specie.Extracted.Rails.ogc63, Specie.Extracted.Rails.ogc64, Specie.Extracted.Rails.ogc65, Specie.Extracted.Rails.ogc66, Specie.Extracted.Rails.ogc67, Specie.Extracted.Rails.ogc68, Specie.Extracted.Rails.ogc69, Specie.Extracted.Rails.ogc70, Specie.Extracted.Rails.ogc71]
  weld : SatAll t [Specie.Extracted.OpStructure.ogc142, Specie.Extracted.OpStructure.ogc143, Specie.Extracted.OpStructure.ogc144, Specie.Extracted.OpStructure.ogc145, Specie.Extracted.OpStructure.ogc146, Specie.Extracted.OpStructure.ogc147, Specie.Extracted.OpStructure.ogc148, Specie.Extracted.OpStructure.ogc149, Specie.Extracted.OpStructure.ogc150, Specie.Extracted.OpStructure.ogc151, Specie.Extracted.OpStructure.ogc152, Specie.Extracted.OpStructure.ogc153]

/-- Premise: the R_prev perm's output is the compression function of its wired inputs. -/
def RpPermFaithful (t : Trace) (P : Word → Word → Word) : Prop :=
  ∀ r, r < t.T → word t r 1269 = P (word t r 1054) (word t r 1066)

variable {t : Trace} {segs h : Nat} {P : Word → Word → Word}

def rpSibs (t : Trace) (j h k : Nat) : Word := word t (j * h + 2 + k) 1042
def rpLeaf (t : Trace) (j h : Nat) : Word := word t (j * h + 2) 1030

theorem rp_inputs_ordered (hs : RpSat t) (r : Nat) (hT : r < t.T) (hsm : t.pp r 2 = 1) :
    word t r 1054 = orderL (t.main r c_BIT) (word t r 1030) (word t r 1042) ∧
    word t r 1066 = orderR (t.main r c_BIT) (word t r 1030) (word t r 1042) := by
  constructor
  · funext i; simp only [word, orderL]; fin_cases i
    · have hg := (hs.lo Specie.Extracted.Rails.ogc48 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc48, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc49 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc49, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc50 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc50, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc51 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc51, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc52 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc52, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc53 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc53, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc54 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc54, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc55 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc55, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc56 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc56, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc57 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc57, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc58 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc58, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.lo Specie.Extracted.Rails.ogc59 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc59, hsm] at hg; simp at hg ⊢ <;> linarith
  · funext i; simp only [word, orderR]; fin_cases i
    · have hg := (hs.hi Specie.Extracted.Rails.ogc60 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc60, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc61 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc61, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc62 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc62, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc63 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc63, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc64 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc64, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc65 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc65, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc66 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc66, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc67 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc67, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc68 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc68, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc69 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc69, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc70 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc70, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.hi Specie.Extracted.Rails.ogc71 (by simp)).row r hT; simp only [Specie.Extracted.Rails.ogc71, hsm] at hg; simp at hg ⊢ <;> linarith

theorem rp_advance (hs : RpSat t) (r : Nat) (hT : r + 1 < t.T) (hsm : t.pp r 2 = 1) (hnl : t.pp r 3 = 0) :
    word t (r + 1) 1030 = word t r 1269 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.adv Specie.Extracted.Rails.ogc12 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc12, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc13 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc13, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc14 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc14, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc15 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc15, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc16 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc16, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc17 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc17, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc18 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc18, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc19 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc19, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc20 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc20, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc21 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc21, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc22 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc22, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.adv Specie.Extracted.Rails.ogc23 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc23, hsm, hnl] at hg; simp at hg ⊢ <;> linarith

theorem rp_leaf_seed (hs : RpSat t) (r : Nat) (hT : r + 1 < t.T) (hc1 : t.pp r 1 = 1) :
    word t (r + 1) 1030 = (fun i : Fin 12 => t.main r c_DCM1 * t.main r c_ISACT * t.main r (263 + i)) := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.seed Specie.Extracted.Rails.ogc24 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc24, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc25 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc25, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc26 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc26, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc27 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc27, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc28 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc28, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc29 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc29, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc30 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc30, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc31 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc31, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc32 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc32, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc33 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc33, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc34 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc34, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed Specie.Extracted.Rails.ogc35 (by simp)).interior r hT; simp only [Specie.Extracted.Rails.ogc35, hc1] at hg; simp at hg ⊢ <;> linarith

/-- On a state-changing segment's last row the rail's root equals the block's entering root R. -/
theorem rp_weld (hs : RpSat t) (r : Nat) (hT : r < t.T) (hl : t.pp r 3 = 1)
    (hop : t.main r c_DEL + t.main r c_INS + t.main r c_MAT ≠ 0) :
    word t r 1269 = (fun i : Fin 12 => t.pub_ i) := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc142 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc142, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc143 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc143, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc144 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc144, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc145 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc145, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc146 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc146, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc147 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc147, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc148 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc148, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc149 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc149, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc150 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc150, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc151 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc151, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc152 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc152, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith
  · have hg := (hs.weld Specie.Extracted.OpStructure.ogc153 (by simp)).row r hT; simp only [Specie.Extracted.OpStructure.ogc153, hl] at hg; simp at hg; rcases hg with h | h; exact absurd (by linarith) hop; simp at h ⊢ <;> linarith

/-- The R_prev rail follows the same slot path bits as the running-root rails. -/
theorem rp_follows_path (L : Layout segs h t.pp) (F : RpPermFaithful t P) (hs : RpSat t) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ k, k ≤ h - 3 → word t (j * h + 2 + k) 1030 = pathRoot P (rpLeaf t j h) (rpSibs t j h) (bits t j h) k := by
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have po := ih (by omega)
    have hsm : t.pp (j * h + 2 + k) 2 = 1 := by rw [L.sm]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp [hmod (2 + k) (by omega)]; omega
    have hnl : t.pp (j * h + 2 + k) 3 = 0 := by rw [L.smlast]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp [hmod (2 + k) (by omega)]; omega
    obtain ⟨i1, i2⟩ := rp_inputs_ordered hs (j * h + 2 + k) (by omega) hsm
    have a1 := rp_advance hs (j * h + 2 + k) (by omega) hsm hnl
    rw [show j * h + 2 + (k + 1) = j * h + 2 + k + 1 by omega]
    simp only [pathRoot, rpSibs, bits]
    rw [a1, F _ (by omega), i1, i2, po]

/-- Every state-changing segment's leaf is read consistently against the entering root R. -/
theorem consistent_read (L : Layout segs h t.pp) (F : RpPermFaithful t P) (hs : RpSat t) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hop : t.main (j * h + h - 1) c_DEL + t.main (j * h + h - 1) c_INS + t.main (j * h + h - 1) c_MAT ≠ 0) :
    pathRoot P (rpLeaf t j h) (rpSibs t j h) (bits t j h) (h - 2) = (fun i : Fin 12 => t.pub_ i) ∧
    rpLeaf t j h = (fun i : Fin 12 => t.main (j * h + 1) c_DCM1 * t.main (j * h + 1) c_ISACT * t.main (j * h + 1) (263 + i)) := by
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hl : t.pp (j * h + h - 1) 3 = 1 := by rw [L.smlast]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp [hmod (h - 1) (by omega)]; omega
  have hsm : t.pp (j * h + h - 1) 2 = 1 := by rw [L.sm]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp [hmod (h - 1) (by omega)]; omega
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by rw [L.sc1]; simp [hmod 1 (by omega)]; omega
  constructor
  · have po := rp_follows_path L F hs h3 j hj hT (h - 3) le_rfl
    have e : j * h + 2 + (h - 3) = j * h + h - 1 := by omega
    rw [e] at po
    obtain ⟨i1, i2⟩ := rp_inputs_ordered hs (j * h + h - 1) (by omega) hsm
    have hw := rp_weld hs (j * h + h - 1) (by omega) hl hop
    rw [show h - 2 = (h - 3) + 1 by omega]; simp only [pathRoot, rpSibs, bits]; rw [e]
    rw [← hw, F _ (by omega), i1, i2, po]
  · simp only [rpLeaf]; rw [show j * h + 2 = j * h + 1 + 1 by omega]; exact rp_leaf_seed hs (j * h + 1) (by omega) hsc1

end Specie.Machines.RprevRail
