import Specie.Gen.AirColumns
import Specie.Gen.ExtractedBatchMsg
import Specie.Machines.SigState
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Batch side of the message-digest weld in the composed signature AIR.
From the machine-extracted `batch_msg_set` gates (accumulator seed, hold, IS_REAL-gated advance
on message-done rows, the bind to `msg_digest`, IS_REAL booleanity and its in-group hold) and
the batch's preprocessed group layout (groups of 256 rows, message done at local row 127, last
path row at local 148), proves that `msg_digest` is the fold, over the real groups in order, of
each group's sponge message. Because IS_REAL is constant within a group, the root fold and the
message fold enumerate the same groups. `BatchMsgs` and `SigLayout` are thereby derived, and
`v1_input_authenticated_batch` states input authentication with the batch side derived.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace Specie.Machines.SigState

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth

variable {t : Trace} {P : Word → Word → Word}

def mseedGates : List Gate := [Specie.Extracted.BatchMsg.ogc0, Specie.Extracted.BatchMsg.ogc1, Specie.Extracted.BatchMsg.ogc2, Specie.Extracted.BatchMsg.ogc3, Specie.Extracted.BatchMsg.ogc4, Specie.Extracted.BatchMsg.ogc5, Specie.Extracted.BatchMsg.ogc6, Specie.Extracted.BatchMsg.ogc7, Specie.Extracted.BatchMsg.ogc8, Specie.Extracted.BatchMsg.ogc9, Specie.Extracted.BatchMsg.ogc10, Specie.Extracted.BatchMsg.ogc11]
def mholdGates : List Gate := [Specie.Extracted.BatchMsg.ogc12, Specie.Extracted.BatchMsg.ogc13, Specie.Extracted.BatchMsg.ogc14, Specie.Extracted.BatchMsg.ogc15, Specie.Extracted.BatchMsg.ogc16, Specie.Extracted.BatchMsg.ogc17, Specie.Extracted.BatchMsg.ogc18, Specie.Extracted.BatchMsg.ogc19, Specie.Extracted.BatchMsg.ogc20, Specie.Extracted.BatchMsg.ogc21, Specie.Extracted.BatchMsg.ogc22, Specie.Extracted.BatchMsg.ogc23]
def madvGates : List Gate := [Specie.Extracted.BatchMsg.ogc36, Specie.Extracted.BatchMsg.ogc37, Specie.Extracted.BatchMsg.ogc38, Specie.Extracted.BatchMsg.ogc39, Specie.Extracted.BatchMsg.ogc40, Specie.Extracted.BatchMsg.ogc41, Specie.Extracted.BatchMsg.ogc42, Specie.Extracted.BatchMsg.ogc43, Specie.Extracted.BatchMsg.ogc44, Specie.Extracted.BatchMsg.ogc45, Specie.Extracted.BatchMsg.ogc46, Specie.Extracted.BatchMsg.ogc47]
def mbindGates : List Gate := [Specie.Extracted.BatchMsg.ogc62, Specie.Extracted.BatchMsg.ogc63, Specie.Extracted.BatchMsg.ogc64, Specie.Extracted.BatchMsg.ogc65, Specie.Extracted.BatchMsg.ogc66, Specie.Extracted.BatchMsg.ogc67, Specie.Extracted.BatchMsg.ogc68, Specie.Extracted.BatchMsg.ogc69, Specie.Extracted.BatchMsg.ogc70, Specie.Extracted.BatchMsg.ogc71, Specie.Extracted.BatchMsg.ogc72, Specie.Extracted.BatchMsg.ogc73]

/-- The `batch_msg_set` gates this module reads, satisfied over ℤ. -/
structure MsdSat (t : Trace) : Prop where
  seed : SatAll t mseedGates
  hold : SatAll t mholdGates
  adv : SatAll t madvGates
  bind : SatAll t mbindGates
  glink : Sat t Specie.Extracted.BatchMsg.ogc48
  irbool : Sat t Specie.Extracted.BatchMsg.ogc61

/-- Premise fixed by the verifying key: the batch's preprocessed layout of n ≥ 1 groups of 256 rows. -/
structure BatchLayout (t : Trace) (n : Nat) : Prop where
  n_pos : 0 < n
  rows : n * 256 ≤ t.T
  msgdone : ∀ r, t.pp r 53 = if r < n * 256 ∧ r % 256 = 127 then 1 else 0
  last : ∀ r, t.pp r 58 = if r < n * 256 ∧ r % 256 = 148 then 1 else 0
  glink : ∀ r, t.pp r 55 = if r < n * 256 ∧ r % 256 ≠ 255 then 1 else 0
  msdbind : ∀ r, t.pp r 54 = if r = (n - 1) * 256 + 127 then 1 else 0
  rsdbind : ∀ r, t.pp r 62 = if r = (n - 1) * 256 + 148 then 1 else 0

/-- Premise: on every row the message-set permutation output is `P` of accumulator and message. -/
def MsdPermFaithful (t : Trace) (P : Word → Word → Word) : Prop :=
  ∀ r, r < t.T → word t r c_MB_MSDP_191 = P (word t r c_MB_MSDL) (word t r c_MB_MSP_191)

theorem ir01 (hs : MsdSat t) (r : Nat) (hT : r < t.T) : t.main r c_MB_IS_REAL = 0 ∨ t.main r c_MB_IS_REAL = 1 := by
  have h := hs.irbool.row r hT; simp only [Specie.Extracted.BatchMsg.ogc61] at h
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · right; linarith

theorem ir_link (hs : MsdSat t) (r : Nat) (hT : r + 1 < t.T) (hg : t.pp r 55 = 1) : t.main (r + 1) c_MB_IS_REAL = t.main r c_MB_IS_REAL := by
  have h := hs.glink.interior r hT; simp only [Specie.Extracted.BatchMsg.ogc48, hg] at h; linarith

theorem ir_group_const (hs : MsdSat t) (BL : BatchLayout t n) (g : Nat) (hg : g < n) :
    ∀ k, k ≤ 255 → t.main (g * 256 + k) c_MB_IS_REAL = t.main (g * 256) c_MB_IS_REAL := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
    have hmod : (g * 256 + k) % 256 = k := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hg55 : t.pp (g * 256 + k) 55 = 1 := by rw [BL.glink]; rw [if_pos ⟨by omega, by omega⟩]
    have hT : g * 256 + k + 1 < t.T := by have := BL.rows; omega
    rw [show g * 256 + (k + 1) = g * 256 + k + 1 by omega, ir_link hs (g * 256 + k) hT hg55]; exact ih (by omega)

/-- The message fold gate: a message-done row of a real group. -/
def mgate (t : Trace) (r : Nat) : Int := t.pp r 53 * t.main r c_MB_IS_REAL
/-- The real groups' message-done rows strictly before row `r`, in group order. -/
def msgRows (t : Trace) : Nat → List Nat
  | 0 => []
  | r + 1 => msgRows t r ++ (if mgate t r = 0 then [] else [r])
/-- A group's sponge message: the sponge output on its message-done row. -/
def sigMsgAt (t : Trace) (q : Nat) : Word := word t q c_MB_MSP_191

theorem mgate_ne (BL : BatchLayout t n) (hs : MsdSat t) (r : Nat) (hT : r < t.T) (hg : mgate t r ≠ 0) : t.pp r 53 = 1 ∧ t.main r c_MB_IS_REAL = 1 := by
  have h1 : t.pp r 53 = 1 := by
    rw [BL.msgdone]; split
    · rfl
    · exfalso; apply hg; simp only [mgate]; rw [BL.msgdone]; simp [*]
  refine ⟨h1, ?_⟩
  rcases ir01 hs r hT with h | h
  · exact absurd (by simp [mgate, h]) hg
  · exact h

theorem msd_advance (hs : MsdSat t) (BL : BatchLayout t n) (r : Nat) (hT : r + 1 < t.T) (hg : mgate t r ≠ 0) :
    word t (r + 1) c_MB_MSDL = word t r c_MB_MSDP_191 := by
  obtain ⟨hl, hir⟩ := mgate_ne BL hs r (by omega) hg
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc36 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc36, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc37 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc37, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc38 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc38, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc39 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc39, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc40 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc40, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc41 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc41, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc42 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc42, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc43 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc43, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc44 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc44, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc45 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc45, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc46 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc46, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc47 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc47, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
theorem msd_hold (hs : MsdSat t) (BL : BatchLayout t n) (r : Nat) (hT : r + 1 < t.T) (hg : mgate t r = 0) :
    word t (r + 1) c_MB_MSDL = word t r c_MB_MSDL := by
  have h53 : t.pp r 53 = 0 ∨ t.pp r 53 = 1 := by rw [BL.msgdone]; split <;> simp
  have hcases : t.pp r 53 = 0 ∨ (t.pp r 53 = 1 ∧ t.main r c_MB_IS_REAL = 0) := by
    rcases h53 with h | h
    · exact Or.inl h
    · right; refine ⟨h, ?_⟩; simp only [mgate, h, one_mul] at hg; exact hg
  rcases hcases with hl | ⟨hl, hir⟩
  · funext i; simp only [word]; fin_cases i
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc12 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc12, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc13 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc13, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc14 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc14, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc15 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc15, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc16 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc16, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc17 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc17, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc18 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc18, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc19 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc19, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc20 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc20, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc21 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc21, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc22 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc22, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.BatchMsg.ogc23 (by simp [mholdGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc23, hl] at hg'; simp at hg' ⊢ <;> linarith
  · funext i; simp only [word]; fin_cases i
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc36 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc36, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc37 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc37, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc38 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc38, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc39 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc39, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc40 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc40, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc41 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc41, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc42 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc42, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc43 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc43, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc44 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc44, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc45 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc45, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc46 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc46, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.BatchMsg.ogc47 (by simp [madvGates])).interior r hT; simp only [Specie.Extracted.BatchMsg.ogc47, hl, hir] at hg'; simp at hg' ⊢ <;> linarith

/-- The accumulator is the fold of the messages of the real groups before row `r`. -/
theorem msd_model (F : MsdPermFaithful t P) (hs : MsdSat t) (BL : BatchLayout t n) :
    ∀ r, r < t.T → word t r c_MB_MSDL = ((msgRows t r).map (sigMsgAt t)).foldl P ZERO := by
  intro r
  induction r with
  | zero =>
    intro hT; funext i; simp only [msgRows, List.map_nil, List.foldl_nil, ZERO, word]; fin_cases i
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc0 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc0, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc1 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc1, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc2 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc2, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc3 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc3, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc4 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc4, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc5 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc5, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc6 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc6, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc7 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc7, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc8 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc8, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc9 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc9, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc10 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc10, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.BatchMsg.ogc11 (by simp [mseedGates])).row 0 hT; simp only [Specie.Extracted.BatchMsg.ogc11, first_zero] at hg; simp at hg ⊢ <;> linarith
  | succ r ih =>
    intro hT
    have ihr := ih (by omega)
    simp only [msgRows]
    by_cases hg : mgate t r = 0
    · simp only [hg, if_true, List.append_nil]; rw [msd_hold hs BL r hT hg, ihr]
    · simp only [hg, if_false, List.map_append, List.map_cons, List.map_nil, foldl_append_single]
      rw [msd_advance hs BL r hT hg, F r (by omega), ihr]; rfl

theorem mbind_value (F : MsdPermFaithful t P) (hs : MsdSat t) (BL : BatchLayout t n) (b : Nat) (hb : b = (n - 1) * 256 + 127) :
    (fun i : Fin 12 => t.pub_ (78 + i)) = ((msgRows t (b + 1)).map (sigMsgAt t)).foldl P ZERO := by
  have hn := BL.n_pos
  have h256 : (n - 1) * 256 + 256 = n * 256 := by rw [← Nat.succ_mul]; congr 1; omega
  have hrows := BL.rows
  have hbT : b < t.T := by omega
  have hb54 : t.pp b 54 = 1 := by rw [BL.msdbind, if_pos hb]
  have hb53 : t.pp b 53 = 1 := by
    rw [BL.msgdone]; rw [if_pos]; constructor
    · omega
    · rw [hb]; show ((n - 1) * 256 + 127) % 256 = 127; rw [Nat.mul_comm, Nat.mul_add_mod]
  have hm := msd_model F hs BL b hbT
  simp only [msgRows]
  rcases ir01 hs b hbT with hir | hir
  · have hg : mgate t b = 0 := by simp [mgate, hir]
    simp only [hg, if_true, List.append_nil]; rw [← hm]
    funext i; simp only [word]; fin_cases i
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc62 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc62, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc63 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc63, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc64 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc64, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc65 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc65, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc66 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc66, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc67 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc67, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc68 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc68, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc69 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc69, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc70 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc70, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc71 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc71, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc72 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc72, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc73 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc73, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg : mgate t b ≠ 0 := by simp [mgate, hb53, hir]
    simp only [hg, if_false, List.map_append, List.map_cons, List.map_nil, foldl_append_single]
    rw [← hm]; simp only [sigMsgAt]; rw [← F b hbT]
    funext i; simp only [word]; fin_cases i
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc62 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc62, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc63 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc63, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc64 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc64, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc65 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc65, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc66 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc66, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc67 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc67, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc68 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc68, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc69 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc69, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc70 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc70, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc71 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc71, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc72 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc72, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.BatchMsg.ogc73 (by simp [mbindGates])).row b hbT; simp only [Specie.Extracted.BatchMsg.ogc73, hb54, hir] at hg'; simp at hg' ⊢ <;> linarith

theorem msgRows_stable (BL : BatchLayout t n) : ∀ r, (n - 1) * 256 + 127 + 1 ≤ r → r ≤ t.T → msgRows t r = msgRows t ((n - 1) * 256 + 127 + 1) := by
  intro r hbr
  induction r with
  | zero => intro _; omega
  | succ r ih =>
    intro hrT
    by_cases he : r + 1 = (n - 1) * 256 + 127 + 1
    · rw [he]
    · have hbr' : (n - 1) * 256 + 127 + 1 ≤ r := by omega
      have h53 : t.pp r 53 = 0 := by
        rw [BL.msgdone]; rw [if_neg]; intro hc
        have hn := BL.n_pos
        have : (n - 1) * 256 + 256 = n * 256 := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have hg : mgate t r = 0 := by simp [mgate, h53]
      simp only [msgRows, hg, if_true, List.append_nil]; exact ih hbr' (by omega)

/-- `msg_digest` is the fold of the real groups' sponge messages, in group order. -/
theorem msg_digest_is_batch_msg_set (F : MsdPermFaithful t P) (hs : MsdSat t) (BL : BatchLayout t n) :
    (fun i : Fin 12 => t.pub_ (78 + i)) = ((msgRows t t.T).map (sigMsgAt t)).foldl P ZERO := by
  have hn := BL.n_pos
  have h256 : (n - 1) * 256 + 256 = n * 256 := by rw [← Nat.succ_mul]; congr 1; omega
  rw [msgRows_stable BL t.T (by have := BL.rows; omega) le_rfl]; exact mbind_value F hs BL _ rfl

/-- Rows at local position `c` of the real groups, strictly before row `r`. -/
def gl (t : Trace) (n c : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => gl t n c r ++ (if r < n * 256 ∧ r % 256 = c ∧ t.main r c_MB_IS_REAL ≠ 0 then [r] else [])
/-- The real groups among the first `g` (IS_REAL nonzero on the group's first row). -/
def rg (t : Trace) : Nat → List Nat
  | 0 => []
  | g + 1 => rg t g ++ (if t.main (g * 256) c_MB_IS_REAL = 0 then [] else [g])

theorem groupRows_eq_gl (BL : BatchLayout t n) : ∀ r, groupRows t r = gl t n 148 r := by
  intro r; induction r with
  | zero => rfl
  | succ r ih =>
    simp only [groupRows, gl, ih]
    have key : sgate t r = 0 ↔ ¬ (r < n * 256 ∧ r % 256 = 148 ∧ t.main r c_MB_IS_REAL ≠ 0) := by
      simp only [sgate]; rw [BL.last]
      by_cases hc : r < n * 256 ∧ r % 256 = 148
      · rw [if_pos hc, one_mul]; constructor
        · intro h0 h; exact h.2.2 h0
        · intro h; by_contra h0; exact h ⟨hc.1, hc.2, h0⟩
      · rw [if_neg hc, zero_mul]; constructor
        · intro _ h; exact hc ⟨h.1, h.2.1⟩
        · intro _; rfl
    by_cases h : r < n * 256 ∧ r % 256 = 148 ∧ t.main r c_MB_IS_REAL ≠ 0
    · rw [if_pos h, if_neg (key.not.mpr (not_not.mpr h))]
    · rw [if_neg h, if_pos (key.mpr h)]

theorem msgRows_eq_gl (BL : BatchLayout t n) : ∀ r, msgRows t r = gl t n 127 r := by
  intro r; induction r with
  | zero => rfl
  | succ r ih =>
    simp only [msgRows, gl, ih]
    have key : mgate t r = 0 ↔ ¬ (r < n * 256 ∧ r % 256 = 127 ∧ t.main r c_MB_IS_REAL ≠ 0) := by
      simp only [mgate]; rw [BL.msgdone]
      by_cases hc : r < n * 256 ∧ r % 256 = 127
      · rw [if_pos hc, one_mul]; constructor
        · intro h0 h; exact h.2.2 h0
        · intro h; by_contra h0; exact h ⟨hc.1, hc.2, h0⟩
      · rw [if_neg hc, zero_mul]; constructor
        · intro _ h; exact hc ⟨h.1, h.2.1⟩
        · intro _; rfl
    by_cases h : r < n * 256 ∧ r % 256 = 127 ∧ t.main r c_MB_IS_REAL ≠ 0
    · rw [if_pos h, if_neg (key.not.mpr (not_not.mpr h))]
    · rw [if_neg h, if_pos (key.mpr h)]

theorem gl_within (hs : MsdSat t) (BL : BatchLayout t n) (c : Nat) (hc : c ≤ 255) (g : Nat) (hg : g < n) :
    ∀ k, k ≤ 256 → gl t n c (g * 256 + k) = gl t n c (g * 256) ++ (if c < k ∧ t.main (g * 256) c_MB_IS_REAL ≠ 0 then [g * 256 + c] else []) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
    have hmod : (g * 256 + k) % 256 = k := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [show g * 256 + (k + 1) = g * 256 + k + 1 by omega]
    simp only [gl]
    rw [ih (by omega)]
    by_cases hkc : k = c
    · subst hkc
      have hir := ir_group_const hs BL g hg k (by omega)
      have hcond : (g * 256 + k < n * 256 ∧ (g * 256 + k) % 256 = k ∧ t.main (g * 256 + k) c_MB_IS_REAL ≠ 0) ↔ t.main (g * 256) c_MB_IS_REAL ≠ 0 := by
        rw [hmod, hir]; constructor
        · intro h; exact h.2.2
        · intro h; exact ⟨by omega, rfl, h⟩
      have hlt2 : g * 256 + k < n * 256 := by omega
      by_cases hr : t.main (g * 256) c_MB_IS_REAL = 0
      · simp [hr, hir, hmod, hlt2]
      · simp [hr, hir, hmod, hlt2]
    · have hcond : ¬ (g * 256 + k < n * 256 ∧ (g * 256 + k) % 256 = c ∧ t.main (g * 256 + k) c_MB_IS_REAL ≠ 0) := by
        rw [hmod]; intro h; exact hkc h.2.1
      have hck : (c < k + 1) ↔ (c < k) := by omega
      simp only [hcond, if_false, List.append_nil, hck]

theorem gl_groups (hs : MsdSat t) (BL : BatchLayout t n) (c : Nat) (hc : c ≤ 255) :
    ∀ g, g ≤ n → gl t n c (g * 256) = (rg t g).map (fun i => i * 256 + c) := by
  intro g
  induction g with
  | zero => intro _; rfl
  | succ g ih =>
    intro hg
    have h256 : (g + 1) * 256 = g * 256 + 256 := Nat.succ_mul g 256
    rw [h256, gl_within hs BL c hc g (by omega) 256 le_rfl, ih (by omega)]
    simp only [rg]
    by_cases hr : t.main (g * 256) c_MB_IS_REAL = 0
    · simp [hr]
    · simp [hr, hc, show c < 256 by omega]

theorem gl_tail (BL : BatchLayout t n) (c : Nat) : ∀ r, n * 256 ≤ r → r ≤ t.T → gl t n c r = gl t n c (n * 256) := by
  intro r hr
  induction r with
  | zero => intro _; have := BL.n_pos; omega
  | succ r ih =>
    intro hrT
    by_cases he : r + 1 = n * 256
    · rw [he]
    · have hnr : n * 256 ≤ r := by omega
      have : ¬ (r < n * 256 ∧ r % 256 = c ∧ t.main r c_MB_IS_REAL ≠ 0) := by intro h; omega
      simp only [gl, this, if_false, List.append_nil]; exact ih hnr (by omega)

/-- The root fold's rows and the message fold's rows enumerate the same real groups, in order. -/
theorem groups_msgs_aligned (hs : MsdSat t) (BL : BatchLayout t n) :
    groupRows t t.T = (rg t n).map (fun i => i * 256 + 148) ∧ msgRows t t.T = (rg t n).map (fun i => i * 256 + 127) := by
  have hT := BL.rows
  constructor
  · rw [groupRows_eq_gl BL, gl_tail BL 148 t.T hT le_rfl, gl_groups hs BL 148 (by omega) n le_rfl]
  · rw [msgRows_eq_gl BL, gl_tail BL 127 t.T hT le_rfl, gl_groups hs BL 127 (by omega) n le_rfl]

/-- Message verified by the group whose last path row is `q`: the sponge output 21 rows earlier. -/
def msgOfGroup (t : Trace) (q : Nat) : Word := word t (q - 21) c_MB_MSP_191

/-- `BatchMsgs` follows from the extracted gates and the group layout. -/
theorem batchMsgs_derived (F : MsdPermFaithful t P) (hs : MsdSat t) (BL : BatchLayout t n) : BatchMsgs t P (msgOfGroup t) := by
  constructor
  obtain ⟨hg, hm⟩ := groups_msgs_aligned hs BL
  rw [msg_digest_is_batch_msg_set F hs BL, hg, hm, List.map_map, List.map_map]
  have hfun : (msgOfGroup t ∘ fun i : Nat => i * 256 + 148) = (sigMsgAt t ∘ fun i : Nat => i * 256 + 127) := by
    funext i
    show word t (i * 256 + 148 - 21) c_MB_MSP_191 = word t (i * 256 + 127) c_MB_MSP_191
    rw [show i * 256 + 148 - 21 = i * 256 + 127 by omega]
  rw [hfun]

/-- `SigLayout` follows from the layout; the bind row is the last group's last path row. -/
theorem sigLayout_derived (hs : MsdSat t) (BL : BatchLayout t n) : SigLayout t ((n - 1) * 256 + 148) := by
  have hn := BL.n_pos
  have h256 : (n - 1) * 256 + 256 = n * 256 := by rw [← Nat.succ_mul]; congr 1; omega
  have hT := BL.rows
  refine ⟨?_, ⟨by omega, ?_, ?_⟩, ?_, ?_⟩
  · intro r _; rw [BL.last]; split <;> simp
  · rw [BL.rsdbind]; simp
  · rw [BL.last]; rw [if_pos]; constructor
    · omega
    · show ((n - 1) * 256 + 148) % 256 = 148; rw [Nat.mul_comm, Nat.mul_add_mod]
  · intro r hbr hrT; rw [BL.last]; rw [if_neg]; intro hc; omega
  · intro r hrT _; exact ir01 hs r hrT

open Specie.AuthModP in
/-- Each delete's verified root is its spent owner, over that group's message = the tx message. -/
theorem v1_input_authenticated_batch {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {n : Nat}
    (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t) (BL : BatchLayout t n)
    (FR : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (hnc : ¬ SigFoldCollision t P (msgOfGroup t))
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (j : Nat) (hj0 : j0 ≤ j) (hjd : j ≤ jd) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    let a := j0 * h + 1
    ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
      dels[i] = j * h
      ∧ rootAt t groups[i] = word t (j * h) 12
      ∧ msgOfGroup t groups[i] = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i))))
      ∧ Specie.Machines.StateRail.leafOld t j h = (fun i : Fin 12 => t.main (j * h + 1) c_DCM1 * t.main (j * h + 1) c_ISACT
          * (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) i) :=
  v1_input_authenticated M h3 FB hS (sigLayout_derived hM BL) FR (batchMsgs_derived FM hM BL) hnc Sh hje j hj0 hjd

end Specie.Machines.SigState
