import Specie.Gen.ExtractedOpDigest
import Specie.Machines.TraceSemantics
import Specie.Machines.LockAuth
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Op digest: the header's `executionRoot` commits to exactly the executed ops.
Through the fold weld `op_digest == executionRoot` (a `FoldWelds` premise), the digest is the
fold, in row order, of the leaves `[op_type, TXIDX, IDXLO_W, IDXHI_W, 0^8] ‖ right`, where `right`
is the segment commitment (spend ops), the bridge-state node pair (lock / register), or the
release pair. Derived from the extracted `op_digest` gates (seed, advance, hold, last-row weld,
right-side selection) under `Sat`, with the two permutations as the premise `OpPermFaithful`.
Combined with the placement, state-rail and grammar results, the op table the node replays is
bound to the state transition the proof performed.
Columns: DACC 1006..1017, leaf perm out 767.., fold perm out 982.., RIGHTB 1018..1029; pub 42..53.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000

namespace Specie.Machines.OpDigest

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.Extracted.OpDigest

/-- The op-digest trace satisfies its five gate groups: seed, weld, advance, hold, right-side select. -/
structure OdSat (t : Trace) : Prop where
  seed : SatAll t [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11]
  weld : SatAll t [ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23]
  adv : SatAll t [ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, ogc30, ogc31, ogc32, ogc33, ogc34, ogc35]
  hold : SatAll t [ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47]
  rightb : SatAll t [ogc48, ogc49, ogc50, ogc51, ogc52, ogc53, ogc54, ogc55, ogc56, ogc57, ogc58, ogc59]

/-- The op type at row r: INS + SCB + SCB2 + 2 MAT + 3 SLOCKW + 3 SRELW + 5 SREGW. -/
def opType (t : Trace) (r : Nat) : Int :=
  t.main r c_INS + t.pp r 6 + t.main r c_SCB2 + 2 * t.main r c_MAT + 3 * t.main r c_SLOCKW + 3 * t.main r c_SRELW + 5 * t.main r c_SREGW
/-- The leaf's left input: [op_type, TXIDX, IDXLO_W, IDXHI_W, 0^8]. -/
def opWord (t : Trace) (r : Nat) : Word := fun i =>
  if i.val = 0 then opType t r else if i.val = 1 then t.main r c_TXIDX else if i.val = 2 then t.main r c_IDXLO_W else if i.val = 3 then t.main r c_IDXHI_W
  else if i.val = 4 then t.main r c_RELG_LO else if i.val = 5 then t.main r c_RELG_HI else 0

/-- Premise: the leaf and fold permutations compute the compression P on every row. -/
structure OpPermFaithful (t : Trace) (P : Word → Word → Word) : Prop where
  leaf : ∀ r, r < t.T → word t r 767 = P (opWord t r) (word t r 1018)
  fold : ∀ r, r < t.T → word t r 982 = P (word t r 1006) (word t r 767)

variable {t : Trace} {P : Word → Word → Word}

/-- The fold gate (sc1 - SCBC1 - SCB2C1) * ISACT at row r; nonzero means an op leaf is absorbed. -/
def opGate (t : Trace) (r : Nat) : Int := (t.pp r 1 - t.pp r 32 - t.main r c_SCB2C1) * t.main r c_ISACT
/-- The executed op leaves strictly before row r, in row order. -/
def opList (t : Trace) (P : Word → Word → Word) : Nat → List Word
  | 0 => []
  | r + 1 => opList t P r ++ (if opGate t r = 0 then [] else [P (opWord t r) (word t r 1018)])

theorem rightb_sel (hs : OdSat t) (r : Nat) (hT : r < t.T) :
    word t r 1018 = (fun i : Fin 12 => t.main r c_SRELW * t.main r (2634 + i) + (t.main r c_SLOCKW + t.main r c_SREGW) * t.main r (48 + i)
      + (1 - t.main r c_SRELW - (t.main r c_SLOCKW + t.main r c_SREGW)) * t.main r (263 + i)) := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.rightb ogc48 (by simp)).row r hT; simp only [ogc48] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc49 (by simp)).row r hT; simp only [ogc49] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc50 (by simp)).row r hT; simp only [ogc50] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc51 (by simp)).row r hT; simp only [ogc51] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc52 (by simp)).row r hT; simp only [ogc52] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc53 (by simp)).row r hT; simp only [ogc53] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc54 (by simp)).row r hT; simp only [ogc54] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc55 (by simp)).row r hT; simp only [ogc55] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc56 (by simp)).row r hT; simp only [ogc56] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc57 (by simp)).row r hT; simp only [ogc57] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc58 (by simp)).row r hT; simp only [ogc58] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc59 (by simp)).row r hT; simp only [ogc59] at hg; simp at hg ⊢ <;> linarith

theorem dacc_advance (hs : OdSat t) (r : Nat) (hT : r + 1 < t.T) (hg : opGate t r ≠ 0) : word t (r + 1) 1006 = word t r 982 := by
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.adv ogc24 (by simp)).interior r hT; simp only [ogc24] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc25 (by simp)).interior r hT; simp only [ogc25] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc26 (by simp)).interior r hT; simp only [ogc26] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc27 (by simp)).interior r hT; simp only [ogc27] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc28 (by simp)).interior r hT; simp only [ogc28] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc29 (by simp)).interior r hT; simp only [ogc29] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc30 (by simp)).interior r hT; simp only [ogc30] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc31 (by simp)).interior r hT; simp only [ogc31] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc32 (by simp)).interior r hT; simp only [ogc32] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc33 (by simp)).interior r hT; simp only [ogc33] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc34 (by simp)).interior r hT; simp only [ogc34] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.adv ogc35 (by simp)).interior r hT; simp only [ogc35] at hg'; have e : opGate t r ≠ 0 := hg; simp only [opGate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
theorem dacc_hold (hs : OdSat t) (r : Nat) (hT : r + 1 < t.T) (hg : opGate t r = 0) : word t (r + 1) 1006 = word t r 1006 := by
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.hold ogc36 (by simp)).interior r hT; simp only [ogc36] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc37 (by simp)).interior r hT; simp only [ogc37] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc38 (by simp)).interior r hT; simp only [ogc38] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc39 (by simp)).interior r hT; simp only [ogc39] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc40 (by simp)).interior r hT; simp only [ogc40] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc41 (by simp)).interior r hT; simp only [ogc41] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc42 (by simp)).interior r hT; simp only [ogc42] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc43 (by simp)).interior r hT; simp only [ogc43] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc44 (by simp)).interior r hT; simp only [ogc44] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc45 (by simp)).interior r hT; simp only [ogc45] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc46 (by simp)).interior r hT; simp only [ogc46] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc47 (by simp)).interior r hT; simp only [ogc47] at hg'; have e : opGate t r = 0 := hg; simp only [opGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith

/-- DACC at row r is the fold of the op leaves before row r. -/
theorem dacc_model (F : OpPermFaithful t P) (hs : OdSat t) : ∀ r, r < t.T → word t r 1006 = (opList t P r).foldl P ZERO := by
  intro r
  induction r with
  | zero =>
    intro hT; funext i; simp only [opList, List.foldl_nil, ZERO, word]; fin_cases i
    · have hg := (hs.seed ogc0 (by simp)).row 0 hT; simp only [ogc0, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc1 (by simp)).row 0 hT; simp only [ogc1, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc2 (by simp)).row 0 hT; simp only [ogc2, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc3 (by simp)).row 0 hT; simp only [ogc3, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc4 (by simp)).row 0 hT; simp only [ogc4, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc5 (by simp)).row 0 hT; simp only [ogc5, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc6 (by simp)).row 0 hT; simp only [ogc6, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc7 (by simp)).row 0 hT; simp only [ogc7, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc8 (by simp)).row 0 hT; simp only [ogc8, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc9 (by simp)).row 0 hT; simp only [ogc9, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc10 (by simp)).row 0 hT; simp only [ogc10, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed ogc11 (by simp)).row 0 hT; simp only [ogc11, first_zero] at hg; simp at hg ⊢ <;> linarith
  | succ r ih =>
    intro hT
    have ihr := ih (by omega)
    simp only [opList]
    by_cases hg : opGate t r = 0
    · simp only [hg, if_true, List.append_nil]; rw [dacc_hold hs r hT hg, ihr]
    · simp only [hg, if_false, foldl_append_single]
      rw [dacc_advance hs r hT hg, F.fold r (by omega), F.leaf r (by omega), ihr]

/-- The op-digest public input is the fold of the executed op leaves. -/
theorem op_digest_is_op_table (F : OpPermFaithful t P) (hs : OdSat t) (hT : 0 < t.T) :
    (fun i : Fin 12 => t.pub_ (42 + i)) = (opList t P (t.T - 1)).foldl P ZERO := by
  rw [← dacc_model F hs (t.T - 1) (by omega)]
  have hl : t.T - 1 + 1 = t.T := by omega
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.weld ogc12 (by simp)).lastRow (t.T - 1) hl; simp only [ogc12] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc13 (by simp)).lastRow (t.T - 1) hl; simp only [ogc13] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc14 (by simp)).lastRow (t.T - 1) hl; simp only [ogc14] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc15 (by simp)).lastRow (t.T - 1) hl; simp only [ogc15] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc16 (by simp)).lastRow (t.T - 1) hl; simp only [ogc16] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc17 (by simp)).lastRow (t.T - 1) hl; simp only [ogc17] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc18 (by simp)).lastRow (t.T - 1) hl; simp only [ogc18] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc19 (by simp)).lastRow (t.T - 1) hl; simp only [ogc19] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc20 (by simp)).lastRow (t.T - 1) hl; simp only [ogc20] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc21 (by simp)).lastRow (t.T - 1) hl; simp only [ogc21] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc22 (by simp)).lastRow (t.T - 1) hl; simp only [ogc22] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc23 (by simp)).lastRow (t.T - 1) hl; simp only [ogc23] at hg; simp at hg ⊢ <;> linarith

end Specie.Machines.OpDigest
