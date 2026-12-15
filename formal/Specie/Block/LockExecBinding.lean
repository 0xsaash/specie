import Specie.Block.LockAttested
import Specie.Machines.OpDigest
import Specie.Machines.StateRail
import Specie.Machines.CanonicalLayout
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
A lock segment's pair reaches the execution-digest public input.
For one identified lock segment `j`, with no `Body`, the op leaf folded into the execution digest
at that segment's op row is `P opWord (P lock_word mint)`, the compression of the segment's own
commit-row-0 word pair. The chain: the state rail gives ONODE on commit row 1 as the pair;
`lock_rightb` shows that for a lock the selected leaf right input RIGHTB is that ONODE;
the op-digest faithfulness gives the leaf `P opWord RIGHTB`; the op-digest public input is the fold
of the op list. Segment identity is threaded through via `LockSegment` and `LockOpRow`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.LockExecBinding

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Machines.OpDigest Specie.Extracted.OpDigest Specie.Layout

variable {t : Trace} {P : Word → Word → Word}

/-- Row r is this lock segment's op row: a lock, not a release or register. -/
structure LockOpRow (t : Trace) (r : Nat) : Prop where
  rows : r < t.T
  not_release : t.main r c_SRELW = 0
  is_lock : t.main r c_SLOCKW = 1
  not_register : t.main r c_SREGW = 0
  executed : opGate t r ≠ 0

/-- For a lock, the selected leaf right input is ONODE. -/
theorem lock_rightb (hs : OdSat t) {r : Nat} (S : LockOpRow t r) : word t r 1018 = word t r 48 := by
  have hT := S.rows
  have hsrel := S.not_release
  have hslock := S.is_lock
  have hsreg := S.not_register
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.rightb ogc48 (by simp)).row r hT
    simp only [ogc48, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc49 (by simp)).row r hT
    simp only [ogc49, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc50 (by simp)).row r hT
    simp only [ogc50, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc51 (by simp)).row r hT
    simp only [ogc51, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc52 (by simp)).row r hT
    simp only [ogc52, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc53 (by simp)).row r hT
    simp only [ogc53, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc54 (by simp)).row r hT
    simp only [ogc54, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc55 (by simp)).row r hT
    simp only [ogc55, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc56 (by simp)).row r hT
    simp only [ogc56, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc57 (by simp)).row r hT
    simp only [ogc57, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc58 (by simp)).row r hT
    simp only [ogc58, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.rightb ogc59 (by simp)).row r hT
    simp only [ogc59, hsrel, hslock, hsreg] at hg; simp at hg ⊢ <;> linarith

/-- The op leaf's right input is the compression of the segment's lock word and mint slot. -/
theorem lock_pair_is_rightb {segs h : Nat} (L : Layout segs h t.pp) (F : Specie.Machines.StateRail.RailPermFaithful t P)
    (hr : Specie.Machines.StateRail.RailSat t) (hs : OdSat t) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (S : LockOpRow t (j * h + 1)) :
    word t (j * h + 1) 1018 = P (word t (j * h) 0) (word t (j * h) 12) := by
  have hlc := Specie.Machines.StateRail.leaf_commitments L F hr h3 j hj hT
  simp only at hlc
  rw [lock_rightb hs S]
  exact hlc.2.1

/-- The leaf a lock segment contributes is `P opWord (P lock_word mint)`. -/
theorem lock_leaf {segs h : Nat} (L : Layout segs h t.pp) (F : Specie.Machines.StateRail.RailPermFaithful t P)
    (hr : Specie.Machines.StateRail.RailSat t) (hs : OdSat t) (FO : OpPermFaithful t P) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (S : LockOpRow t (j * h + 1)) :
    word t (j * h + 1) 767
      = P (opWord t (j * h + 1)) (P (word t (j * h) 0) (word t (j * h) 12)) := by
  rw [FO.leaf (j * h + 1) S.rows, lock_pair_is_rightb L F hr hs h3 j hj hT S]


/-- `opList` only grows by appending, so an earlier list is a prefix of a later one. -/
theorem opList_prefix (t : Trace) (P : Word → Word → Word) :
    ∀ N r, r ≤ N → ∃ suf, opList t P N = opList t P r ++ suf := by
  intro N
  induction N with
  | zero => intro r hr; exact ⟨[], by simp [Nat.le_zero.mp hr]⟩
  | succ N ih =>
    intro r hr
    rcases Nat.lt_or_ge r (N + 1) with h | h
    · obtain ⟨suf, hsuf⟩ := ih r (by omega)
      exact ⟨suf ++ (if opGate t N = 0 then [] else [P (opWord t N) (word t N 1018)]),
        by simp only [opList, hsuf, List.append_assoc]⟩
    · exact ⟨[], by simp [show r = N + 1 from by omega]⟩

/-- A row's leaf sits at the index equal to the number of earlier executed ops. -/
theorem op_at_position (t : Trace) (P : Word → Word → Word) {r N : Nat}
    (hg : opGate t r ≠ 0) (hN : r + 1 ≤ N) :
    (opList t P N)[(opList t P r).length]? = some (P (opWord t r) (word t r 1018)) := by
  obtain ⟨suf, hsuf⟩ := opList_prefix t P N (r + 1) hN
  have hstep : opList t P (r + 1) = opList t P r ++ [P (opWord t r) (word t r 1018)] := by
    simp only [opList, if_neg hg]
  rw [hsuf, hstep, List.append_assoc, List.getElem?_append_right (le_refl _)]
  simp

/-- The lock pair is at a definite op-list position and the list folds to the digest input. -/
theorem lock_contributes_at_position {segs h : Nat} (L : Layout segs h t.pp)
    (F : Specie.Machines.StateRail.RailPermFaithful t P) (hr : Specie.Machines.StateRail.RailSat t) (hs : OdSat t)
    (FO : OpPermFaithful t P) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (S : LockOpRow t (j * h + 1)) (hlast : j * h + 2 ≤ t.T - 1) (hTpos : 0 < t.T) :
    (opList t P (t.T - 1))[(opList t P (j * h + 1)).length]?
        = some (P (opWord t (j * h + 1)) (P (word t (j * h) 0) (word t (j * h) 12)))
      ∧ (fun i : Fin 12 => t.pub_ (42 + i)) = (opList t P (t.T - 1)).foldl P ZERO := by
  refine ⟨?_, op_digest_is_op_table FO hs hTpos⟩
  rw [← lock_pair_is_rightb L F hr hs h3 j hj hT S]
  exact op_at_position t P S.executed hlast

/-- Limb 1 of a segment's op word is its transaction-index column. -/
theorem lock_opWord_txIndex (t : Trace) (r : Nat) : opWord t r ⟨1, by omega⟩ = t.main r c_TXIDX := rfl

end Specie.Block.LockExecBinding
