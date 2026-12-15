import Specie.Gen.ExtractedStateRail
import Specie.Machines.TraceSemantics
import Specie.Machines.CanonicalLayout
import Specie.Machines.LockAuth
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
State half of state-transition correctness at row level, from the extracted `state_rail` gates.
With Merkle compression as the named premise `RailPermFaithful`, proves that on every fold row the
old and new rails hash the bit-ordered pair of node and sibling with the same sibling and bit, so
at a segment's last row the old and new outputs are the roots of one leaf replaced on one
authenticated path. The carried root is seeded with the header's `R`, held inside a segment, equals
the old root at each segment end (membership) and becomes the new root; the last real row's new
root is `R'`. Composed in `state_transition`: the block's state transition is the ordered
application of the segments' single-leaf path updates. `leaf_commitments` ties each spent leaf to
the commitment of the segment's witnessed content.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 8000000

namespace Specie.Machines.StateRail

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Extracted.StateRail Specie.Machines.LockAuth

/-- The `state_rail` gates, one 12-limb family per field. -/
structure RailSat (t : Trace) : Prop where
  cr_hold : SatAll t [ogc72, ogc73, ogc74, ogc75, ogc76, ogc77, ogc78, ogc79, ogc80, ogc81, ogc82, ogc83]
  onode_adv : SatAll t [ogc84, ogc85, ogc86, ogc87, ogc88, ogc89, ogc90, ogc91, ogc92, ogc93, ogc94, ogc95]
  nnode_adv : SatAll t [ogc96, ogc97, ogc98, ogc99, ogc100, ogc101, ogc102, ogc103, ogc104, ogc105, ogc106, ogc107]
  onode_seed : SatAll t [ogc120, ogc121, ogc122, ogc123, ogc124, ogc125, ogc126, ogc127, ogc128, ogc129, ogc130, ogc131]
  onode_c0 : SatAll t [ogc132, ogc133, ogc134, ogc135, ogc136, ogc137, ogc138, ogc139, ogc140, ogc141, ogc142, ogc143]
  cr_adv : SatAll t [ogc144, ogc145, ogc146, ogc147, ogc148, ogc149, ogc150, ogc151, ogc152, ogc153, ogc154, ogc155]
  ino_c1 : SatAll t [ogc180, ogc183, ogc184, ogc185, ogc186, ogc187, ogc188, ogc189, ogc190, ogc191, ogc181, ogc182]
  ino_lo : SatAllOn t [ogc192, ogc203, ogc214, ogc225, ogc234, ogc235, ogc236, ogc237, ogc238, ogc239, ogc193, ogc194] 2
  ino_hi : SatAllOn t [ogc195, ogc196, ogc197, ogc198, ogc199, ogc200, ogc201, ogc202, ogc204, ogc205, ogc206, ogc207] 2
  inn_lo : SatAllOn t [ogc208, ogc209, ogc210, ogc211, ogc212, ogc213, ogc215, ogc216, ogc217, ogc218, ogc219, ogc220] 2
  inn_hi : SatAllOn t [ogc221, ogc222, ogc223, ogc224, ogc226, ogc227, ogc228, ogc229, ogc230, ogc231, ogc232, ogc233] 2
  old_is_cr : SatAll t [ogc240, ogc241, ogc242, ogc243, ogc244, ogc245, ogc246, ogc247, ogc248, ogc249, ogc250, ogc251]
  cr_seed : SatAll t [ogc252, ogc253, ogc254, ogc255, ogc256, ogc257, ogc258, ogc259, ogc260, ogc261, ogc262, ogc263]
  new_is_rnew : SatAll t [ogc264, ogc265, ogc266, ogc267, ogc268, ogc269, ogc270, ogc271, ogc272, ogc273, ogc274, ogc275]
  nnode_seed : SatAll t [ogc60, ogc61, ogc62, ogc63, ogc64, ogc65, ogc66, ogc67, ogc68, ogc69, ogc70, ogc71]

/-- Orders the pair (node, sibling) by the direction bit into the two halves of a perm input. -/
def orderL (b : Int) (x y : Word) : Word := fun i => (1 - b) * x i + b * y i
def orderR (b : Int) (x y : Word) : Word := fun i => (1 - b) * y i + b * x i

/-- Premise: the old and new perm outputs are `P` of their two input halves on every row. -/
structure RailPermFaithful (t : Trace) (P : Word → Word → Word) : Prop where
  old : ∀ r, r < t.T → word t r 263 = P (word t r 0) (word t r 12)
  new : ∀ r, r < t.T → word t r 478 = P (word t r 24) (word t r 36)

/-- The Merkle path fold: `k` steps up from `leaf`, with sibling and direction at each step. -/
def pathRoot (P : Word → Word → Word) (leaf : Word) (sibs : Nat → Word) (bits : Nat → Int) : Nat → Word
  | 0 => leaf
  | k + 1 => P (orderL (bits k) (pathRoot P leaf sibs bits k) (sibs k)) (orderR (bits k) (pathRoot P leaf sibs bits k) (sibs k))

variable {t : Trace} {segs h : Nat} {P : Word → Word → Word}

/-- Segment `j`'s sibling at fold step `k` (row `j·h + 2 + k`). -/
def sibs (t : Trace) (j h k : Nat) : Word := word t (j * h + 2 + k) 502
def bits (t : Trace) (j h k : Nat) : Int := t.main (j * h + 2 + k) c_BIT
def leafOld (t : Trace) (j h : Nat) : Word := word t (j * h + 2) 48
def leafNew (t : Trace) (j h : Nat) : Word := word t (j * h + 2) 60

/-- On a fold row both perm inputs are the bit-ordered (node, sibling) pairs. -/
theorem inputs_ordered (hs : RailSat t) (r : Nat) (hT : r < t.T) (hsm : t.pp r 2 = 1) :
    word t r 0 = orderL (t.main r c_BIT) (word t r 48) (word t r 502) ∧ word t r 12 = orderR (t.main r c_BIT) (word t r 48) (word t r 502) ∧
    word t r 24 = orderL (t.main r c_BIT) (word t r 60) (word t r 502) ∧ word t r 36 = orderR (t.main r c_BIT) (word t r 60) (word t r 502) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; simp only [word, orderL]; fin_cases i
    · have hg := hs.ino_lo ogc192 (by simp) r hT hsm; simp only [ogc192, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc203 (by simp) r hT hsm; simp only [ogc203, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc214 (by simp) r hT hsm; simp only [ogc214, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc225 (by simp) r hT hsm; simp only [ogc225, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc234 (by simp) r hT hsm; simp only [ogc234, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc235 (by simp) r hT hsm; simp only [ogc235, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc236 (by simp) r hT hsm; simp only [ogc236, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc237 (by simp) r hT hsm; simp only [ogc237, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc238 (by simp) r hT hsm; simp only [ogc238, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc239 (by simp) r hT hsm; simp only [ogc239, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc193 (by simp) r hT hsm; simp only [ogc193, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_lo ogc194 (by simp) r hT hsm; simp only [ogc194, hsm] at hg; simp at hg ⊢ <;> linarith
  · funext i; simp only [word, orderR]; fin_cases i
    · have hg := hs.ino_hi ogc195 (by simp) r hT hsm; simp only [ogc195, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc196 (by simp) r hT hsm; simp only [ogc196, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc197 (by simp) r hT hsm; simp only [ogc197, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc198 (by simp) r hT hsm; simp only [ogc198, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc199 (by simp) r hT hsm; simp only [ogc199, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc200 (by simp) r hT hsm; simp only [ogc200, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc201 (by simp) r hT hsm; simp only [ogc201, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc202 (by simp) r hT hsm; simp only [ogc202, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc204 (by simp) r hT hsm; simp only [ogc204, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc205 (by simp) r hT hsm; simp only [ogc205, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc206 (by simp) r hT hsm; simp only [ogc206, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.ino_hi ogc207 (by simp) r hT hsm; simp only [ogc207, hsm] at hg; simp at hg ⊢ <;> linarith
  · funext i; simp only [word, orderL]; fin_cases i
    · have hg := hs.inn_lo ogc208 (by simp) r hT hsm; simp only [ogc208, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc209 (by simp) r hT hsm; simp only [ogc209, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc210 (by simp) r hT hsm; simp only [ogc210, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc211 (by simp) r hT hsm; simp only [ogc211, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc212 (by simp) r hT hsm; simp only [ogc212, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc213 (by simp) r hT hsm; simp only [ogc213, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc215 (by simp) r hT hsm; simp only [ogc215, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc216 (by simp) r hT hsm; simp only [ogc216, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc217 (by simp) r hT hsm; simp only [ogc217, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc218 (by simp) r hT hsm; simp only [ogc218, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc219 (by simp) r hT hsm; simp only [ogc219, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_lo ogc220 (by simp) r hT hsm; simp only [ogc220, hsm] at hg; simp at hg ⊢ <;> linarith
  · funext i; simp only [word, orderR]; fin_cases i
    · have hg := hs.inn_hi ogc221 (by simp) r hT hsm; simp only [ogc221, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc222 (by simp) r hT hsm; simp only [ogc222, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc223 (by simp) r hT hsm; simp only [ogc223, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc224 (by simp) r hT hsm; simp only [ogc224, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc226 (by simp) r hT hsm; simp only [ogc226, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc227 (by simp) r hT hsm; simp only [ogc227, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc228 (by simp) r hT hsm; simp only [ogc228, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc229 (by simp) r hT hsm; simp only [ogc229, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc230 (by simp) r hT hsm; simp only [ogc230, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc231 (by simp) r hT hsm; simp only [ogc231, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc232 (by simp) r hT hsm; simp only [ogc232, hsm] at hg; simp at hg ⊢ <;> linarith
    · have hg := hs.inn_hi ogc233 (by simp) r hT hsm; simp only [ogc233, hsm] at hg; simp at hg ⊢ <;> linarith

/-- On an interior fold row both rails advance to their perm outputs. -/
theorem rails_advance (hs : RailSat t) (r : Nat) (hT : r + 1 < t.T) (hsm : t.pp r 2 = 1) (hnl : t.pp r 3 = 0) :
    word t (r + 1) 48 = word t r 263 ∧ word t (r + 1) 60 = word t r 478 := by
  constructor
  · funext i; simp only [word]; fin_cases i
    · have hg := (hs.onode_adv ogc84 (by simp)).interior r hT; simp only [ogc84, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc85 (by simp)).interior r hT; simp only [ogc85, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc86 (by simp)).interior r hT; simp only [ogc86, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc87 (by simp)).interior r hT; simp only [ogc87, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc88 (by simp)).interior r hT; simp only [ogc88, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc89 (by simp)).interior r hT; simp only [ogc89, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc90 (by simp)).interior r hT; simp only [ogc90, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc91 (by simp)).interior r hT; simp only [ogc91, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc92 (by simp)).interior r hT; simp only [ogc92, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc93 (by simp)).interior r hT; simp only [ogc93, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc94 (by simp)).interior r hT; simp only [ogc94, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_adv ogc95 (by simp)).interior r hT; simp only [ogc95, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
  · funext i; simp only [word]; fin_cases i
    · have hg := (hs.nnode_adv ogc96 (by simp)).interior r hT; simp only [ogc96, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc97 (by simp)).interior r hT; simp only [ogc97, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc98 (by simp)).interior r hT; simp only [ogc98, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc99 (by simp)).interior r hT; simp only [ogc99, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc100 (by simp)).interior r hT; simp only [ogc100, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc101 (by simp)).interior r hT; simp only [ogc101, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc102 (by simp)).interior r hT; simp only [ogc102, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc103 (by simp)).interior r hT; simp only [ogc103, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc104 (by simp)).interior r hT; simp only [ogc104, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc105 (by simp)).interior r hT; simp only [ogc105, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc106 (by simp)).interior r hT; simp only [ogc106, hsm, hnl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.nnode_adv ogc107 (by simp)).interior r hT; simp only [ogc107, hsm, hnl] at hg; simp at hg ⊢ <;> linarith

/-- At a segment end the old root is the carried root (membership of the spent leaf). -/
theorem old_is_cr (hs : RailSat t) (r : Nat) (hT : r < t.T) (hl : t.pp r 3 = 1) : word t r 263 = word t r 515 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.old_is_cr ogc240 (by simp)).row r hT; simp only [ogc240, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc241 (by simp)).row r hT; simp only [ogc241, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc242 (by simp)).row r hT; simp only [ogc242, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc243 (by simp)).row r hT; simp only [ogc243, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc244 (by simp)).row r hT; simp only [ogc244, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc245 (by simp)).row r hT; simp only [ogc245, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc246 (by simp)).row r hT; simp only [ogc246, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc247 (by simp)).row r hT; simp only [ogc247, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc248 (by simp)).row r hT; simp only [ogc248, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc249 (by simp)).row r hT; simp only [ogc249, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc250 (by simp)).row r hT; simp only [ogc250, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.old_is_cr ogc251 (by simp)).row r hT; simp only [ogc251, hl] at hg; simp at hg ⊢ <;> linarith
theorem seg_end (hs : RailSat t) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 3 = 1) :
    word t r 263 = word t r 515 ∧ word t (r + 1) 515 = word t r 478 := by
  refine ⟨old_is_cr hs r (by omega) hl, ?_⟩
  · funext i; simp only [word]; fin_cases i
    · have hg := (hs.cr_adv ogc144 (by simp)).interior r hT; simp only [ogc144, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc145 (by simp)).interior r hT; simp only [ogc145, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc146 (by simp)).interior r hT; simp only [ogc146, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc147 (by simp)).interior r hT; simp only [ogc147, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc148 (by simp)).interior r hT; simp only [ogc148, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc149 (by simp)).interior r hT; simp only [ogc149, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc150 (by simp)).interior r hT; simp only [ogc150, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc151 (by simp)).interior r hT; simp only [ogc151, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc152 (by simp)).interior r hT; simp only [ogc152, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc153 (by simp)).interior r hT; simp only [ogc153, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc154 (by simp)).interior r hT; simp only [ogc154, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.cr_adv ogc155 (by simp)).interior r hT; simp only [ogc155, hl] at hg; simp at hg ⊢ <;> linarith

/-- The carried root is held across a segment's interior. -/
theorem cr_hold (hs : RailSat t) (r : Nat) (hT : r + 1 < t.T) (hnl : t.pp r 3 = 0) : word t (r + 1) 515 = word t r 515 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.cr_hold ogc72 (by simp)).interior r hT; simp only [ogc72, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc73 (by simp)).interior r hT; simp only [ogc73, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc74 (by simp)).interior r hT; simp only [ogc74, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc75 (by simp)).interior r hT; simp only [ogc75, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc76 (by simp)).interior r hT; simp only [ogc76, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc77 (by simp)).interior r hT; simp only [ogc77, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc78 (by simp)).interior r hT; simp only [ogc78, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc79 (by simp)).interior r hT; simp only [ogc79, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc80 (by simp)).interior r hT; simp only [ogc80, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc81 (by simp)).interior r hT; simp only [ogc81, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc82 (by simp)).interior r hT; simp only [ogc82, hnl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_hold ogc83 (by simp)).interior r hT; simp only [ogc83, hnl] at hg; simp at hg ⊢ <;> linarith

/-- The carried root is seeded with the header's `R` on the first row. -/
theorem cr_seed (hs : RailSat t) (hT : 0 < t.T) (hsgen : t.pp 0 7 = 1) : word t 0 515 = (fun i : Fin 12 => t.pub_ i) := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.cr_seed ogc252 (by simp)).row 0 hT; simp only [ogc252, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc253 (by simp)).row 0 hT; simp only [ogc253, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc254 (by simp)).row 0 hT; simp only [ogc254, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc255 (by simp)).row 0 hT; simp only [ogc255, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc256 (by simp)).row 0 hT; simp only [ogc256, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc257 (by simp)).row 0 hT; simp only [ogc257, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc258 (by simp)).row 0 hT; simp only [ogc258, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc259 (by simp)).row 0 hT; simp only [ogc259, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc260 (by simp)).row 0 hT; simp only [ogc260, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc261 (by simp)).row 0 hT; simp only [ogc261, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc262 (by simp)).row 0 hT; simp only [ogc262, hsgen] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.cr_seed ogc263 (by simp)).row 0 hT; simp only [ogc263, hsgen] at hg; simp at hg ⊢ <;> linarith
theorem new_is_rnew (hs : RailSat t) (r : Nat) (hT : r < t.T) (hf : t.pp r 8 = 1) : word t r 478 = (fun i : Fin 12 => t.pub_ (12 + i)) := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.new_is_rnew ogc264 (by simp)).row r hT; simp only [ogc264, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc265 (by simp)).row r hT; simp only [ogc265, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc266 (by simp)).row r hT; simp only [ogc266, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc267 (by simp)).row r hT; simp only [ogc267, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc268 (by simp)).row r hT; simp only [ogc268, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc269 (by simp)).row r hT; simp only [ogc269, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc270 (by simp)).row r hT; simp only [ogc270, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc271 (by simp)).row r hT; simp only [ogc271, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc272 (by simp)).row r hT; simp only [ogc272, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc273 (by simp)).row r hT; simp only [ogc273, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc274 (by simp)).row r hT; simp only [ogc274, hf] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.new_is_rnew ogc275 (by simp)).row r hT; simp only [ogc275, hf] at hg; simp at hg ⊢ <;> linarith

/-- On commit row 1 the old rail is seeded with the spent leaf's commitment, for deletes only. -/
theorem old_leaf_seed (hs : RailSat t) (r : Nat) (hT : r + 1 < t.T) (hc1 : t.pp r 1 = 1) :
    word t (r + 1) 48 = (fun i : Fin 12 => t.main r c_DCM1 * t.main r c_ISACT * t.main r (263 + i)) := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.onode_seed ogc120 (by simp)).interior r hT; simp only [ogc120, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc121 (by simp)).interior r hT; simp only [ogc121, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc122 (by simp)).interior r hT; simp only [ogc122, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc123 (by simp)).interior r hT; simp only [ogc123, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc124 (by simp)).interior r hT; simp only [ogc124, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc125 (by simp)).interior r hT; simp only [ogc125, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc126 (by simp)).interior r hT; simp only [ogc126, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc127 (by simp)).interior r hT; simp only [ogc127, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc128 (by simp)).interior r hT; simp only [ogc128, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc129 (by simp)).interior r hT; simp only [ogc129, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc130 (by simp)).interior r hT; simp only [ogc130, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.onode_seed ogc131 (by simp)).interior r hT; simp only [ogc131, hc1] at hg; simp at hg ⊢ <;> linarith
/-- On commit row 1 the new rail is seeded with `C` for insert, matured coinbase and release. -/
theorem new_leaf_seed (hs : RailSat t) (r : Nat) (hT : r + 1 < t.T) (hc1 : t.pp r 1 = 1) :
    word t (r + 1) 60 = (fun i : Fin 12 => (t.main r c_ICM1 - t.pp r 32 - t.main r c_SCB2C1 + t.main r c_MATC1) * t.main r c_ISACT * t.main r (263 + i)) := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.nnode_seed ogc60 (by simp)).interior r hT; simp only [ogc60, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc61 (by simp)).interior r hT; simp only [ogc61, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc62 (by simp)).interior r hT; simp only [ogc62, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc63 (by simp)).interior r hT; simp only [ogc63, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc64 (by simp)).interior r hT; simp only [ogc64, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc65 (by simp)).interior r hT; simp only [ogc65, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc66 (by simp)).interior r hT; simp only [ogc66, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc67 (by simp)).interior r hT; simp only [ogc67, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc68 (by simp)).interior r hT; simp only [ogc68, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc69 (by simp)).interior r hT; simp only [ogc69, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc70 (by simp)).interior r hT; simp only [ogc70, hc1] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.nnode_seed ogc71 (by simp)).interior r hT; simp only [ogc71, hc1] at hg; simp at hg ⊢ <;> linarith

/-- Both rails follow the same path: each is `pathRoot` of its own leaf at every fold step. -/
theorem rails_follow_path (L : Layout segs h t.pp) (F : RailPermFaithful t P) (hs : RailSat t) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ k, k ≤ h - 3 → word t (j * h + 2 + k) 48 = pathRoot P (leafOld t j h) (sibs t j h) (bits t j h) k
      ∧ word t (j * h + 2 + k) 60 = pathRoot P (leafNew t j h) (sibs t j h) (bits t j h) k := by
  have h2 := L.two_le
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨po, pn⟩ := ih (by omega)
    have hsm : t.pp (j * h + 2 + k) 2 = 1 := by rw [L.sm]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp [hmod (2 + k) (by omega)]; omega
    have hnl : t.pp (j * h + 2 + k) 3 = 0 := by rw [L.smlast]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp [hmod (2 + k) (by omega)]; omega
    have hTr : j * h + 2 + k + 1 < t.T := by omega
    obtain ⟨i1, i2, i3, i4⟩ := inputs_ordered hs (j * h + 2 + k) (by omega) hsm
    obtain ⟨a1, a2⟩ := rails_advance hs (j * h + 2 + k) hTr hsm hnl
    rw [show j * h + 2 + (k + 1) = j * h + 2 + k + 1 by omega]
    simp only [pathRoot, sibs, bits]
    constructor
    · rw [a1, F.old _ (by omega), i1, i2, po]
    · rw [a2, F.new _ (by omega), i3, i4, pn]

/-- At a segment's last row the old and new outputs are the path roots of the two leaves. -/
theorem rail_roots (L : Layout segs h t.pp) (F : RailPermFaithful t P) (hs : RailSat t) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    word t (j * h + h - 1) 263 = pathRoot P (leafOld t j h) (sibs t j h) (bits t j h) (h - 2) ∧
    word t (j * h + h - 1) 478 = pathRoot P (leafNew t j h) (sibs t j h) (bits t j h) (h - 2) := by
  have h2 := L.two_le
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  obtain ⟨po, pn⟩ := rails_follow_path L F hs h3 j hj hT (h - 3) le_rfl
  have hsm : t.pp (j * h + h - 1) 2 = 1 := by rw [L.sm]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp [hmod (h - 1) (by omega)]; omega
  obtain ⟨i1, i2, i3, i4⟩ := inputs_ordered hs (j * h + h - 1) (by omega) hsm
  have e : j * h + 2 + (h - 3) = j * h + h - 1 := by omega
  rw [e] at po pn
  have e2 : h - 2 = (h - 3) + 1 := by omega
  rw [e2]; simp only [pathRoot, sibs, bits]; rw [e]
  constructor
  · rw [F.old _ (by omega), i1, i2, po]
  · rw [F.new _ (by omega), i3, i4, pn]

def newRoot (t : Trace) (P : Word → Word → Word) (j h : Nat) : Word := pathRoot P (leafNew t j h) (sibs t j h) (bits t j h) (h - 2)
def oldRoot (t : Trace) (P : Word → Word → Word) (j h : Nat) : Word := pathRoot P (leafOld t j h) (sibs t j h) (bits t j h) (h - 2)
/-- The state roots the block threads: `roots 0 = R`, `roots (j + 1) = newRoot j`. -/
def roots (t : Trace) (P : Word → Word → Word) (h : Nat) : Nat → Word
  | 0 => fun i : Fin 12 => t.pub_ i
  | j + 1 => newRoot t P j h

/-- The carried root at the start of segment `j` is `roots j`, constant inside the segment. -/
theorem cr_is_roots (L : Layout segs h t.pp) (F : RailPermFaithful t P) (hs : RailSat t) (h3 : 3 ≤ h) (hT : segs * h ≤ t.T) :
    ∀ j, (j + 1) * h ≤ segs * h → word t (j * h) 515 = roots t P h j := by
  have h2 := L.two_le
  intro j
  induction j with
  | zero => intro _; simp only [roots, Nat.zero_mul]; exact cr_seed hs (by omega) (L.sgen_zero)
  | succ j ih =>
    intro hj
    have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
    have hh2 : (j + 1 + 1) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
    have hmod : ∀ m, m < h → (j * h + m) % h = m := by
      intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    have hl : t.pp (j * h + h - 1) 3 = 1 := by rw [L.smlast]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp [hmod (h - 1) (by omega)]; omega
    obtain ⟨_, hadv⟩ := seg_end hs (j * h + h - 1) (by omega) hl
    obtain ⟨_, pn⟩ := rail_roots L F hs h3 j (by omega) hT
    rw [show (j + 1) * h = j * h + h - 1 + 1 by omega, hadv, pn]; rfl

/-- Each segment's old root is `roots j`, and the header's `R'` is `roots segs`. -/
theorem state_transition (L : Layout segs h t.pp) (F : RailPermFaithful t P) (hs : RailSat t) (h3 : 3 ≤ h)
    (hT : segs * h ≤ t.T) (hpos : 0 < segs) :
    (∀ j, j < segs → oldRoot t P j h = roots t P h j) ∧ (fun i : Fin 12 => t.pub_ (12 + i)) = roots t P h segs := by
  have h2 := L.two_le
  constructor
  · intro j hj
    have hj' : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hj
    have hmod : ∀ m, m < h → (j * h + m) % h = m := by
      intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
    have hl : t.pp (j * h + h - 1) 3 = 1 := by rw [L.smlast]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp [hmod (h - 1) (by omega)]; omega
    have hcr : word t (j * h + h - 1) 515 = word t (j * h) 515 := by
      have hjT : j * h + h ≤ t.T := by omega
      have : ∀ m, m ≤ h - 1 → word t (j * h + m) 515 = word t (j * h) 515 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih => intro hm
                       have hnl : t.pp (j * h + m) 3 = 0 := by rw [L.smlast]; simp [hmod m (by omega)]; omega
                       have hmT : j * h + m + 1 < t.T := by omega
                       rw [show j * h + (m + 1) = j * h + m + 1 by omega, cr_hold hs (j * h + m) hmT hnl]; exact ih (by omega)
      have := this (h - 1) le_rfl; rwa [show j * h + (h - 1) = j * h + h - 1 by omega] at this
    have hold := old_is_cr hs (j * h + h - 1) (by omega) hl
    obtain ⟨po, _⟩ := rail_roots L F hs h3 j hj' hT
    rw [oldRoot, ← po, hold, hcr, cr_is_roots L F hs h3 hT j hj']
  · have hh : segs * h = (segs - 1) * h + h := by
      have := Nat.succ_mul (segs - 1) h; rw [Nat.succ_eq_add_one, show segs - 1 + 1 = segs by omega] at this; exact this
    have hf : t.pp ((segs - 1) * h + h - 1) 8 = 1 := by rw [L.sfin]; simp; omega
    have hr := new_is_rnew hs ((segs - 1) * h + h - 1) (by omega) hf
    have hs1 : segs - 1 + 1 = segs := by omega
    obtain ⟨_, pn⟩ := rail_roots L F hs h3 (segs - 1) (by rw [hs1]) hT
    rw [← hr, pn]
    conv_rhs => rw [← hs1]
    rfl

/-- A delete spends exactly the leaf whose preimage carries the amount the tx sums count. -/
theorem leaf_commitments (L : Layout segs h t.pp) (F : RailPermFaithful t P) (hs : RailSat t) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    let inner := P (word t (j * h) 0) (word t (j * h) 12)
    let C := P inner (word t (j * h + 1) 12)
    word t (j * h) 263 = inner ∧ word t (j * h + 1) 48 = inner ∧ word t (j * h + 1) 263 = C ∧
    leafOld t j h = (fun i : Fin 12 => t.main (j * h + 1) c_DCM1 * t.main (j * h + 1) c_ISACT * C i) := by
  intro inner C
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hsc0 : t.pp (j * h) 0 = 1 := by rw [L.sc0]; simp [Nat.mul_mod_left]; omega
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by rw [L.sc1]; simp [hmod 1 (by omega)]; omega
  have h0 : word t (j * h) 263 = inner := F.old _ (by omega)
  have h1 : word t (j * h + 1) 48 = word t (j * h) 263 := by
    funext i; simp only [word]; fin_cases i
    · have hg := (hs.onode_c0 ogc132 (by simp)).interior (j * h) (by omega); simp only [ogc132, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc133 (by simp)).interior (j * h) (by omega); simp only [ogc133, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc134 (by simp)).interior (j * h) (by omega); simp only [ogc134, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc135 (by simp)).interior (j * h) (by omega); simp only [ogc135, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc136 (by simp)).interior (j * h) (by omega); simp only [ogc136, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc137 (by simp)).interior (j * h) (by omega); simp only [ogc137, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc138 (by simp)).interior (j * h) (by omega); simp only [ogc138, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc139 (by simp)).interior (j * h) (by omega); simp only [ogc139, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc140 (by simp)).interior (j * h) (by omega); simp only [ogc140, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc141 (by simp)).interior (j * h) (by omega); simp only [ogc141, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc142 (by simp)).interior (j * h) (by omega); simp only [ogc142, hsc0] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.onode_c0 ogc143 (by simp)).interior (j * h) (by omega); simp only [ogc143, hsc0] at hg; simp at hg ⊢ <;> linarith
  have h2 : word t (j * h + 1) 0 = word t (j * h + 1) 48 := by
    funext i; simp only [word]; fin_cases i
    · have hg := (hs.ino_c1 ogc180 (by simp)).row (j * h + 1) (by omega); simp only [ogc180, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc183 (by simp)).row (j * h + 1) (by omega); simp only [ogc183, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc184 (by simp)).row (j * h + 1) (by omega); simp only [ogc184, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc185 (by simp)).row (j * h + 1) (by omega); simp only [ogc185, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc186 (by simp)).row (j * h + 1) (by omega); simp only [ogc186, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc187 (by simp)).row (j * h + 1) (by omega); simp only [ogc187, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc188 (by simp)).row (j * h + 1) (by omega); simp only [ogc188, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc189 (by simp)).row (j * h + 1) (by omega); simp only [ogc189, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc190 (by simp)).row (j * h + 1) (by omega); simp only [ogc190, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc191 (by simp)).row (j * h + 1) (by omega); simp only [ogc191, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc181 (by simp)).row (j * h + 1) (by omega); simp only [ogc181, hsc1] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.ino_c1 ogc182 (by simp)).row (j * h + 1) (by omega); simp only [ogc182, hsc1] at hg; simp at hg ⊢ <;> linarith
  have hC : word t (j * h + 1) 263 = C := by
    rw [F.old _ (by omega), h2, h1, h0]
  refine ⟨h0, by rw [h1, h0], hC, ?_⟩
  have hseed := old_leaf_seed hs (j * h + 1) (by omega) hsc1
  simp only [leafOld]; rw [show j * h + 2 = j * h + 1 + 1 by omega, hseed]
  funext i
  have := congrFun hC i; simp only [word] at this; rw [this]

end Specie.Machines.StateRail
