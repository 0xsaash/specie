import Specie.Block.CompactSignaturePreservation
import Specie.Block.CompactProjection

namespace Specie.Block.CompactBlockPrefix
open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignatureSupport
open CompactSignaturePreservation CompactConsumers

private def allowed : Op → Bool
  | .main _ j => decide (j < 2548)
  | _ => true

private def blockNode (i : Nat) : Bool :=
  if i < 11366 then decide (earlierRefs i (instruction i)) && allowed (instruction i) else true

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 32768 in
private theorem nodeCheck : scan blockNode 0 14 = true := by
  iterate 6 (all_goals apply scan_join)
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rootCheck : scan (fun k => decide (k < 2638 → root k < 11366)) 0 12 = true := by
  iterate 4 (all_goals apply scan_join)
  all_goals as_aux_lemma => decide +kernel

private structure Agreement (a b : Inputs) : Prop where
  cols : ∀ o (j : {j // CompactWide.Retained j}), j.val < 2548 → a.main o j = b.main o j
  fixed : a.fixed = b.fixed
  publicInput : a.publicInput = b.publicInput
  first : a.first = b.first
  last : a.last = b.last
  transition : a.transition = b.transition
  consumer : a.consumer = b.consumer

private theorem eval_agrees {a b : Inputs} (same : Agreement a b) {i : Nat} {op : Op}
    (refs : earlierRefs i op) (ok : allowed op = true) (x y : Nat → K)
    (ih : ∀ j, j < i → x j = y j) : evalOp a x op = evalOp b y op := by
  cases op with
  | main o j =>
    have bound : j < 2548 := of_decide_eq_true ok
    simpa only [evalOp,dite_eq_left (Or.inl bound : CompactWide.Retained j)] using same.cols o ⟨j,Or.inl bound⟩ bound
  | consumer f j => simp only [evalOp,same.consumer]
  | fixed o j => simp only [evalOp,same.fixed]
  | pub j => simp only [evalOp,same.publicInput]
  | first => exact same.first
  | last => exact same.last
  | transition => exact same.transition
  | lit => rfl
  | neg u => simp only [evalOp,ih u refs]
  | add u v | sub u v | mul u v => simp only [evalOp,ih u refs.1,ih v refs.2]

private theorem nodes_agree {a b : Inputs} (same : Agreement a b) (i : Nat)
    (hi : i < 11366) (inRange : i < air.nodes.size) : nodeValue a i = nodeValue b i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ok := scan_at 14 0 i nodeCheck (by omega) (by omega)
    simp only [blockNode,ite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact (node_eq a inRange rfl ok.1).trans ((eval_agrees same ok.1 ok.2 _ _
      (fun j lt => ih j lt (Nat.lt_trans lt hi) (Nat.lt_trans lt inRange))).trans (node_eq b inRange rfl ok.1).symm)

private theorem read_prefix (w v : Nat → K) (same : ∀ j, j < 6203 → w j = v j) (j : Nat) (small : j < 2548) :
    CompactWide.read w j = CompactWide.read v j := by
  have layout : ∀ j : Fin 1903, CompactLane3Witness.wideColumn j.val < 6203 := by decide +kernel
  unfold CompactWide.read
  split
  · rename_i h; exact same _ (layout ⟨j,h⟩)
  · split <;> first | exact same _ (by omega) | (split <;> exact same _ (by omega))

theorem value_of_prefix {a b : Matrix T} (fixed : Matrix T) (pi : Nat → K)
    (same : ∀ r j, j < 6203 → a r j = b r j) (r : Fin T) (i : Fin 2638) :
    nodeValue (rowInputs true a fixed pi r) (root i.val) = nodeValue (rowInputs true b fixed pi r) (root i.val) := by
  have hr := scan_at 12 0 i.val rootCheck (by omega) (by omega)
  apply nodes_agree _ _ ((of_decide_eq_true hr) i.isLt) (root_bound _ (by change _ < 5278; omega))
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · intro o j hj
    exact read_prefix _ _ (same (if o then CompactWide.nextRow r else r)) _ hj
  · funext f j
    simp only [rowInputs,ite_true]
    have R (m : Fin T) (k : Nat) (hk : k < 2548) := read_prefix _ _ (same m) k hk
    have H (f : Family) : wideBase (producer f) + (191+j.val) < 6203 := by
      have := j.isLt
      cases f <;> simp only [producer,wideBase,CompactLane3Operands.wideBase,
        CompactLane4.wideBase,CompactLane5.wideBase,CompactLane6.wideBase] <;> omega
    rw [same _ _ (H f)]
    have := j.isLt
    cases f <;> simp (disch := omega) only [CompactConsumers.eval,R]

theorem assertions_iff {a b : Matrix T} (fixed : Matrix T) (pi : Nat → K)
    (same : ∀ r j, j < 6203 → a r j = b r j) :
    (∀ r, BlockAssertions (rowInputs true a fixed pi r)) ↔ (∀ r, BlockAssertions (rowInputs true b fixed pi r)) :=
  ⟨fun h r i => (value_of_prefix fixed pi same r i).symm.trans (h r i),
   fun h r i => (value_of_prefix fixed pi same r i).trans (h r i)⟩

end Specie.Block.CompactBlockPrefix
