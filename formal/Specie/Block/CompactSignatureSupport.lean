import Specie.Block.CompactSoundness

/-!
Locates the signature assertions in the composed AIR and the cells they read. Every root has a
node, and the last 2,640 roots read only signature cells and inputs shared by both layouts, so
two evaluations that agree on those reads agree on every signature assertion.
-/
namespace Specie.Block.CompactSignatureSupport

open CompactRetainedProgram CompactSoundness Specie.Poseidon2

/-- Checks a complete interval without a linear-depth kernel reduction. -/
def scan (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => test start
  | d+1 => scan test start d && scan test (start+2^d) d

theorem scan_at {test : Nat → Bool} (d : Nat) (start i : Nat)
    (ok : scan test start d = true) (lo : start ≤ i) (hi : i < start+2^d) : test i = true := by
  induction d generalizing start with
  | zero =>
    simp only [pow_zero] at hi
    have := show start = i by omega
    exact this ▸ ok
  | succ d ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rw [pow_succ] at hi
    by_cases h : i < start+2^d
    · exact ih start left lo h
    · exact ih (start+2^d) right (by omega) (by omega)

private def common : Op → Bool
  | .lit _ | .pub _ | .fixed _ _ | .first | .last | .transition => true
  | _ => false

private def permitted (i : Nat) : Bool :=
  11366 ≤ i || common (instruction i)

private def safeAt (i : Nat) : Op → Bool
  | .main _ j => decide (3759 ≤ j ∧ j < 6274)
  | .consumer _ _ => false
  | .neg a => decide (a < i) && permitted a
  | .add a b | .sub a b | .mul a b =>
    (decide (a < i) && permitted a) && (decide (b < i) && permitted b)
  | _ => true

private def nodeTest (i : Nat) : Bool :=
  if i < air.nodes.size then safeAt i (instruction i) else true

theorem scan_join {test : Nat → Bool} {start d : Nat}
    (left : scan test start d = true) (right : scan test (start+2^d) d = true) :
    scan test start (d+1) = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

-- On the pinned toolchain, elaboration uses about 215k heartbeats, above the 200k default; the
-- 2^16 position checks run in the kernel under `decide +kernel` and are not heartbeat-metered.
-- The plain `decide` fallback uses about 1.65M heartbeats. The ceiling is headroom over both
-- (AIR growth and evaluation strategy), not the observed cost.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nodesChecked : scan nodeTest 11366 16 = true := by
  iterate 8 (all_goals apply scan_join)
  all_goals as_aux_lemma => decide +kernel

private def rootTest (k : Nat) : Bool :=
  if k < air.roots.size then decide (root k < air.nodes.size) && (k < 2638 || permitted (root k)) else true

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem rootsChecked : scan rootTest 0 13 = true := by
  iterate 5 (all_goals apply scan_join)
  all_goals as_aux_lemma => decide +kernel

private theorem safe_node {i : Nat} (hi : i < air.nodes.size) (h : permitted i = true) :
    safeAt i (instruction i) = true := by
  by_cases late : 11366 ≤ i
  · have size : air.nodes.size = 54233 := rfl
    have chk := scan_at 16 11366 i nodesChecked late (by rw [size] at hi; omega)
    simpa [nodeTest,hi] using chk
  · have c : common (instruction i) = true := by simpa [permitted,late] using h
    cases eq : instruction i <;> simp_all [safeAt,common]

private theorem rootFacts (k : Nat) (hk : k < air.roots.size) :
    root k < air.nodes.size ∧ (2638 ≤ k → permitted (root k) = true) := by
  have size : air.roots.size = 5278 := rfl
  have ok := scan_at 13 0 k rootsChecked (Nat.zero_le _) (by rw [size] at hk; omega)
  simpa [rootTest,hk,or_iff_not_imp_left] using ok

/-- Two evaluations agree on public, fixed, selector and current/successor signature reads. -/
structure Agreement (a b : Inputs) : Prop where
  main : ∀ o (j : {j // CompactWide.Retained j}), 3759 ≤ j.val → j.val < 6274 → a.main o j = b.main o j
  fixed : a.fixed = b.fixed
  publicInput : a.publicInput = b.publicInput
  first : a.first = b.first
  last : a.last = b.last
  transition : a.transition = b.transition

set_option maxRecDepth 16384 in
private theorem safe_refs {i : Nat} {op : Op} (ok : safeAt i op = true) : earlierRefs i op := by
  cases op <;> simp_all [safeAt,earlierRefs]

private theorem eval_agrees {a b : Inputs} (same : Agreement a b) {i : Nat} {op : Op}
    (ok : safeAt i op = true) (x y : Nat → K)
    (ih : ∀ j, j < i → permitted j = true → x j = y j) : evalOp a x op = evalOp b y op := by
  cases op with
  | main o j =>
    have bounds : 3759 ≤ j ∧ j < 6274 := of_decide_eq_true ok
    simpa only [evalOp,dite_eq_left (Or.inr bounds.1 : CompactWide.Retained j)] using same.main o ⟨j,Or.inr bounds.1⟩ bounds.1 bounds.2
  | fixed o j => simp only [evalOp,same.fixed]
  | pub j => simp only [evalOp,same.publicInput]
  | first => exact same.first
  | last => exact same.last
  | transition => exact same.transition
  | lit => rfl
  | consumer f j => cases ok
  | neg u =>
    simp only [safeAt,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [evalOp,ih u ok.1 ok.2]
  | add u v | sub u v | mul u v =>
    simp only [safeAt,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [evalOp,ih u ok.1.1 ok.1.2,ih v ok.2.1 ok.2.2]

private theorem node_agrees {a b : Inputs} (same : Agreement a b) (i : Nat)
    (hi : i < air.nodes.size) (safe : permitted i = true) : nodeValue a i = nodeValue b i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ok := safe_node hi safe
    have refs := safe_refs ok
    exact (node_eq a hi rfl refs).trans ((eval_agrees same ok _ _
      (fun j lt hj => ih j lt (Nat.lt_trans lt hi) hj)).trans (node_eq b hi rfl refs).symm)

theorem signature_value {a b : Inputs} (same : Agreement a b) (i : Fin 2640) :
    nodeValue a (root (2638+i.val)) = nodeValue b (root (2638+i.val)) := by
  have hk : 2638+i.val < air.roots.size := by change _ < 5278; omega
  obtain ⟨hi,allow⟩ := rootFacts _ hk
  exact node_agrees same _ hi (allow (by omega))

theorem root_bound (k : Nat) (hk : k < air.roots.size) : root k < air.nodes.size := (rootFacts k hk).1

end Specie.Block.CompactSignatureSupport
