import Specie.Block.CompactSoundness

/-!
Reads equations out of the compact AIR's retained constraint program. A `Pattern` is a small
expression that is matched, by decidable check, against an instruction of the retained DAG and
its earlier dependencies; a match proves the instruction's value equals the pattern's value.
Matching a pattern at an assertion root then proves the pattern evaluates to zero on any
assignment that satisfies the retained program.
-/

namespace Specie.Block.CompactSoundness
open Specie.Poseidon2 Specie.Block.CompactRetainedProgram

/-- A subexpression of the retained DAG; irrelevant inputs may stay unexpanded as an instruction. -/
inductive Pattern where
  | op (v : Op) | add (a b : Pattern) | sub (a b : Pattern) | mul (a b : Pattern)

def Pattern.eval (e : Inputs) : Pattern → K
  | .op v => evalOp e (nodeValue e) v
  | .add a b => a.eval e + b.eval e
  | .sub a b => a.eval e - b.eval e
  | .mul a b => a.eval e * b.eval e

instance (i v) : Decidable (earlierRefs i v) := by cases v <;> unfold earlierRefs <;> infer_instance

def Pattern.matches (p : Pattern) (i : Nat) : Bool :=
  decide (i < air.nodes.size) && match p with
  | .op v => decide (instruction i = v) && decide (earlierRefs i v)
  | .add a b => match instruction i with
    | .add x y => decide (x < i ∧ y < i) && (a.matches x && b.matches y)
    | _ => false
  | .sub a b => match instruction i with
    | .sub x y => decide (x < i ∧ y < i) && (a.matches x && b.matches y)
    | _ => false
  | .mul a b => match instruction i with
    | .mul x y => decide (x < i ∧ y < i) && (a.matches x && b.matches y)
    | _ => false

/-- If a pattern matches node `i`, the node's value equals the pattern's value. -/
theorem Pattern.value {p : Pattern} {i : Nat} (h : p.matches i = true) (e : Inputs) :
    nodeValue e i = p.eval e := by
  induction p generalizing i with
  | op v =>
    simp only [Pattern.matches,Bool.and_eq_true,decide_eq_true_eq] at h
    exact node_eq e h.1 h.2.1 h.2.2
  | add a b ia ib =>
    simp only [Pattern.matches,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hi,h⟩ := h
    split at h <;> try contradiction
    rename_i x y op
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [node_eq e hi op h.1]; exact congrArg₂ (· + ·) (ia h.2.1) (ib h.2.2)
  | sub a b ia ib =>
    simp only [Pattern.matches,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hi,h⟩ := h
    split at h <;> try contradiction
    rename_i x y op
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [node_eq e hi op h.1]; exact congrArg₂ (· - ·) (ia h.2.1) (ib h.2.2)
  | mul a b ia ib =>
    simp only [Pattern.matches,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hi,h⟩ := h
    split at h <;> try contradiction
    rename_i x y op
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [node_eq e hi op h.1]; exact congrArg₂ (· * ·) (ia h.2.1) (ib h.2.2)

/-- Certify an actual assertion slot and its dependencies before using its equation. -/
def Pattern.atRoot (p : Pattern) (k : Nat) : Bool :=
  decide (k < air.roots.size) && p.matches (root k)

/-- A pattern certified at an assertion root evaluates to zero under the retained program. -/
theorem Pattern.zero {p : Pattern} {k : Nat} (ok : p.atRoot k = true) (h : RetainedSat e) : p.eval e = 0 := by
  simp only [atRoot,Bool.and_eq_true,decide_eq_true_eq] at ok
  have bound : root k < air.nodes.size := by
    have H := ok.2; cases p <;> simp only [Pattern.matches,Bool.and_eq_true,decide_eq_true_eq] at H <;> exact H.1
  rw [← value ok.2 e]; exact asserted_eq_zero h ok.1 rfl bound

end Specie.Block.CompactSoundness
