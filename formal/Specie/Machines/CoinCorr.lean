import Specie.Machines.WitnessSel
import Specie.Machines.SegGrammar
import Mathlib.Tactic

/-!
Correspondence between commit-row coins and segment specs.

`commitCoins` (what the witness record loads into the commit rows) and `segSpecsOf` (what the op
digest folds) are two lists over the same body in the same order. Position by position they
correspond: a coinbase, input or output segment's spec has `right = H.P (H.P aw ow) salt` of its
coin; a lock tail's is `H.P aw mc` with a zero slot; a register tail's is `H.P cid cid` with a
zero slot; a release's leaf is the commitment of its derived coin; a matured insert has no
recorded coin.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.CoinCorr

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel

variable {Sig : Type}

def CR (H : Prim) (oc : Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word)) (a : OpSpec) : Prop :=
  match oc with
  | none => a.op = 2
  | some (aw, ow, sl) =>
      (a.op ≤ 1 ∧ (∃ amt, aw = amountWord amt) ∧ a.right = H.P (H.P aw ow) sl)
      ∨ (a.op = 3 ∧ (∃ amt, aw = amountWord amt) ∧ a.right = H.P aw ow ∧ a.slot = 0)
      ∨ (a.op = 5 ∧ aw = ow ∧ a.right = H.P aw ow ∧ a.slot = 0)
      ∨ (a.op = 4 ∧ (∃ amt, aw = amountWord amt) ∧ a.leaf = H.P (H.P aw ow) sl)

theorem forall₂_flatMap {α γ δ : Type} {R : γ → δ → Prop} (l : List α) (f : α → List γ) (g : α → List δ)
    (h : ∀ x ∈ l, List.Forall₂ R (f x) (g x)) : List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem corr_tx (H : Prim) (k : Nat) (tx : Tx Sig) :
    List.Forall₂ (CR H)
      (tx.inputs.map (fun i => some (amountWord i.coin.amount, i.coin.owner, i.coin.salt))
        ++ (tx.outputs.map (fun o => some (amountWord o.coin.amount, o.coin.owner, o.coin.salt))
        ++ (match tx.kind with
            | .spend => []
            | .lock a cid mc => [some (amountWord a, mc, cid.chainId)]
            | .register cid _ => [some (cid, cid, Specie.Machines.LockAuth.ZERO)])))
      (txSpecs H k tx) := by
  unfold txSpecs
  simp only [List.append_assoc]
  refine List.rel_append ?_ (List.rel_append ?_ ?_)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun i _ => ?_)
    left; exact ⟨by simp, ⟨_, rfl⟩, rfl⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun o _ => ?_)
    left; exact ⟨by simp, ⟨_, rfl⟩, rfl⟩
  · cases tx.kind with
    | spend => exact List.Forall₂.nil
    | lock a cid mc => exact List.Forall₂.cons (Or.inr (Or.inl ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩)) List.Forall₂.nil
    | register cid p => exact List.Forall₂.cons (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) List.Forall₂.nil

theorem corr_all (H : Prim) (b : Body Sig) : List.Forall₂ (CR H) (commitCoins H b) (segSpecsOf H b) := by
  unfold commitCoins segSpecsOf opSpecs
  simp only [List.append_assoc]
  refine List.rel_append ?_ (List.rel_append ?_ (List.rel_append ?_ ?_))
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun c _ => ?_)
    left; exact ⟨by simp, ⟨_, rfl⟩, rfl⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun m _ => ?_)
    simp [CR]
  · refine forall₂_flatMap _ _ _ (fun k _ => ?_)
    cases b.txs[k]? with
    | none => exact List.Forall₂.nil
    | some tx => dsimp only; exact corr_tx H (k + 1) tx
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun r _ => ?_)
    exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨_, rfl⟩, rfl⟩))

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (hf : List.Forall₂ R l1 l2) :
    ∀ (j : Nat) (a : β), l2[j]? = some a → ∃ x, l1[j]? = some x ∧ R x a := by
  induction hf with
  | nil => intro j a ha; simp at ha
  | cons hr _ ih =>
    intro j a ha
    cases j with
    | zero => simp at ha; subst ha; exact ⟨_, by simp, hr⟩
    | succ j => obtain ⟨x, hx, hrx⟩ := ih j a (by simpa using ha); exact ⟨x, by simpa using hx, hrx⟩

/-- If segment j has spec a, the record's coin for j corresponds to it. -/
theorem corr_at (H : Prim) (b : Body Sig) (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a) :
    ∃ oc, (commitCoins H b)[j]? = some oc ∧ CR H oc a :=
  forall₂_getElem (corr_all H b) j a ha

/-- Nullifier agreement: a release's `right` is `H.P leaf nf`, and no other op is a release. -/
def NR (H : Prim) (onf : Option Specie.Machines.LockAuth.Word) (a : OpSpec) : Prop :=
  match onf with
  | none => a.op ≠ 4
  | some nf => a.op = 4 ∧ a.right = H.P a.leaf nf

theorem nf_corr_all (H : Prim) (b : Body Sig) : List.Forall₂ (NR H) (segNF H b) (segSpecsOf H b) := by
  unfold segNF segSpecsOf opSpecs
  simp only [List.append_assoc]
  refine List.rel_append ?_ (List.rel_append ?_ (List.rel_append ?_ ?_))
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun c _ => ?_)
    simp [NR]
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun m _ => ?_)
    simp [NR]
  · refine forall₂_flatMap _ _ _ (fun k _ => ?_)
    cases b.txs[k]? with
    | none => exact List.Forall₂.nil
    | some tx =>
      dsimp only
      rw [List.forall₂_map_left_iff]
      refine List.forall₂_same.2 (fun x hx => ?_)
      have := (Specie.Machines.SegGrammar.txSpecs_ops H (k + 1) tx x hx).2
      simp only [NR]; omega
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun r _ => ?_)
    exact ⟨rfl, rfl⟩

theorem nf_corr_at (H : Prim) (b : Body Sig) (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a) :
    ∃ onf, (segNF H b)[j]? = some onf ∧ NR H onf a :=
  forall₂_getElem (nf_corr_all H b) j a ha

end Specie.Machines.CoinCorr
