import Specie.Machines.RailRecord

/-!
Slot premises of the state rail, derived from the block's validity facts.
The live-slot semantics and the rail record need the state ops' slots pairwise distinct, a delete's
slot to hold its coin in the parent, an insert's slot to be empty there, and every used slot to lie
in the tree. These follow from the block rules: inputs exist, outputs and inserts land in empty
slots, slots are in range, no slot is reused or double-written, and a spent coin's commitment is
not the empty sentinel.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.RailPremises

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.LockAuth Specie.Machines.LiveSlots

variable {Sig : Type} (H : Prim) (b : Body Sig) (st0 : State) (cap : Nat)

/-- Every op spec of a block is a matured insert, a transaction op or a release. -/
theorem mem_opSpecs (a : OpSpec) (ha : a ∈ opSpecs H b) :
    (∃ m ∈ b.matured, a = ⟨2, 0, m.2, m.1, m.1, 0⟩)
    ∨ (∃ k tx, b.txs[k]? = some tx ∧ ((∃ i ∈ tx.inputs, a = ⟨0, k + 1, i.slot, commit H i.coin, commit H i.coin, 0⟩)
        ∨ (∃ o ∈ tx.outputs, a = ⟨1, k + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩)
        ∨ a.op = 3 ∨ a.op = 5))
    ∨ (∃ r ∈ b.releases, a = ⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩) := by
  unfold opSpecs at ha
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ha
  rcases ha with (⟨m, hm, rfl⟩ | ⟨k, -, hk⟩) | ⟨r, hr, rfl⟩
  · exact Or.inl ⟨m, hm, rfl⟩
  · cases hkk : b.txs[k]? with
    | none => simp [hkk] at hk
    | some tx =>
      obtain ⟨kind, ins, outs, fm, ex⟩ := tx
      simp only [hkk, txSpecs, List.mem_append, List.mem_map] at hk
      refine Or.inr (Or.inl ⟨k, _, hkk, ?_⟩)
      rcases hk with (⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩) | hk
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr (Or.inl ⟨o, ho, rfl⟩)
      · cases kind with
        | spend => simp at hk
        | lock a' x mc => simp at hk; subst hk; simp
        | register cid x => simp at hk; subst hk; simp
  · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)

/-- Block validity facts give distinct slots, delete/insert slot contents and range. -/
theorem rail_slot_premises
    (hcons : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ i ∈ tx.inputs, st0 i.slot = commit H i.coin ∧ i.slot < cap)
    (houts : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs, st0 o.slot = ZERO ∧ o.slot < cap)
    (hmr : ∀ k ∈ b.matured.map (·.2) ++ b.releases.map (·.slot), k < cap ∧ st0 k = ZERO)
    (hnz : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (hnr : (consumedSlots b).Nodup) (hnw : (writtenSlots b).Nodup) :
    (stateSlots (opSpecs H b)).Nodup
    ∧ (∀ a ∈ opSpecs H b, a.op = 0 → st0 a.slot = a.leaf)
    ∧ (∀ a ∈ opSpecs H b, (a.op = 1 ∨ a.op = 2 ∨ a.op = 4) → st0 a.slot = ZERO)
    ∧ (∀ a ∈ opSpecs H b, IsStateOp a → a.slot < cap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    refine ((stateSlots_opSpecs_perm H b).nodup_iff).2 ?_
    rw [List.nodup_append]
    refine ⟨hnr, hnw, ?_⟩
    intro x hx y hy hxy; subst hxy
    unfold consumedSlots at hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨tx, htx, i, hi, rfl⟩ := hx
    obtain ⟨k, hkl, hkeq⟩ := List.getElem_of_mem htx
    have hkk : b.txs[k]? = some tx := by rw [List.getElem?_eq_getElem hkl, hkeq]
    have hz := (hcons k tx hkk i hi).1
    have hy' : st0 i.slot = ZERO := by
      unfold writtenSlots at hy
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hy
      rcases hy with (⟨tx', htx', o, ho, he⟩ | ⟨m, hm, he⟩) | ⟨r, hr, he⟩
      · obtain ⟨k', hkl', hkeq'⟩ := List.getElem_of_mem htx'
        have hkk' : b.txs[k']? = some tx' := by rw [List.getElem?_eq_getElem hkl', hkeq']
        rw [← he]; exact (houts k' tx' hkk' o ho).1
      · rw [← he]; exact (hmr _ (by simp only [List.mem_append, List.mem_map]; exact Or.inl ⟨m, hm, rfl⟩)).2
      · rw [← he]; exact (hmr _ (by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨r, hr, rfl⟩)).2
    exact hnz k tx hkk i hi (by rw [← hz]; exact hy')
  · intro a ha h0
    rcases mem_opSpecs H b a ha with ⟨m, -, rfl⟩ | ⟨k, tx, hk, ⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩ | h3 | h5⟩ | ⟨r, -, rfl⟩
    · simp at h0
    · exact (hcons k tx hk i hi).1
    · simp at h0
    · omega
    · omega
    · simp at h0
  · intro a ha h124
    rcases mem_opSpecs H b a ha with ⟨m, hm, rfl⟩ | ⟨k, tx, hk, ⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩ | h3 | h5⟩ | ⟨r, hr, rfl⟩
    · exact (hmr _ (by simp only [List.mem_append, List.mem_map]; exact Or.inl ⟨m, hm, rfl⟩)).2
    · simp at h124
    · exact (houts k tx hk o ho).1
    · omega
    · omega
    · exact (hmr _ (by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨r, hr, rfl⟩)).2
  · intro a ha hst
    rcases mem_opSpecs H b a ha with ⟨m, hm, rfl⟩ | ⟨k, tx, hk, ⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩ | h3 | h5⟩ | ⟨r, hr, rfl⟩
    · exact (hmr _ (by simp only [List.mem_append, List.mem_map]; exact Or.inl ⟨m, hm, rfl⟩)).1
    · exact (hcons k tx hk i hi).2
    · exact (houts k tx hk o ho).2
    · unfold IsStateOp at hst; omega
    · unfold IsStateOp at hst; omega
    · exact (hmr _ (by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨r, hr, rfl⟩)).1

end Specie.Block.RailPremises
