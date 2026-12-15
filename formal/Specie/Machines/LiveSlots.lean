import Specie.Machines.RailInst
import Specie.Machines.BdWeld
import Specie.Machines.WitnessFold

/-!
The live state map at a state op.
The slots of the state ops (op in {0, 1, 2, 4}) of the op list are pairwise distinct, so the map
left by the ops before an op still holds, at that op's slot, the entering state's value.
This is `hold`: a delete finds its coin where the parent left it,
and an insert finds its slot empty.
The final theorem gives hold and the next-map equation for every segment.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.LiveSlots

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.LockAuth

/-- The ops that read or write the state map. -/
def IsStateOp (a : OpSpec) : Prop := a.op = 0 ∨ a.op = 1 ∨ a.op = 2 ∨ a.op = 4

instance (a : OpSpec) : Decidable (IsStateOp a) := by unfold IsStateOp; infer_instance

def stateSlots (ops : List OpSpec) : List Nat := (ops.filter (fun a => decide (IsStateOp a))).map (·.slot)

theorem specStep_other (s : State) (x : OpSpec) (k : Nat) (hk : IsStateOp x → x.slot ≠ k) : specStep s x k = s k := by
  unfold specStep
  by_cases h0 : x.op = 0
  · rw [if_pos h0]; simp only [State.clear]; rw [if_neg]; exact fun e => hk (Or.inl h0) e.symm
  · by_cases h1 : x.op = 1 ∨ x.op = 2 ∨ x.op = 4
    · rw [if_neg h0, if_pos h1]; simp only [State.write]
      rw [if_neg]; exact fun e => hk (by unfold IsStateOp; omega) e.symm
    · rw [if_neg h0, if_neg h1]

/-- The ops before a state op leave its slot as the entering state had it. -/
theorem untouched_fold (a : OpSpec) (ha : IsStateOp a) :
    ∀ (pre post : List OpSpec) (st0 : State), (stateSlots (pre ++ a :: post)).Nodup → (pre.foldl specStep st0) a.slot = st0 a.slot := by
  intro pre
  induction pre with
  | nil => intro post st0 _; rfl
  | cons x pre ih =>
    intro post st0 hnd
    simp only [List.cons_append, List.foldl_cons]
    have hnd0 : (stateSlots (x :: (pre ++ a :: post))).Nodup := hnd
    clear hnd
    have hx : IsStateOp x → x.slot ≠ a.slot := by
      intro hxs e
      unfold stateSlots at hnd0
      rw [List.filter_cons_of_pos (by simpa using hxs)] at hnd0
      simp only [List.map_cons, List.nodup_cons] at hnd0
      apply hnd0.1
      rw [e]
      simp only [List.mem_map, List.mem_filter]
      exact ⟨a, ⟨List.mem_append_right _ (List.mem_cons_self), by simpa using ha⟩, rfl⟩
    have hnd' : (stateSlots (pre ++ a :: post)).Nodup := by
      unfold stateSlots at hnd0 ⊢
      by_cases hxs : IsStateOp x
      · rw [List.filter_cons_of_pos (by simpa using hxs)] at hnd0
        simp only [List.map_cons, List.nodup_cons] at hnd0; exact hnd0.2
      · rw [List.filter_cons_of_neg (by simpa using hxs)] at hnd0; exact hnd0
    rw [ih post _ hnd', specStep_other _ x _ hx]

theorem stateSlots_append (l1 l2 : List OpSpec) : stateSlots (l1 ++ l2) = stateSlots l1 ++ stateSlots l2 := by
  simp [stateSlots, List.filter_append]

theorem stateSlots_flatMap {α : Type} (l : List α) (f : α → List OpSpec) :
    stateSlots (l.flatMap f) = l.flatMap (fun x => stateSlots (f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, stateSlots_append, ih]

theorem flatMap_interleave_perm {α β : Type} (l : List α) (f g : α → List β) :
    (l.flatMap (fun x => f x ++ g x)).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih =>
    simp only [List.flatMap_cons]
    have h1 : (f x ++ g x ++ l.flatMap (fun x => f x ++ g x)).Perm (f x ++ g x ++ (l.flatMap f ++ l.flatMap g)) :=
      List.Perm.append_left _ ih
    refine h1.trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    exact (List.perm_append_comm_assoc _ _ _)

theorem stateSlots_txSpecs (H : Prim) (k : Nat) (tx : Tx Sig) :
    stateSlots (txSpecs H k tx) = tx.inputs.map (·.slot) ++ tx.outputs.map (·.slot) := by
  unfold stateSlots txSpecs
  cases tx.kind <;> simp [List.filter_append, List.filter_map, Function.comp_def, IsStateOp]

/-- The state ops' slots are the consumed and the written slots. -/
theorem stateSlots_opSpecs_perm (H : Prim) (b : Body Sig) :
    (stateSlots (opSpecs H b)).Perm (consumedSlots b ++ writtenSlots b) := by
  unfold opSpecs
  rw [stateSlots_append, stateSlots_append, stateSlots_flatMap]
  rw [Specie.Machines.BdWeld.range_flatMap_eq b.txs _ (fun tx => tx.inputs.map (·.slot) ++ tx.outputs.map (·.slot)) (fun j hj => ?_)]
  swap
  · have hj' : b.txs[j]? = some b.txs[j] := List.getElem?_eq_getElem hj
    simp only [hj']; exact stateSlots_txSpecs H (j + 1) b.txs[j]
  have hm : stateSlots (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec))) = b.matured.map (·.2) := by
    simp [stateSlots, List.filter_map, Function.comp_def, IsStateOp]
  have hr : stateSlots (b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)))
      = b.releases.map (·.slot) := by
    simp [stateSlots, List.filter_map, Function.comp_def, IsStateOp]
  rw [hm, hr]
  unfold consumedSlots writtenSlots
  have hp := flatMap_interleave_perm b.txs (fun tx => tx.inputs.map (·.slot)) (fun tx => tx.outputs.map (·.slot))
  rw [List.perm_iff_count]
  intro x
  have := hp.count_eq x
  simp only [List.count_append] at this ⊢
  omega

open Specie.Machines.WitnessSel Specie.Machines.WitnessFold Specie.Machines.RailInst

/-- The slot a segment's rail path uses: the op's own past the coinbase, else a free slot. -/
noncomputable def slotOf (H : Prim) {Sig : Type} (b : Body Sig) (fs : Nat → Nat) (j : Nat) : Nat :=
  match (segSpecsOf H b)[j]? with
  | some a => if IsStateOp a ∧ b.coinbase.length ≤ j then a.slot else fs j
  | none => fs j

theorem seg_cb_op (H : Prim) {Sig : Type} (b : Body Sig) (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a)
    (hj : j < b.coinbase.length) : a.op = 1 := by
  have hlen : j < (b.coinbase.map (fun c => (⟨1, 0, 0, commit H c, commit H c, 0⟩ : OpSpec))).length := by simpa using hj
  unfold segSpecsOf at ha
  rw [List.getElem?_append_left hlen] at ha
  simp [List.getElem?_map, List.getElem?_eq_getElem hj] at ha
  rw [← ha]

theorem seg_op_index (H : Prim) {Sig : Type} (b : Body Sig) (j : Nat) (hj : b.coinbase.length ≤ j) :
    (segSpecsOf H b)[j]? = (opSpecs H b)[j - b.coinbase.length]? := by
  unfold segSpecsOf
  rw [List.getElem?_append_right (by simpa using hj)]
  simp

theorem live_succ (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (j : Nat) (hj : b.coinbase.length ≤ j) :
    liveBefore H b st0 (j + 1) = match (opSpecs H b)[j - b.coinbase.length]? with
      | some a => specStep (liveBefore H b st0 j) a
      | none => liveBefore H b st0 j := by
  unfold liveBefore
  rw [show j + 1 - b.coinbase.length = (j - b.coinbase.length) + 1 by omega]
  cases hk : (opSpecs H b)[j - b.coinbase.length]? with
  | none =>
    have hl : (opSpecs H b).length ≤ j - b.coinbase.length := by
      by_contra hc; rw [List.getElem?_eq_getElem (by omega)] at hk; simp at hk
    simp only [List.take_of_length_le hl, List.take_of_length_le (by omega : (opSpecs H b).length ≤ j - b.coinbase.length + 1)]
  | some a => rw [List.take_succ, hk]; simp [List.foldl_append]

theorem live_early (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (j : Nat) (hj : j < b.coinbase.length) :
    liveBefore H b st0 j = st0 ∧ liveBefore H b st0 (j + 1) = st0 := by
  unfold liveBefore
  rw [show j - b.coinbase.length = 0 by omega, show j + 1 - b.coinbase.length = 0 by omega]
  simp

/-- Hold and next-map equation for every segment: live map, path slot, maps before and after. -/
theorem live_semantics (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (fs : Nat → Nat) (segs : Nat)
    (hnd : (stateSlots (opSpecs H b)).Nodup)
    (hdel : ∀ a ∈ opSpecs H b, a.op = 0 → st0 a.slot = a.leaf)
    (hins : ∀ a ∈ opSpecs H b, (a.op = 1 ∨ a.op = 2 ∨ a.op = 4) → st0 a.slot = ZERO)
    (hfs : ∀ j, j < segs → liveBefore H b st0 j (fs j) = ZERO) :
    ∀ j, j < segs →
      liveBefore H b st0 j (slotOf H b fs j) = leafOld H b j
      ∧ liveBefore H b st0 (j + 1) = fun k => if k = slotOf H b fs j then leafNew H b j else liveBefore H b st0 j k := by
  intro j hj
  by_cases hcb : j < b.coinbase.length
  ·
    obtain ⟨e0, e1⟩ := live_early H b st0 j hcb
    have hlo : leafOld H b j = ZERO ∧ leafNew H b j = ZERO := by
      cases ha : (segSpecsOf H b)[j]? with
      | none => simp [leafOld, leafNew, ha]
      | some a =>
        have := seg_cb_op H b j a ha hcb
        simp [leafOld, leafNew, ha, this]; omega
    have hsl : slotOf H b fs j = fs j := by
      unfold slotOf; cases ha : (segSpecsOf H b)[j]? with
      | none => rfl
      | some a => simp [show ¬ b.coinbase.length ≤ j by omega]
    have hz := hfs j hj
    refine ⟨by rw [hsl, hlo.1]; exact hz, ?_⟩
    rw [e1, hsl, hlo.2]
    funext k
    by_cases hk : k = fs j
    · subst hk; simp; rw [e0] at hz; first | exact hz | exact hz.symm
    · simp [hk, e0]
  · have hge : b.coinbase.length ≤ j := by omega
    have hidx := seg_op_index H b j hge
    cases hk : (opSpecs H b)[j - b.coinbase.length]? with
    | none =>
      have hsucc : liveBefore H b st0 (j + 1) = liveBefore H b st0 j := by rw [live_succ H b st0 j hge, hk]
      have ha : (segSpecsOf H b)[j]? = none := by rw [hidx, hk]
      have hsl : slotOf H b fs j = fs j := by unfold slotOf; rw [ha]
      have hlo : leafOld H b j = ZERO ∧ leafNew H b j = ZERO := by simp [leafOld, leafNew, ha]
      have hz := hfs j hj
      refine ⟨by rw [hsl, hlo.1]; exact hz, ?_⟩
      rw [hsucc, hsl, hlo.2]
      funext k
      by_cases hk' : k = fs j
      · subst hk'; simp; first | exact hz | exact hz.symm
      · simp [hk']
    | some a =>
      have hsucc : liveBefore H b st0 (j + 1) = specStep (liveBefore H b st0 j) a := by rw [live_succ H b st0 j hge, hk]
      have ha : (segSpecsOf H b)[j]? = some a := by rw [hidx, hk]
      have hmem : a ∈ opSpecs H b := List.mem_of_getElem? hk
      by_cases hst : IsStateOp a
      · have hsl : slotOf H b fs j = a.slot := by unfold slotOf; rw [ha]; simp [hst, hge]
        have hsplit : opSpecs H b = (opSpecs H b).take (j - b.coinbase.length) ++ a :: (opSpecs H b).drop (j - b.coinbase.length + 1) := by
          have hlt : j - b.coinbase.length < (opSpecs H b).length := by
            by_contra hc; rw [List.getElem?_eq_none (by omega)] at hk; simp at hk
          have : (opSpecs H b)[j - b.coinbase.length] = a := by rw [List.getElem?_eq_getElem hlt] at hk; simpa using hk
          conv_lhs => rw [← List.take_append_drop (j - b.coinbase.length) (opSpecs H b)]
          rw [List.drop_eq_getElem_cons hlt, this]
        have hun := untouched_fold a hst ((opSpecs H b).take (j - b.coinbase.length)) ((opSpecs H b).drop (j - b.coinbase.length + 1)) st0
          (by rw [← hsplit]; exact hnd)
        have hlive : liveBefore H b st0 j a.slot = st0 a.slot := by unfold liveBefore; exact hun
        refine ⟨?_, ?_⟩
        · rw [hsl, hlive]
          by_cases h0 : a.op = 0
          · simp [leafOld, ha, h0]; exact hdel a hmem h0
          · simp [leafOld, ha, h0]; exact hins a hmem (by unfold IsStateOp at hst; omega)
        · rw [hsucc, hsl]
          funext k
          unfold specStep
          by_cases h0 : a.op = 0
          · simp [leafNew, ha, h0, State.clear, show ¬ (a.op = 1) by omega, show ¬ (a.op = 2) by omega, show ¬ (a.op = 4) by omega]
          · have h124 : a.op = 1 ∨ a.op = 2 ∨ a.op = 4 := by unfold IsStateOp at hst; omega
            simp [leafNew, ha, h0, State.write, h124, hge]
      ·
        have hsl : slotOf H b fs j = fs j := by unfold slotOf; rw [ha]; simp [hst]
        have hop : ¬ (a.op = 0 ∨ a.op = 1 ∨ a.op = 2 ∨ a.op = 4) := hst
        have hlo : leafOld H b j = ZERO ∧ leafNew H b j = ZERO := by
          simp [leafOld, leafNew, ha]; omega
        have hz := hfs j hj
        have hid : specStep (liveBefore H b st0 j) a = liveBefore H b st0 j := by
          unfold specStep; rw [if_neg (by omega), if_neg (by omega)]
        refine ⟨by rw [hsl, hlo.1]; exact hz, ?_⟩
        rw [hsucc, hid, hsl, hlo.2]
        funext k
        by_cases hk' : k = fs j
        · subst hk'; simp; first | exact hz | exact hz.symm
        · simp [hk']

end Specie.Machines.LiveSlots
