import Specie.Machines.TxToState
import Mathlib.Tactic

/-!
Links the wire body to the trace through `executionRoot`.

The node checks `header.executionRoot = fold(opTable body)` on the wire body (ExecRootMismatch); the
block proof establishes `header.executionRoot = fold(opList trace)`. So the trace's executed op list
is the wire's op table, or this block exhibits a concrete collision of the fold (`OpFoldCollision`).
One level down, equal leaves `h2(opWord ‖ right)` have equal components, or exhibit a compression
collision (`LeafCollision`). Result: every executed op of the trace is, component for component, a
wire op at the same position; each delete row consumes exactly the commitment of a wire input.
Both collision alternatives are trace-local; no global hash property is assumed.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Protocol.ExecLink
open Specie.Trace Specie.Machines.LockAuth Specie.Protocol

variable {Sig : Type} {t : Trace} {P : Word → Word → Word}

/-- The gated op rows strictly before row `r`, in row order. -/
def opRows (t : Trace) : Nat → List Nat
  | 0 => []
  | r + 1 => opRows t r ++ (if Specie.Machines.OpDigest.opGate t r = 0 then [] else [r])

theorem opList_eq_map : ∀ r, Specie.Machines.OpDigest.opList t P r = (opRows t r).map (fun r => P (Specie.Machines.OpDigest.opWord t r) (word t r 1018)) := by
  intro r; induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Specie.Machines.OpDigest.opList, opRows, ih, List.map_append]
    by_cases hg : Specie.Machines.OpDigest.opGate t r = 0 <;> simp [hg]

theorem opRows_mem (r : Nat) (hg : Specie.Machines.OpDigest.opGate t r ≠ 0) : ∀ r', r < r' → r ∈ opRows t r' := by
  intro r' hr; induction r' with
  | zero => omega
  | succ r' ih =>
    simp only [opRows]
    by_cases hq : r = r'
    · subst hq; simp [hg]
    · exact List.mem_append_left _ (ih (by omega))

/-- One wire op: type, 1-based tx index (0 for matured inserts), slot, right operand. -/
structure OpSpec where
  op : Nat
  txi : Nat
  slot : Nat
  right : Word
  leaf : Word
  -- spec: def:release
  gross : Nat

def specWord (s : OpSpec) : Word :=
  w fun i => if i = 0 then s.op else if i = 1 then s.txi
    else if i = 2 then (s.slot % 65536 : Nat) else if i = 3 then (s.slot / 65536 : Nat)
    else if i = 4 then (s.gross % 65536 : Nat) else if i = 5 then (s.gross / 65536 : Nat) else 0
def specLeaf (H : Prim) (s : OpSpec) : Word := H.P (specWord s) s.right

theorem specLeaf_opLeaf (H : Prim) (op txi slot : Nat) (right leaf : Word) :
    specLeaf H ⟨op, txi, slot, right, leaf, 0⟩ = opLeaf H op txi slot right := by
  simp only [specLeaf, specWord, opLeaf, Nat.zero_mod, Nat.zero_div, Nat.cast_zero, ite_self]

theorem specLeaf_relLeaf (H : Prim) (txi slot gross : Nat) (right leaf : Word) :
    specLeaf H ⟨4, txi, slot, right, leaf, gross⟩ = relLeaf H txi slot gross right := rfl

def txSpecs (H : Prim) (k : Nat) (tx : Tx Sig) : List OpSpec :=
  tx.inputs.map (fun i => ⟨0, k, i.slot, commit H i.coin, commit H i.coin, 0⟩)
  ++ tx.outputs.map (fun o => ⟨1, k, o.slot, commit H o.coin, commit H o.coin, 0⟩)
  ++ (match tx.kind with
      | .spend => []
      | .lock a _ mc => [⟨3, k, 0, H.P (amountWord a) mc, ZERO, 0⟩]
      | .register cid _ => [⟨5, k, 0, H.P cid cid, ZERO, 0⟩])

def opSpecs (H : Prim) (b : Body Sig) : List OpSpec :=
  b.matured.map (fun m => ⟨2, 0, m.2, m.1, m.1, 0⟩)
  ++ (List.range b.txs.length).flatMap (fun k => match b.txs[k]? with | some tx => txSpecs H (k + 1) tx | none => [])
  ++ b.releases.map (fun r => ⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩)

theorem txOps_eq_map (H : Prim) (k : Nat) (tx : Tx Sig) : txOps H k tx = (txSpecs H k tx).map (specLeaf H) := by
  obtain ⟨kind, ins, outs, fm, ex⟩ := tx
  cases kind <;>
    simp only [txOps, txSpecs, List.map_append, List.map_map, List.map_cons, List.map_nil,
      Function.comp_def, specLeaf_opLeaf] <;> (try rfl)

theorem opTable_eq_map (H : Prim) (b : Body Sig) : opTable H b = (opSpecs H b).map (specLeaf H) := by
  simp only [opTable, opSpecs, List.map_append, List.map_map, List.map_flatMap,
    Function.comp_def, specLeaf_opLeaf, specLeaf_relLeaf]
  congr 1
  congr 1
  congr 1
  funext k
  cases b.txs[k]? with
  | none => rfl
  | some tx => exact txOps_eq_map H (k + 1) tx

theorem spec_of_op0 (H : Prim) (b : Body Sig) (s : OpSpec) (hs : s ∈ opSpecs H b) (h0 : s.op = 0) :
    ∃ k : Nat, ∃ tx : Tx Sig, b.txs[k]? = some tx ∧ ∃ inp ∈ tx.inputs, s = ⟨0, k + 1, inp.slot, commit H inp.coin, commit H inp.coin, 0⟩ := by
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
  rcases hs with (⟨m, _, hm⟩ | ⟨k, hk, hks⟩) | ⟨r, _, hr⟩
  · subst hm; simp at h0
  · refine ⟨k, ?_⟩
    cases htx : b.txs[k]? with
    | none => rw [htx] at hks; simp at hks
    | some tx =>
      rw [htx] at hks
      refine ⟨tx, rfl, ?_⟩
      simp only [txSpecs, List.mem_append, List.mem_map] at hks
      rcases hks with (⟨inp, hinp, hi⟩ | ⟨o, _, ho⟩) | hb
      · exact ⟨inp, hinp, hi.symm⟩
      · subst ho; simp at h0
      · exfalso; cases hk' : tx.kind <;> rw [hk'] at hb <;> simp at hb
        · subst hb; simp at h0
        · subst hb; simp at h0
  · subst hr; simp at h0

theorem spec_of_op2 (H : Prim) (b : Body Sig) (s : OpSpec) (hs : s ∈ opSpecs H b) (h2 : s.op = 2) :
    ∃ m ∈ b.matured, s = ⟨2, 0, m.2, m.1, m.1, 0⟩ := by
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
  rcases hs with (⟨m, hm, hms⟩ | ⟨k, hk, hks⟩) | ⟨r, _, hr⟩
  · exact ⟨m, hm, hms.symm⟩
  · exfalso
    cases htx : b.txs[k]? with
    | none => rw [htx] at hks; simp at hks
    | some tx =>
      rw [htx] at hks
      simp only [txSpecs, List.mem_append, List.mem_map] at hks
      rcases hks with (⟨inp, _, hi⟩ | ⟨o, _, ho⟩) | hb
      · subst hi; simp at h2
      · subst ho; simp at h2
      · cases hk' : tx.kind <;> rw [hk'] at hb <;> simp at hb
        · subst hb; simp at h2
        · subst hb; simp at h2
  · subst hr; simp at h2

theorem spec_of_op4 (H : Prim) (b : Body Sig) (s : OpSpec) (hs : s ∈ opSpecs H b) (h4 : s.op = 4) :
    ∃ r ∈ b.releases, s = ⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ := by
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
  rcases hs with (⟨m, _, hm⟩ | ⟨k, hk, hks⟩) | ⟨r, hr, hrs⟩
  · subst hm; simp at h4
  · exfalso
    cases htx : b.txs[k]? with
    | none => rw [htx] at hks; simp at hks
    | some tx =>
      rw [htx] at hks
      simp only [txSpecs, List.mem_append, List.mem_map] at hks
      rcases hks with (⟨inp, _, hi⟩ | ⟨o, _, ho⟩) | hb
      · subst hi; simp at h4
      · subst ho; simp at h4
      · cases hk' : tx.kind <;> rw [hk'] at hb <;> simp at hb
        · subst hb; simp at h4
        · subst hb; simp at h4
  · exact ⟨r, hr, hrs.symm⟩

theorem spec_of_op1 (H : Prim) (b : Body Sig) (s : OpSpec) (hs : s ∈ opSpecs H b) (h1 : s.op = 1) :
    ∃ k : Nat, ∃ tx : Tx Sig, b.txs[k]? = some tx ∧ ∃ o ∈ tx.outputs, s = ⟨1, k + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ := by
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
  rcases hs with (⟨m, _, hm⟩ | ⟨k, hk, hks⟩) | ⟨r, _, hr⟩
  · subst hm; simp at h1
  · refine ⟨k, ?_⟩
    cases htx : b.txs[k]? with
    | none => rw [htx] at hks; simp at hks
    | some tx =>
      rw [htx] at hks
      refine ⟨tx, rfl, ?_⟩
      simp only [txSpecs, List.mem_append, List.mem_map] at hks
      rcases hks with (⟨inp, _, hi⟩ | ⟨o, ho, hoe⟩) | hb
      · subst hi; simp at h1
      · exact ⟨o, ho, hoe.symm⟩
      · exfalso; cases hk' : tx.kind <;> rw [hk'] at hb <;> simp at hb
        · subst hb; simp at h1
        · subst hb; simp at h1
  · subst hr; simp at h1

theorem spec_of_op3 (H : Prim) (b : Body Sig) (s : OpSpec) (hs : s ∈ opSpecs H b) (h3 : s.op = 3) :
    ∃ k : Nat, ∃ tx : Tx Sig, b.txs[k]? = some tx ∧ ∃ a cid mc, tx.kind = .lock a cid mc ∧ s = ⟨3, k + 1, 0, H.P (amountWord a) mc, ZERO, 0⟩ := by
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
  rcases hs with (⟨m, _, hm⟩ | ⟨k, hk, hks⟩) | ⟨r, _, hr⟩
  · subst hm; simp at h3
  · refine ⟨k, ?_⟩
    cases htx : b.txs[k]? with
    | none => rw [htx] at hks; simp at hks
    | some tx =>
      rw [htx] at hks
      refine ⟨tx, rfl, ?_⟩
      simp only [txSpecs, List.mem_append, List.mem_map] at hks
      rcases hks with (⟨inp, _, hi⟩ | ⟨o, _, hoe⟩) | hb
      · subst hi; simp at h3
      · subst hoe; simp at h3
      · cases hk' : tx.kind <;> rw [hk'] at hb <;> simp at hb
        · exact ⟨_, _, _, rfl, hb⟩
        · subst hb; simp at h3
  · subst hr; simp at h3

theorem spec_of_op5 (H : Prim) (b : Body Sig) (s : OpSpec) (hs : s ∈ opSpecs H b) (h5 : s.op = 5) :
    ∃ k : Nat, ∃ tx : Tx Sig, b.txs[k]? = some tx ∧ ∃ cid p, tx.kind = .register cid p ∧ s = ⟨5, k + 1, 0, H.P cid cid, ZERO, 0⟩ := by
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
  rcases hs with (⟨m, _, hm⟩ | ⟨k, hk, hks⟩) | ⟨r, _, hr⟩
  · subst hm; simp at h5
  · refine ⟨k, ?_⟩
    cases htx : b.txs[k]? with
    | none => rw [htx] at hks; simp at hks
    | some tx =>
      rw [htx] at hks
      refine ⟨tx, rfl, ?_⟩
      simp only [txSpecs, List.mem_append, List.mem_map] at hks
      rcases hks with (⟨inp, _, hi⟩ | ⟨o, _, hoe⟩) | hb
      · subst hi; simp at h5
      · subst hoe; simp at h5
      · cases hk' : tx.kind <;> rw [hk'] at hb <;> simp at hb
        · subst hb; simp at h5
        · exact ⟨_, _, rfl, hb⟩
  · subst hr; simp at h5

/-- The executed op list and the wire op table differ but have the same fold. -/
def OpFoldCollision (t : Trace) (P : Word → Word → Word) (H : Prim) (b : Body Sig) : Prop :=
  Specie.Machines.OpDigest.opList t P (t.T - 1) ≠ opTable H b
  ∧ (Specie.Machines.OpDigest.opList t P (t.T - 1)).foldl P ZERO = (opTable H b).foldl P ZERO

/-- At some position the trace leaf and wire leaf are equal `P` outputs on different inputs. -/
def LeafCollision (t : Trace) (P : Word → Word → Word) (H : Prim) (b : Body Sig) : Prop :=
  ∃ i, ∃ h1 : i < (opRows t (t.T - 1)).length, ∃ h2 : i < (opSpecs H b).length,
    (Specie.Machines.OpDigest.opWord t (opRows t (t.T - 1))[i] ≠ specWord (opSpecs H b)[i] ∨ word t (opRows t (t.T - 1))[i] 1018 ≠ (opSpecs H b)[i].right)
    ∧ P (Specie.Machines.OpDigest.opWord t (opRows t (t.T - 1))[i]) (word t (opRows t (t.T - 1))[i] 1018) = P (specWord (opSpecs H b)[i]) (opSpecs H b)[i].right

theorem map_eq_pointwise2 {α α' β : Type} {f : α → β} {g : α' → β} {l1 : List α} {l2 : List α'} (h : l1.map f = l2.map g) :
    l1.length = l2.length ∧ ∀ i (h1 : i < l1.length) (h2 : i < l2.length), f l1[i] = g l2[i] := by
  have hl : l1.length = l2.length := by have := congrArg List.length h; simpa using this
  refine ⟨hl, fun i h1 h2 => ?_⟩
  have h' := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some] at h'
  exact Option.some.inj h'

/-- The exec link: the executed op list equals the wire op table, or the op fold collides. -/
theorem exec_link_of_native {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : AuthModP.ModPremises t segs h E P) (h3 : 3 ≤ h)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P) (H : Prim) (hP : H.P = P)
    (hdr : Header) (parentRoot : Word) (W : Specie.Machines.TxToState.StateWelds t hdr parentRoot) (hpos : 0 < segs)
    (b : Body Sig) (hnative : hdr.executionRoot = (opTable H b).foldl H.P ZERO) :
    Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b ∨ OpFoldCollision t P H b := by
  have htrace := (Specie.Machines.TxToState.block_roots_to_header M h3 Od FO hdr parentRoot W hpos).2
  rw [hP] at hnative
  by_cases heq : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b
  · exact Or.inl heq
  · exact Or.inr ⟨heq, htrace.symm.trans hnative⟩

/-- Equal leaf lists give equal op word and right operand at each position, or a collision. -/
theorem op_components (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hnc : ¬ LeafCollision t P H b) :
    (opRows t (t.T - 1)).length = (opSpecs H b).length
    ∧ ∀ i (h1 : i < (opRows t (t.T - 1)).length) (h2 : i < (opSpecs H b).length),
        Specie.Machines.OpDigest.opWord t (opRows t (t.T - 1))[i] = specWord (opSpecs H b)[i]
        ∧ word t (opRows t (t.T - 1))[i] 1018 = (opSpecs H b)[i].right := by
  rw [opList_eq_map, opTable_eq_map] at hlink
  obtain ⟨hl, hpt⟩ := map_eq_pointwise2 hlink
  refine ⟨hl, fun i h1 h2 => ?_⟩
  have hi := hpt i h1 h2
  simp only [specLeaf, hP] at hi
  by_contra hne
  apply hnc
  refine ⟨i, h1, h2, ?_, hi⟩
  by_contra hboth; push_neg at hboth; exact hne ⟨hboth.1, hboth.2⟩

/-- Every trace delete row is a wire input of the tx at its index, at its recorded slot. -/
theorem delete_is_wire_input (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hnc : ¬ LeafCollision t P H b)
    (r1 : Nat) (hr1 : r1 < t.T - 1) (hg : Specie.Machines.OpDigest.opGate t r1 ≠ 0)
    (txi lo hi : Int) (C : Word) (hw : Specie.Machines.OpDigest.opWord t r1 = Specie.Machines.TxToState.opW 0 txi lo hi) (hC : word t r1 1018 = C) :
    ∃ k : Nat, ∃ tx : Tx Sig, b.txs[k]? = some tx ∧ ∃ inp ∈ tx.inputs,
      txi = k + 1 ∧ lo = (inp.slot % 65536 : Nat) ∧ hi = (inp.slot / 65536 : Nat) ∧ C = commit H inp.coin := by
  obtain ⟨hl, hpt⟩ := op_components H hP b hlink hnc
  have hmem := opRows_mem r1 hg (t.T - 1) hr1
  obtain ⟨i, h1, hi⟩ := List.mem_iff_getElem.mp hmem
  have h2 : i < (opSpecs H b).length := by rw [← hl]; exact h1
  obtain ⟨hword, hright⟩ := hpt i h1 h2
  rw [hi, hw] at hword; rw [hi, hC] at hright
  set s := (opSpecs H b)[i] with hs
  have hsmem : s ∈ opSpecs H b := List.getElem_mem h2
  have h0 : (s.op : Int) = 0 := by
    have := congrFun hword ⟨0, by omega⟩; simp [Specie.Machines.TxToState.opW, specWord, w] at this; omega
  have hop0 : s.op = 0 := by exact_mod_cast h0
  obtain ⟨k, tx, htx, inp, hinp, hspec⟩ := spec_of_op0 H b s hsmem hop0
  refine ⟨k, tx, htx, inp, hinp, ?_, ?_, ?_, ?_⟩
  · have := congrFun hword ⟨1, by omega⟩; simp [Specie.Machines.TxToState.opW, specWord, w, hspec] at this; exact this
  · have := congrFun hword ⟨2, by omega⟩; simp [Specie.Machines.TxToState.opW, specWord, w, hspec] at this; exact this
  · have := congrFun hword ⟨3, by omega⟩; simp [Specie.Machines.TxToState.opW, specWord, w, hspec] at this; exact this
  · rw [hright, hspec]

/-- Every trace insert row is a wire output, mirroring `delete_is_wire_input`. -/
theorem insert_is_wire_output (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hnc : ¬ LeafCollision t P H b)
    (r1 : Nat) (hr1 : r1 < t.T - 1) (hg : Specie.Machines.OpDigest.opGate t r1 ≠ 0)
    (txi lo hi : Int) (C : Word) (hw : Specie.Machines.OpDigest.opWord t r1 = Specie.Machines.TxToState.opW 1 txi lo hi) (hC : word t r1 1018 = C) :
    ∃ k : Nat, ∃ tx : Tx Sig, b.txs[k]? = some tx ∧ ∃ o ∈ tx.outputs,
      txi = k + 1 ∧ lo = (o.slot % 65536 : Nat) ∧ hi = (o.slot / 65536 : Nat) ∧ C = commit H o.coin := by
  obtain ⟨hl, hpt⟩ := op_components H hP b hlink hnc
  have hmem := opRows_mem r1 hg (t.T - 1) hr1
  obtain ⟨i, h1, hi⟩ := List.mem_iff_getElem.mp hmem
  have h2 : i < (opSpecs H b).length := by rw [← hl]; exact h1
  obtain ⟨hword, hright⟩ := hpt i h1 h2
  rw [hi, hw] at hword; rw [hi, hC] at hright
  set s := (opSpecs H b)[i] with hs
  have hsmem : s ∈ opSpecs H b := List.getElem_mem h2
  have h0 : (s.op : Int) = 1 := by
    have := congrFun hword ⟨0, by omega⟩; simp [Specie.Machines.TxToState.opW, specWord, w] at this; omega
  have hop1 : s.op = 1 := by exact_mod_cast h0
  obtain ⟨k, tx, htx, o, ho, hspec⟩ := spec_of_op1 H b s hsmem hop1
  refine ⟨k, tx, htx, o, ho, ?_, ?_, ?_, ?_⟩
  · have := congrFun hword ⟨1, by omega⟩; simp [Specie.Machines.TxToState.opW, specWord, w, hspec] at this; exact this
  · have := congrFun hword ⟨2, by omega⟩; simp [Specie.Machines.TxToState.opW, specWord, w, hspec] at this; exact this
  · have := congrFun hword ⟨3, by omega⟩; simp [Specie.Machines.TxToState.opW, specWord, w, hspec] at this; exact this
  · rw [hright, hspec]

/-- A trace leaf equals a wire input's commitment but has a different preimage. -/
def CommitCollision (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ j : Nat, ∃ k : Nat, ∃ tx : Tx Sig, ∃ inp : Input Sig, (j + 1) * h ≤ segs * h ∧ b.txs[k]? = some tx ∧ inp ∈ tx.inputs
    ∧ P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H inp.coin
    ∧ (P (word t (j * h) 0) (word t (j * h) 12) ≠ H.P (amountWord inp.coin.amount) inp.coin.owner
       ∨ word t (j * h) 12 ≠ inp.coin.owner ∨ word t (j * h) 0 ≠ amountWord inp.coin.amount)

/-- A trace leaf equal to a wire input's commitment has that input's owner, or collides. -/
theorem owner_of_commit (H : Prim) (hP : H.P = P) (h segs : Nat) (b : Body Sig) (hnc : ¬ CommitCollision t P H h segs b)
    (j k : Nat) (hj : (j + 1) * h ≤ segs * h) (tx : Tx Sig) (inp : Input Sig) (htx : b.txs[k]? = some tx) (hinp : inp ∈ tx.inputs)
    (hC : P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H inp.coin) :
    word t (j * h) 12 = inp.coin.owner := by
  by_contra hne
  exact hnc ⟨j, k, tx, inp, hj, htx, hinp, hC, Or.inr (Or.inl hne)⟩

/-- A trace leaf equal to a wire input's commitment has its amount word, or collides. -/
theorem amount_of_commit (H : Prim) (hP : H.P = P) (h segs : Nat) (b : Body Sig) (hnc : ¬ CommitCollision t P H h segs b)
    (j k : Nat) (hj : (j + 1) * h ≤ segs * h) (tx : Tx Sig) (inp : Input Sig) (htx : b.txs[k]? = some tx) (hinp : inp ∈ tx.inputs)
    (hC : P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H inp.coin) :
    word t (j * h) 0 = amountWord inp.coin.amount := by
  by_contra hne
  exact hnc ⟨j, k, tx, inp, hj, htx, hinp, hC, Or.inr (Or.inr hne)⟩

theorem amountWord_limbs (a : Int) (ha : 0 ≤ a) : amountWord a ⟨0, by omega⟩ + 65536 * amountWord a ⟨1, by omega⟩ = a := by
  simp only [amountWord, w, lo16, hi16]
  simp
  omega

/-- A trace leaf equals a wire output's commitment but has a different preimage. -/
def OutCommitCollision (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ j : Nat, ∃ k : Nat, ∃ tx : Tx Sig, ∃ o : Output, (j + 1) * h ≤ segs * h ∧ b.txs[k]? = some tx ∧ o ∈ tx.outputs
    ∧ P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H o.coin
    ∧ (P (word t (j * h) 0) (word t (j * h) 12) ≠ H.P (amountWord o.coin.amount) o.coin.owner
       ∨ word t (j * h) 12 ≠ o.coin.owner ∨ word t (j * h) 0 ≠ amountWord o.coin.amount ∨ word t (j * h + 1) 12 ≠ o.coin.salt)

/-- A leaf equal to a wire output's commitment has its amount word, or collides. -/
theorem amount_of_output_commit (H : Prim) (hP : H.P = P) (h segs : Nat) (b : Body Sig) (hnc : ¬ OutCommitCollision t P H h segs b)
    (j k : Nat) (hj : (j + 1) * h ≤ segs * h) (tx : Tx Sig) (o : Output) (htx : b.txs[k]? = some tx) (ho : o ∈ tx.outputs)
    (hC : P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H o.coin) :
    word t (j * h) 0 = amountWord o.coin.amount := by
  by_contra hne
  exact hnc ⟨j, k, tx, o, hj, htx, ho, hC, Or.inr (Or.inr (Or.inl hne))⟩

/-- A leaf equal to a wire output's commitment has its owner limb, or collides. -/
theorem owner_of_output_commit (H : Prim) (hP : H.P = P) (h segs : Nat) (b : Body Sig) (hnc : ¬ OutCommitCollision t P H h segs b)
    (j k : Nat) (hj : (j + 1) * h ≤ segs * h) (tx : Tx Sig) (o : Output) (htx : b.txs[k]? = some tx) (ho : o ∈ tx.outputs)
    (hC : P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H o.coin) :
    word t (j * h) 12 = o.coin.owner := by
  by_contra hne
  exact hnc ⟨j, k, tx, o, hj, htx, ho, hC, Or.inr (Or.inl hne)⟩

/-- A leaf equal to a wire output's commitment has its salt limb, or collides. -/
theorem salt_of_output_commit (H : Prim) (hP : H.P = P) (h segs : Nat) (b : Body Sig) (hnc : ¬ OutCommitCollision t P H h segs b)
    (j k : Nat) (hj : (j + 1) * h ≤ segs * h) (tx : Tx Sig) (o : Output) (htx : b.txs[k]? = some tx) (ho : o ∈ tx.outputs)
    (hC : P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H o.coin) :
    word t (j * h + 1) 12 = o.coin.salt := by
  by_contra hne
  exact hnc ⟨j, k, tx, o, hj, htx, ho, hC, Or.inr (Or.inr (Or.inr hne))⟩

/-- Under `no_double_write`, a written output slot identifies its wire output. -/
theorem output_unique_by_slot (b : Body Sig) (hnodup : (writtenSlots b).Nodup)
    (k k' : Nat) (tx tx' : Tx Sig) (o o' : Output)
    (htx : b.txs[k]? = some tx) (ho : o ∈ tx.outputs) (htx' : b.txs[k']? = some tx') (ho' : o' ∈ tx'.outputs)
    (hslot : o.slot = o'.slot) : o = o' := by
  have h1 : (b.txs.flatMap (fun tx => tx.outputs.map (·.slot))).Nodup := by
    simp only [writtenSlots, List.append_assoc] at hnodup
    exact hnodup.of_append_left
  have hcs : b.txs.flatMap (fun tx => tx.outputs.map (·.slot)) = (b.txs.flatMap (fun tx => tx.outputs)).map (·.slot) := by
    simp only [List.map_flatMap]
  rw [hcs] at h1
  have hm : o ∈ b.txs.flatMap (fun tx => tx.outputs) :=
    List.mem_flatMap.mpr ⟨tx, List.mem_of_getElem? htx, ho⟩
  have hm' : o' ∈ b.txs.flatMap (fun tx => tx.outputs) :=
    List.mem_flatMap.mpr ⟨tx', List.mem_of_getElem? htx', ho'⟩
  exact List.inj_on_of_nodup_map h1 hm hm' hslot

theorem applyTx_untouched (H : Prim) (s : State) (tx : Tx Sig) (k : Nat)
    (hin : ∀ inp ∈ tx.inputs, inp.slot ≠ k) (hout : ∀ o ∈ tx.outputs, o.slot ≠ k) : applyTx H s tx k = s k := by
  simp only [applyTx]
  have h1 : ∀ (l : List (Input Sig)) (s : State), (∀ inp ∈ l, inp.slot ≠ k) → (l.foldl (fun s i => s.clear i.slot) s) k = s k := by
    intro l; induction l with
    | nil => intro s _; rfl
    | cons a l ih =>
      intro s hl
      simp only [List.foldl_cons]
      rw [ih _ (fun i hi => hl i (List.mem_cons_of_mem a hi))]
      simp only [State.clear]; rw [if_neg (fun h => hl a (List.mem_cons_self) h.symm)]
  have h2 : ∀ (l : List Output) (s : State), (∀ o ∈ l, o.slot ≠ k) → (l.foldl (fun s o => s.write o.slot (commit H o.coin)) s) k = s k := by
    intro l; induction l with
    | nil => intro s _; rfl
    | cons a l ih =>
      intro s hl
      simp only [List.foldl_cons]
      rw [ih _ (fun o ho => hl o (List.mem_cons_of_mem a ho))]
      simp only [State.write]; rw [if_neg (fun h => hl a (List.mem_cons_self) h.symm)]
  rw [h2 _ _ hout, h1 _ _ hin]

theorem runState_untouched (H : Prim) (st : State) (txs : List (Tx Sig)) (k slot : Nat)
    (hin : ∀ i, i < k → ∀ tx ∈ txs[i]?, ∀ inp ∈ tx.inputs, inp.slot ≠ slot)
    (hout : ∀ i, i < k → ∀ tx ∈ txs[i]?, ∀ o ∈ tx.outputs, o.slot ≠ slot) :
    runState H st txs k slot = st slot := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runState]
    have ih := ih (fun i hi => hin i (by omega)) (fun i hi => hout i (by omega))
    cases htx : txs[k]? with
    | none => exact ih
    | some tx =>
      simp only []
      rw [applyTx_untouched H _ tx slot (hin k (by omega) tx (by rw [htx]; rfl)) (hout k (by omega) tx (by rw [htx]; rfl))]
      exact ih

theorem outputs_disjoint_across (b : Body Sig) (hnodup : (writtenSlots b).Nodup) (i k : Nat) (hik : i < k)
    (tx tx' : Tx Sig) (htx : b.txs[i]? = some tx) (htx' : b.txs[k]? = some tx') (o : Output) (ho : o ∈ tx.outputs) (o' : Output) (ho' : o' ∈ tx'.outputs) :
    o.slot ≠ o'.slot := by
  have h1 : (b.txs.flatMap (fun tx => tx.outputs.map (·.slot))).Nodup := by
    simp only [writtenSlots, List.append_assoc] at hnodup
    exact hnodup.of_append_left
  have hp := (List.nodup_flatMap.mp h1).2
  rw [List.pairwise_iff_getElem] at hp
  have hk : k < b.txs.length := (List.getElem?_eq_some_iff.mp htx').1
  have hd := hp i k (by omega) hk hik
  have hi' : b.txs[i] = tx := by have := (List.getElem?_eq_some_iff.mp htx).2; simpa using this
  have hk' : b.txs[k] = tx' := by have := (List.getElem?_eq_some_iff.mp htx').2; simpa using this
  rw [hi', hk'] at hd
  intro heq
  exact List.disjoint_left.mp hd (List.mem_map.mpr ⟨o, ho, rfl⟩) (List.mem_map.mpr ⟨o', ho', heq.symm⟩)

/-- The state effect of one op spec: a delete clears, any insert writes its leaf. -/
def specStep (s : State) (sp : OpSpec) : State :=
  if sp.op = 0 then s.clear sp.slot else if sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4 then s.write sp.slot sp.leaf else s

/-- The wire next state in trace order: matured inserts, txs in order, then releases. -/
def nextStateTraceOrder (H : Prim) (st : State) (b : Body Sig) : State :=
  b.releases.foldl (fun s r => s.write r.slot (commit H (releaseCoin H r)))
    (runState H (b.matured.foldl (fun s m => s.write m.2 m.1) st) b.txs b.txs.length)

theorem foldl_inputs (H : Prim) (k : Nat) (l : List (Input Sig)) : ∀ s : State,
    l.foldl (fun s i => specStep s ⟨0, k, i.slot, commit H i.coin, commit H i.coin, 0⟩) s = l.foldl (fun s i => s.clear i.slot) s := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih => intro s; simp only [List.foldl_cons]; rw [ih]; simp [specStep]
theorem foldl_outputs (H : Prim) (k : Nat) (l : List Output) : ∀ s : State,
    l.foldl (fun s o => specStep s ⟨1, k, o.slot, commit H o.coin, commit H o.coin, 0⟩) s = l.foldl (fun s o => s.write o.slot (commit H o.coin)) s := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih => intro s; simp only [List.foldl_cons]; rw [ih]; simp [specStep]
theorem foldl_matured (l : List (Word × Nat)) : ∀ s : State,
    l.foldl (fun s m => specStep s ⟨2, 0, m.2, m.1, m.1, 0⟩) s = l.foldl (fun s m => s.write m.2 m.1) s := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih => intro s; simp only [List.foldl_cons]; rw [ih]; simp [specStep]
theorem foldl_releases (H : Prim) (n : Nat) (l : List Release) : ∀ s : State,
    l.foldl (fun s r => specStep s ⟨4, n, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩) s
      = l.foldl (fun s r => s.write r.slot (commit H (releaseCoin H r))) s := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih => intro s; simp only [List.foldl_cons]; rw [ih]; simp [specStep]

theorem txSpecs_fold (H : Prim) (k : Nat) (tx : Tx Sig) (s : State) : (txSpecs H k tx).foldl specStep s = applyTx H s tx := by
  simp only [txSpecs, applyTx, List.foldl_append, List.foldl_map]
  rw [foldl_inputs, foldl_outputs]
  obtain ⟨kind, ins, outs, fm, ex⟩ := tx
  cases kind <;> simp [specStep]

theorem runState_range (H : Prim) (st : State) (txs : List (Tx Sig)) : ∀ n,
    ((List.range n).flatMap (fun k => match txs[k]? with | some tx => txSpecs H (k + 1) tx | none => [])).foldl specStep st
      = runState H st txs n := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.foldl_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, runState]
    cases txs[n]? with
    | none => rfl
    | some tx => exact txSpecs_fold H (n + 1) tx _

/-- Folding the op table's effects in order gives the wire next state in trace order. -/
theorem opSpecs_fold (H : Prim) (st : State) (b : Body Sig) : (opSpecs H b).foldl specStep st = nextStateTraceOrder H st b := by
  simp only [opSpecs, nextStateTraceOrder, List.foldl_append, List.foldl_map]
  rw [foldl_matured, runState_range, foldl_releases]

theorem write_clear_comm (s : State) (k k' : Nat) (v : Word) (hne : k' ≠ k) : (s.write k v).clear k' = (s.clear k').write k v := by
  funext j; simp only [State.write, State.clear]; split_ifs <;> first | rfl | (exfalso; omega)
theorem write_write_comm (s : State) (k k' : Nat) (v v' : Word) (hne : k' ≠ k) : (s.write k v).write k' v' = (s.write k' v').write k v := by
  funext j; simp only [State.write]; split_ifs <;> first | rfl | (exfalso; omega)

theorem applyTx_write_comm (H : Prim) (s : State) (tx : Tx Sig) (k : Nat) (v : Word)
    (hin : ∀ inp ∈ tx.inputs, inp.slot ≠ k) (hout : ∀ o ∈ tx.outputs, o.slot ≠ k) :
    applyTx H (s.write k v) tx = (applyTx H s tx).write k v := by
  simp only [applyTx]
  have h1 : ∀ (l : List (Input Sig)) (s : State), (∀ inp ∈ l, inp.slot ≠ k) →
      l.foldl (fun s i => s.clear i.slot) (s.write k v) = (l.foldl (fun s i => s.clear i.slot) s).write k v := by
    intro l; induction l with
    | nil => intro s _; rfl
    | cons a l ih =>
      intro s hl; simp only [List.foldl_cons]
      rw [write_clear_comm s k a.slot v (hl a (List.mem_cons_self)), ih _ (fun i hi => hl i (List.mem_cons_of_mem a hi))]
  have h2 : ∀ (l : List Output) (s : State), (∀ o ∈ l, o.slot ≠ k) →
      l.foldl (fun s o => s.write o.slot (commit H o.coin)) (s.write k v) = (l.foldl (fun s o => s.write o.slot (commit H o.coin)) s).write k v := by
    intro l; induction l with
    | nil => intro s _; rfl
    | cons a l ih =>
      intro s hl; simp only [List.foldl_cons]
      rw [write_write_comm s k a.slot v _ (hl a (List.mem_cons_self)), ih _ (fun o ho => hl o (List.mem_cons_of_mem a ho))]
  rw [h1 _ _ hin, h2 _ _ hout]

theorem runState_write_comm (H : Prim) (st : State) (txs : List (Tx Sig)) (k : Nat) (v : Word) : ∀ n,
    (∀ i, i < n → ∀ tx ∈ txs[i]?, ∀ inp ∈ tx.inputs, inp.slot ≠ k) →
    (∀ i, i < n → ∀ tx ∈ txs[i]?, ∀ o ∈ tx.outputs, o.slot ≠ k) →
    runState H (st.write k v) txs n = (runState H st txs n).write k v := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hin hout
    simp only [runState]
    rw [ih (fun i hi => hin i (by omega)) (fun i hi => hout i (by omega))]
    cases htx : txs[n]? with
    | none => rfl
    | some tx =>
      simp only []
      exact applyTx_write_comm H _ tx k v (hin n (by omega) tx (by rw [htx]; rfl)) (hout n (by omega) tx (by rw [htx]; rfl))

theorem runState_matured_comm (H : Prim) (st : State) (txs : List (Tx Sig)) (n : Nat) (ms : List (Word × Nat)) :
    (∀ m ∈ ms, ∀ i, i < n → ∀ tx ∈ txs[i]?, ∀ inp ∈ tx.inputs, inp.slot ≠ m.2) →
    (∀ m ∈ ms, ∀ i, i < n → ∀ tx ∈ txs[i]?, ∀ o ∈ tx.outputs, o.slot ≠ m.2) →
    runState H (ms.foldl (fun s m => s.write m.2 m.1) st) txs n = ms.foldl (fun s m => s.write m.2 m.1) (runState H st txs n) := by
  induction ms generalizing st with
  | nil => intro _ _; rfl
  | cons a ms ih =>
    intro hin hout
    simp only [List.foldl_cons]
    rw [ih _ (fun m hm => hin m (List.mem_cons_of_mem a hm)) (fun m hm => hout m (List.mem_cons_of_mem a hm)),
      runState_write_comm H st txs a.2 a.1 n (hin a (List.mem_cons_self)) (hout a (List.mem_cons_self))]

theorem nextStateTraceOrder_eq (H : Prim) (st : State) (b : Body Sig)
    (hin : ∀ m ∈ b.matured, ∀ i, i < b.txs.length → ∀ tx ∈ b.txs[i]?, ∀ inp ∈ tx.inputs, inp.slot ≠ m.2)
    (hout : ∀ m ∈ b.matured, ∀ i, i < b.txs.length → ∀ tx ∈ b.txs[i]?, ∀ o ∈ tx.outputs, o.slot ≠ m.2) :
    nextStateTraceOrder H st b
      = b.releases.foldl (fun s r => s.write r.slot (commit H (releaseCoin H r)))
          (b.matured.foldl (fun s m => s.write m.2 m.1) (runState H st b.txs b.txs.length)) := by
  simp only [nextStateTraceOrder]
  rw [runState_matured_comm H st b.txs b.txs.length b.matured hin hout]

/-- The protocol's next state, as `ValidBlock.next_state` states it. -/
def nextState (H : Prim) (st : State) (b : Body Sig) : State :=
  b.releases.foldl (fun s r => s.write r.slot (commit H (releaseCoin H r)))
    (b.matured.foldl (fun s m => s.write m.2 m.1) (runState H st b.txs b.txs.length))

theorem matured_not_output (b : Body Sig) (hnodup : (writtenSlots b).Nodup) (m : Word × Nat) (hm : m ∈ b.matured)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (o : Output) (ho : o ∈ tx.outputs) : o.slot ≠ m.2 := by
  simp only [writtenSlots, List.append_assoc] at hnodup
  have hd := List.disjoint_of_nodup_append hnodup
  intro heq
  apply hd (List.mem_flatMap.mpr ⟨tx, List.mem_of_getElem? htx, List.mem_map.mpr ⟨o, ho, rfl⟩⟩)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, heq.symm⟩)

theorem not_consumed_iff (b : Body Sig) (k : Nat) (hk : k ∉ consumedSlots b) (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx)
    (inp : Input Sig) (hinp : inp ∈ tx.inputs) : inp.slot ≠ k := by
  intro heq; apply hk
  simp only [consumedSlots]
  exact List.mem_flatMap.mpr ⟨tx, List.mem_of_getElem? htx, List.mem_map.mpr ⟨inp, hinp, heq⟩⟩

/-- Trace-order next state equals the protocol's, given disjoint matured slots. -/
theorem nextStateTraceOrder_eq_nextState (H : Prim) (st : State) (b : Body Sig)
    (hcons : ∀ m ∈ b.matured, m.2 ∉ consumedSlots b) (hnodup : (writtenSlots b).Nodup) :
    nextStateTraceOrder H st b = nextState H st b := by
  simp only [nextState]
  apply nextStateTraceOrder_eq
  · intro m hm i _ tx htx inp hinp; exact not_consumed_iff b m.2 (hcons m hm) i tx htx inp hinp
  · intro m hm i _ tx htx o ho; exact matured_not_output b hnodup m hm i tx htx o ho

/-- Under `no_reuse`, a consumed slot identifies its wire input. -/
theorem input_unique_by_slot (b : Body Sig) (hnodup : (consumedSlots b).Nodup)
    (k k' : Nat) (tx tx' : Tx Sig) (inp inp' : Input Sig)
    (htx : b.txs[k]? = some tx) (hinp : inp ∈ tx.inputs) (htx' : b.txs[k']? = some tx') (hinp' : inp' ∈ tx'.inputs)
    (hslot : inp.slot = inp'.slot) : inp = inp' := by
  have hcs : consumedSlots b = (b.txs.flatMap (fun tx => tx.inputs)).map (·.slot) := by
    simp only [consumedSlots, List.map_flatMap]
  rw [hcs] at hnodup
  have hm : inp ∈ b.txs.flatMap (fun tx => tx.inputs) :=
    List.mem_flatMap.mpr ⟨tx, List.mem_of_getElem? htx, hinp⟩
  have hm' : inp' ∈ b.txs.flatMap (fun tx => tx.inputs) :=
    List.mem_flatMap.mpr ⟨tx', List.mem_of_getElem? htx', hinp'⟩
  exact List.inj_on_of_nodup_map hnodup hm hm' hslot

theorem inputs_nodup_of_no_reuse (b : Body Sig) (hnodup : (consumedSlots b).Nodup) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) :
    (tx.inputs.map (·.slot)).Nodup := by
  have h := (List.nodup_flatMap.mp hnodup).1
  exact h tx (List.mem_of_getElem? htx)

theorem outputs_nodup_of_no_double_write (b : Body Sig) (hnodup : (writtenSlots b).Nodup) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) :
    (tx.outputs.map (·.slot)).Nodup := by
  have h1 : (b.txs.flatMap (fun tx => tx.outputs.map (·.slot))).Nodup := by
    simp only [writtenSlots, List.append_assoc] at hnodup
    exact hnodup.of_append_left
  exact (List.nodup_flatMap.mp h1).1 tx (List.mem_of_getElem? htx)

/-- The path bit is boolean on the segment's fold rows. -/
theorem bit01 {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : AuthModP.ModPremises t segs h E P)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (m : Nat) (hm : m ≤ h - 3) :
    t.main (j * h + 2 + m) 514 = 0 ∨ t.main (j * h + 2 + m) 514 = 1 := by
  have L := M.layout
  have hT := AuthModP.hT M
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : (j * h + 2 + m) % h = 2 + m := by
    rw [show j * h + 2 + m = j * h + (2 + m) by omega, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsm : t.pp (j * h + 2 + m) 2 = 1 := by
    rw [L.sm, if_pos ⟨by omega, by rw [hmod]; omega⟩]
  exact (AuthModP.dranges M).gb 514 2 (by simp [Specie.Machines.LiftCore.gatedBoolTable]) (j * h + 2 + m) (by omega) hsm

theorem idxLo_bound {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : AuthModP.ModPremises t segs h E P)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    ∀ m, m ≤ h - 2 → 0 ≤ Specie.Machines.Placement.idxLo t j h m ∧ Specie.Machines.Placement.idxLo t j h m < 2 ^ (min m 16) := by
  intro m
  induction m with
  | zero => intro _; simp [Specie.Machines.Placement.idxLo]
  | succ m ih =>
    intro hm
    obtain ⟨h0, h1⟩ := ih (by omega)
    have hb := bit01 M j hj m (by omega)
    simp only [Specie.Machines.Placement.idxLo]
    by_cases hlt : m < 16
    · rw [if_pos hlt]
      have e1 : min m 16 = m := by omega
      have e2 : min (m + 1) 16 = m + 1 := by omega
      rw [e1] at h1; rw [e2, pow_succ]
      have hp : (0 : Int) < 2 ^ m := by positivity
      rcases hb with hb | hb <;> rw [hb] <;> constructor <;> nlinarith
    · rw [if_neg hlt]
      have e1 : min m 16 = 16 := by omega
      have e2 : min (m + 1) 16 = 16 := by omega
      rw [e1] at h1; rw [e2, add_zero]; exact ⟨h0, h1⟩

theorem idxHi_bound {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : AuthModP.ModPremises t segs h E P)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    ∀ m, m ≤ h - 2 → 0 ≤ Specie.Machines.Placement.idxHi t j h m ∧ Specie.Machines.Placement.idxHi t j h m < 2 ^ (m - 16) := by
  intro m
  induction m with
  | zero => intro _; simp [Specie.Machines.Placement.idxHi]
  | succ m ih =>
    intro hm
    obtain ⟨h0, h1⟩ := ih (by omega)
    have hb := bit01 M j hj m (by omega)
    simp only [Specie.Machines.Placement.idxHi]
    by_cases hle : 16 ≤ m
    · rw [if_pos hle]
      have e : m + 1 - 16 = (m - 16) + 1 := by omega
      rw [e, pow_succ]
      have hp : (0 : Int) < 2 ^ (m - 16) := by positivity
      rcases hb with hb | hb <;> rw [hb] <;> constructor <;> nlinarith
    · rw [if_neg hle]
      have e1 : m - 16 = 0 := by omega
      have e2 : m + 1 - 16 = 0 := by omega
      rw [e1] at h1; rw [e2, add_zero]; exact ⟨h0, h1⟩

/-- A recorded slot given by a segment's walked index at height at most 32 is below 2^30. -/
theorem slot_in_range {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : AuthModP.ModPremises t segs h E P) (h32 : h ≤ 32)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (slot : Nat)
    (hlo : Specie.Machines.Placement.idxLo t j h (h - 2) = (slot % 65536 : Nat)) (hhi : Specie.Machines.Placement.idxHi t j h (h - 2) = (slot / 65536 : Nat)) :
    slot < 1073741824 := by
  have hh := (idxHi_bound M j hj (h - 2) le_rfl).2
  rw [hhi] at hh
  have hpow : (2 : Int) ^ (h - 2 - 16) ≤ 2 ^ 14 := by
    have : h - 2 - 16 ≤ 14 := by omega
    exact pow_le_pow_right₀ (by norm_num) this
  have hq : (slot / 65536 : Nat) < 16384 := by
    have : ((slot / 65536 : Nat) : Int) < 2 ^ 14 := lt_of_lt_of_le hh hpow
    norm_num at this; exact_mod_cast this
  omega

end Specie.Protocol.ExecLink
