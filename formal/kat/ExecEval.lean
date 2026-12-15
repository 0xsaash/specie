import Specie.Protocol.ValidBlock
import Specie.Machines.Poseidon2Spec
import Specie.Machines.FieldCollision
import Mathlib.Tactic

/-!
Array evaluator for the execution root, proved equal to `Protocol.opTable` and its fold.
`NativeChecks.execution_root` states `hdr.executionRoot = (opTable H body).foldl H.P ZERO`. This
module gives an executable array version, with proofs that one op leaf, a transaction's op list,
the whole op table and the fold over it each compute the model's definition for all inputs, so
the KAT harness runs the model itself rather than a second transcription. It also proves the
per-position op metadata the harness reads is what the table is built from.
Not proved here: agreement of production code with the model, which is tested, not proved.
The compression and the release salt are oracles with agreement hypotheses (`hP`, `hsalt`).
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.ExecEval

open Specie.Protocol Specie.Poseidon2 Specie.Machines.LockAuth Specie.PermEval Specie.DigEval

variable {H : Prim} {Sig : Type}

/-- `Forall₂` congruence for `flatMap` over the same index list. -/
theorem forall₂_flatMap {α β γ : Type} {R : β → γ → Prop} :
    ∀ (l : List α) (f : α → List β) (g : α → List γ),
      (∀ a ∈ l, List.Forall₂ R (f a) (g a)) → List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  intro l f g h
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))


/-- The op word `[op_type, tx_index, slot_lo, slot_hi, 0^8]`, as `Protocol.opLeaf` builds it. -/
def opWordOf (op txIdx slot : Nat) : Word :=
  w fun i => if i = 0 then (op : Int) else if i = 1 then (txIdx : Int)
             else if i = 2 then ((slot % 65536 : Nat) : Int)
             else if i = 3 then ((slot / 65536 : Nat) : Int) else 0

theorem opLeaf_eq (H : Prim) (op txIdx slot : Nat) (right : Word) :
    opLeaf H op txIdx slot right = H.P (opWordOf op txIdx slot) right := rfl

/-- One op leaf, on arrays. -/
def opLeafA (op txIdx slot : Nat) (right : Array K) : Array K :=
  pzA (toA12 (opWordOf op txIdx slot)) right

theorem opLeafA_holds (hP : H.P = PZ) (op txIdx slot : Nat)
    {right : Array K} {rw : Word} (hr : Holds right rw) :
    Holds (opLeafA op txIdx slot right) (opLeaf H op txIdx slot rw) := by
  rw [opLeaf_eq, hP]
  exact pzA_holds (holds_toA12 _) hr

/-- The placed release's op word, which commits the gross amount in lanes four and five. -/
def relWordOf (txIdx slot gross : Nat) : Word :=
  w fun i => if i = 0 then 4 else if i = 1 then txIdx else if i = 2 then (slot % 65536 : Nat)
    else if i = 3 then (slot / 65536 : Nat) else if i = 4 then (gross % 65536 : Nat)
    else if i = 5 then (gross / 65536 : Nat) else 0

def relLeafA (txIdx slot gross : Nat) (right : Array K) : Array K :=
  pzA (toA12 (relWordOf txIdx slot gross)) right

theorem relLeafA_holds (hP : H.P = PZ) (txIdx slot gross : Nat)
    {right : Array K} {rw : Word} (hr : Holds right rw) :
    Holds (relLeafA txIdx slot gross right) (relLeaf H txIdx slot gross rw) := by
  unfold relLeaf; rw [hP]
  exact pzA_holds (holds_toA12 _) hr

/-- `commit` with the salt supplied as an array, for the release leaf's derived salt. -/
def commitSaltA (amount : Int) (owner : Word) (saltArr : Array K) : Array K :=
  pzA (pzA (toA12 (amountWord amount)) (toA12 owner)) saltArr

theorem commitSaltA_holds (hP : H.P = PZ) (amount : Int) (owner : Word)
    {saltArr : Array K} {sw : Word} (hs : Holds saltArr sw) :
    Holds (commitSaltA amount owner saltArr) (commit H ⟨amount, owner, sw⟩) := by
  simp only [commitSaltA, commit, hP]
  exact pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _)) hs


/-- Mirrors `Protocol.txOps`: deletes, inserts, then the version-specific bridge op at slot zero. -/
def txOpsA (k : Nat) (tx : Tx Sig) : List (Array K) :=
  tx.inputs.map (fun i => opLeafA 0 k i.slot (commitA i.coin))
  ++ tx.outputs.map (fun o => opLeafA 1 k o.slot (commitA o.coin))
  ++ (match tx.kind with
      | .spend => []
      | .lock a _ mc => [opLeafA 3 k 0 (pzA (toA12 (amountWord a)) (toA12 mc))]
      | .register cid _ => [opLeafA 5 k 0 (pzA (toA12 cid) (toA12 cid))])

theorem txOpsA_holds (hP : H.P = PZ) (k : Nat) (tx : Tx Sig) :
    List.Forall₂ Holds (txOpsA k tx) (txOps H k tx) := by
  refine List.rel_append (List.rel_append ?_ ?_) ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 (fun i _ => opLeafA_holds hP _ _ _ (commitA_holds hP i.coin))
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 (fun o _ => opLeafA_holds hP _ _ _ (commitA_holds hP o.coin))
  · cases tx.kind with
    | spend => simp
    | lock a o mc =>
        refine List.Forall₂.cons ?_ List.Forall₂.nil
        refine opLeafA_holds hP _ _ _ ?_
        rw [hP]; exact pzA_holds (holds_toA12 _) (holds_toA12 _)
    | register cid p =>
        refine List.Forall₂.cons ?_ List.Forall₂.nil
        refine opLeafA_holds hP _ _ _ ?_
        rw [hP]; exact pzA_holds (holds_toA12 _) (holds_toA12 _)


/-- Mirrors `Protocol.opTable`: matured inserts at tx 0, txs numbered from one, then releases. -/
def opTableA (saltA : Word → Array K) (b : Body Sig) : List (Array K) :=
  b.matured.map (fun m => opLeafA 2 0 m.2 (toA12 m.1))
  ++ (List.range b.txs.length).flatMap
       (fun k => match b.txs[k]? with | some tx => txOpsA (k + 1) tx | none => [])
  ++ b.releases.map (fun r =>
       relLeafA b.txs.length r.slot r.gross.toNat
         (pzA (commitSaltA r.net r.dest (saltA r.nf)) (toA12 r.nf)))

theorem opTableA_holds (hP : H.P = PZ) {saltA : Word → Array K}
    (hsalt : ∀ nf, Holds (saltA nf) (H.releaseSalt nf)) (b : Body Sig) :
    List.Forall₂ Holds (opTableA saltA b) (opTable H b) := by
  refine List.rel_append (List.rel_append ?_ ?_) ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 (fun m _ => opLeafA_holds hP _ _ _ (holds_toA12 _))
  · refine forall₂_flatMap _ _ _ (fun k _ => ?_)
    cases h : b.txs[k]? with
    | none => simp [h]
    | some tx => simpa [h] using txOpsA_holds (H := H) hP (k + 1) tx
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun r _ => relLeafA_holds hP _ _ _ ?_)
    rw [hP]
    exact pzA_holds (commitSaltA_holds hP _ _ (hsalt r.nf)) (holds_toA12 _)


/-- Per-op metadata: op type, tx index, slot, right operand, and the gross for a release. -/
abbrev OpMeta := Nat × Nat × Nat × Array K × Nat

def ofMeta (m : OpMeta) : Array K :=
  if m.1 = 4 then relLeafA m.2.1 m.2.2.1 m.2.2.2.2 m.2.2.2.1
  else opLeafA m.1 m.2.1 m.2.2.1 m.2.2.2.1

/-- `(l.flatMap g).map f` pushed inside the `flatMap`. -/
theorem map_flatMap' {α β γ : Type} (l : List α) (g : α → List β) (f : β → γ) :
    (l.flatMap g).map f = l.flatMap (fun a => (g a).map f) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, ih]

/-- Mirrors `txOpsA` field for field. -/
def txOpsMeta (k : Nat) (tx : Tx Sig) : List OpMeta :=
  tx.inputs.map (fun i => (0, k, i.slot, commitA i.coin, 0))
  ++ tx.outputs.map (fun o => (1, k, o.slot, commitA o.coin, 0))
  ++ (match tx.kind with
      | .spend => []
      | .lock a _ mc => [(3, k, 0, pzA (toA12 (amountWord a)) (toA12 mc), 0)]
      | .register cid _ => [(5, k, 0, pzA (toA12 cid) (toA12 cid), 0)])

theorem txOpsA_meta (k : Nat) (tx : Tx Sig) : txOpsA k tx = (txOpsMeta k tx).map ofMeta := by
  simp only [txOpsA, txOpsMeta, List.map_append, List.map_map, ofMeta, Function.comp_def]
  cases tx.kind <;> simp [ofMeta]

/-- Mirrors `opTableA` field for field. -/
def opMeta (saltA : Word → Array K) (b : Body Sig) : List OpMeta :=
  b.matured.map (fun m => (2, 0, m.2, toA12 m.1, 0))
  ++ (List.range b.txs.length).flatMap
       (fun k => match b.txs[k]? with | some tx => txOpsMeta (k + 1) tx | none => [])
  ++ b.releases.map (fun r =>
       (4, b.txs.length, r.slot, pzA (commitSaltA r.net r.dest (saltA r.nf)) (toA12 r.nf),r.gross.toNat))

/-- The op table is exactly `opMeta`'s leaves, so harness metadata is the table's own. -/
theorem opTableA_meta (saltA : Word → Array K) (b : Body Sig) :
    opTableA saltA b = (opMeta saltA b).map ofMeta := by
  have hleg : (fun k => match b.txs[k]? with | some tx => txOpsA (k + 1) tx | none => [])
      = (fun k => (match b.txs[k]? with | some tx => txOpsMeta (k + 1) tx | none => []).map ofMeta) := by
    funext k
    cases h : b.txs[k]? with
    | none => simp
    | some tx => simpa [h] using txOpsA_meta (k + 1) tx
  simp only [opTableA, opMeta, List.map_append, List.map_map, map_flatMap', ofMeta,
             Function.comp_def, hleg, if_pos, if_neg (by decide : (2:Nat) ≠ 4)]

/-- The execution root on arrays: the fold `d := ZERO; d := h2(d, leaf)` over the table. -/
def execRootA (saltA : Word → Array K) (b : Body Sig) : Array K :=
  (opTableA saltA b).foldl pzA (toA12 ZERO)

/-- The array fold is the right-hand side of `NativeChecks.execution_root`. -/
theorem execRootA_holds (hP : H.P = PZ) {saltA : Word → Array K}
    (hsalt : ∀ nf, Holds (saltA nf) (H.releaseSalt nf)) (b : Body Sig) :
    Holds (execRootA saltA b) ((opTable H b).foldl H.P ZERO) := by
  rw [hP]
  exact foldl_holds _ _ (opTableA_holds (H := H) hP hsalt b) _ _ (holds_toA12 _)



theorem canon_ZERO (i : Fin 12) : Specie.Machines.FieldCollision.Canon ((ZERO : Word) i) := by
  simp only [ZERO, Specie.Machines.FieldCollision.Canon]; omega

/-- Every limb of the fold is canonical: the seed is `ZERO` and each step is a compression output. -/
theorem canon_foldl : ∀ (xs : List Word) (x0 : Word), (∀ i, Specie.Machines.FieldCollision.Canon (x0 i)) →
    ∀ i, Specie.Machines.FieldCollision.Canon ((xs.foldl PZ x0) i) := by
  intro xs
  induction xs with
  | nil => intro x0 h0 i; simpa using h0 i
  | cons a t ih => intro x0 h0 i; exact ih _ (fun j => canon_PZ _ _ j) i

/-- Integer equality of the array and model roots, given only the two oracle agreements. -/
theorem execRootA_eq (hP : H.P = PZ) {saltA : Word → Array K}
    (hsalt : ∀ nf, Holds (saltA nf) (H.releaseSalt nf)) (b : Body Sig) :
    wordOfK (execRootA saltA b) = (opTable H b).foldl H.P ZERO := by
  refine wordOfK_of_holds (execRootA_holds (H := H) hP hsalt b) ?_
  rw [hP]
  exact canon_foldl _ _ canon_ZERO

end Specie.ExecEval
