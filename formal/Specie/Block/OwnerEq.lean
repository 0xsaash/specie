import Specie.Block.OwnWeld
import Specie.Gen.PubOfBlock
import Specie.Machines.BdWeld

/-!
Shows that ownerLeaves, the owner words the owner accumulator folds (read off the segment list
and the record's coins), equals the protocol's deleteOwners: the deleted coins' owners,
transactions in block order and inputs in order.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.OwnerEq

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Block.OwnWeld

variable {Sig : Type}

theorem zip_flatMap {α β γ : Type} (l : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ x ∈ l, (f x).length = (g x).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap (fun x => (f x).zip (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.zip_append (h x (by simp))]
    rw [ih (fun y hy => h y (by simp [hy]))]

theorem len_flatMap_congr {α β γ : Type} (l : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ x ∈ l, (f x).length = (g x).length) : (l.flatMap f).length = (l.flatMap g).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, h x (by simp),
      ih (fun y hy => h y (by simp [hy]))]

theorem zero_owner (c : List (Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word))) (sp : List OpSpec)
    (hsp : ∀ x ∈ sp, x.op ≠ 0) : (sp.zip c).flatMap
      ownerStep = [] := by
  induction sp generalizing c with
  | nil => simp
  | cons x xs ih =>
    cases c with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons, List.flatMap_cons]
      rw [show ownerStep (x, y) = [] by simp [ownerStep, hsp x (by simp)], ih ys (fun z hz => hsp z (by simp [hz]))]
      rfl

theorem tx_owner_gen (H : Prim) (k : Nat) (tx : Tx Sig) (sp : List OpSpec)
    (c : List (Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word)))
    (hsp : ∀ x ∈ sp, x.op ≠ 0) (hl : sp.length = c.length) :
    (((tx.inputs.map (fun i => (⟨0, k, i.slot, commit H i.coin, commit H i.coin, 0⟩ : OpSpec)))
        ++ (tx.outputs.map (fun o => (⟨1, k, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec)) ++ sp)).zip
      (tx.inputs.map (fun i => some (amountWord i.coin.amount, i.coin.owner, i.coin.salt))
        ++ (tx.outputs.map (fun o => some (amountWord o.coin.amount, o.coin.owner, o.coin.salt)) ++ c))).flatMap
      ownerStep
    = tx.inputs.map (fun i => i.coin.owner) := by
  rw [List.zip_append (by simp), List.zip_append (by simp)]
  simp only [List.flatMap_append]
  have e1 : ((tx.inputs.map (fun i => (⟨0, k, i.slot, commit H i.coin, commit H i.coin, 0⟩ : OpSpec))).zip
      (tx.inputs.map (fun i => some (amountWord i.coin.amount, i.coin.owner, i.coin.salt)))).flatMap
      ownerStep
      = tx.inputs.map (fun i => i.coin.owner) := by
    rw [List.zip_map']
    simp [List.flatMap_map, ownerStep]
    induction tx.inputs <;> simp_all
  have e2 : ((tx.outputs.map (fun o => (⟨1, k, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec))).zip
      (tx.outputs.map (fun o => some (amountWord o.coin.amount, o.coin.owner, o.coin.salt)))).flatMap
      ownerStep = [] := by
    rw [List.zip_map']
    simp [List.flatMap_map, ownerStep]
  rw [e1, e2, zero_owner c sp hsp]; simp

/-- The owner words of one transaction's segments, read off its specs and coins. -/
theorem tx_owner (H : Prim) (k : Nat) (tx : Tx Sig) :
    ((txSpecs H k tx).zip
      (tx.inputs.map (fun i => some (amountWord i.coin.amount, i.coin.owner, i.coin.salt))
        ++ (tx.outputs.map (fun o => some (amountWord o.coin.amount, o.coin.owner, o.coin.salt))
        ++ (match tx.kind with
            | .spend => []
            | .lock a cid mc => [some (amountWord a, mc, cid.chainId)]
            | .register cid _ => [some (cid, cid, Specie.Machines.LockAuth.ZERO)])))).flatMap
      ownerStep
    = tx.inputs.map (fun i => i.coin.owner) := by
  unfold txSpecs
  simp only [List.append_assoc]
  cases hk : tx.kind with
  | spend => exact tx_owner_gen H k tx [] [] (by simp) rfl
  | lock a cid mc => exact tx_owner_gen H k tx _ _ (by simp) (by simp)
  | register cid p => exact tx_owner_gen H k tx _ _ (by simp) (by simp)

theorem tx_len (H : Prim) (k : Nat) (tx : Tx Sig) :
    (txSpecs H k tx).length =
      (tx.inputs.map (fun i => some (amountWord i.coin.amount, i.coin.owner, i.coin.salt))
        ++ (tx.outputs.map (fun o => some (amountWord o.coin.amount, o.coin.owner, o.coin.salt))
        ++ (match tx.kind with
            | .spend => []
            | .lock a cid mc => [some (amountWord a, mc, cid.chainId)]
            | .register cid _ => [some (cid, cid, Specie.Machines.LockAuth.ZERO)]))).length := by
  unfold txSpecs
  cases hk : tx.kind <;> simp [List.length_append]

theorem ownerLeaves_eq (H : Prim) (b : Body Sig) : ownerLeaves H b = Specie.Gen.PubOfBlock.deleteOwners b := by
  unfold ownerLeaves segSpecsOf opSpecs commitCoins Specie.Gen.PubOfBlock.deleteOwners
  simp only [List.append_assoc]
  have lcb : (b.coinbase.map (fun c => (⟨1, 0, 0, commit H c, commit H c, 0⟩ : OpSpec))).length =
      (b.coinbase.map (fun c => some (amountWord c.amount, c.owner, c.salt))).length := by simp
  have lmat : (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec))).length =
      (b.matured.map (fun _ => (none : Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word)))).length := by simp
  have e_cb : ((b.coinbase.map (fun c => (⟨1, 0, 0, commit H c, commit H c, 0⟩ : OpSpec))).zip
      (b.coinbase.map (fun c => some (amountWord c.amount, c.owner, c.salt)))).flatMap ownerStep = [] :=
    zero_owner _ _ (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; simp)
  have e_mat : ((b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec))).zip
      (b.matured.map (fun _ => (none : Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word))))).flatMap ownerStep = [] :=
    zero_owner _ _ (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; simp)
  have e_rel : ((b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec))).zip
      (b.releases.map (fun r => some (amountWord (releaseCoin H r).amount, (releaseCoin H r).owner, (releaseCoin H r).salt)))).flatMap ownerStep = [] :=
    zero_owner _ _ (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; simp)
  rw [List.zip_append lcb, List.zip_append lmat, List.zip_append]
  · simp only [List.flatMap_append]
    rw [e_cb, e_mat, e_rel, zip_flatMap]
    · simp only [List.nil_append, List.append_nil, List.flatMap_assoc]
      refine (Specie.Machines.BdWeld.range_flatMap_eq b.txs _ _ (fun j hj => ?_))
      have hj' : b.txs[j]? = some b.txs[j] := List.getElem?_eq_getElem hj
      rw [hj']
      exact tx_owner H (j + 1) b.txs[j]
    · intro k _
      cases b.txs[k]? with
      | none => rfl
      | some tx => exact tx_len H (k + 1) tx
  · exact len_flatMap_congr _ _ _ (fun k _ => by
      cases b.txs[k]? with
      | none => rfl
      | some tx => exact tx_len H (k + 1) tx)

end Specie.Block.OwnerEq
