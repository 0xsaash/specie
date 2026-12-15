import Specie.Block.DerivRest

/-!
Input-amount limb sums over the delete segments.

Over the delete segments, the `INO` limb at a segment's first row is the limb of the spent coin's
amount, so the running sum of `DEL * INO[l]` over all segments equals the sum of the transactions'
input-amount limbs.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.DelSum

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.AcbRows1 Specie.Block.AcbRows3 Specie.Block.DerivRest.FirstDeleteCount

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The sum of per-block sums is the total over all segments when the weight vanishes outside txs. -/
theorem blocks_sum (G Φ : Nat → Int) (hcb : ∀ q, q < (cbmat H b).length → G q = 0)
    (hrel : ∀ q, startOf H b b.txs.length ≤ q → G q = 0)
    (hblk : ∀ i tx, b.txs[i]? = some tx → runSum G (startOf H b i) (blk H b i).length = Φ i)
    (segs : Nat) (hseg : (segSpecsOf H b).length ≤ segs) :
    runSum G 0 segs = runSum Φ 0 b.txs.length := by
  have claim : ∀ m, m ≤ b.txs.length → runSum G 0 (startOf H b m) = runSum Φ 0 m := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : startOf H b 0 = (cbmat H b).length := by simp [startOf]
      rw [e, runSum_zero]
      exact runSum_all_zero G 0 _ (fun t ht => hcb _ (by rw [Nat.zero_add]; exact ht))
    | succ m ih =>
      intro hm
      obtain ⟨tx, htx⟩ : ∃ tx, b.txs[m]? = some tx := ⟨b.txs[m], List.getElem?_eq_getElem (by omega)⟩
      rw [startOf_succ, runSum_add, ih (by omega), runSum_snoc]
      congr 1
      rw [Nat.zero_add]
      exact hblk m tx htx
  have hle : startOf H b b.txs.length ≤ (segSpecsOf H b).length := by
    rw [segSpecs_eq]; simp [startOf]
  have e : runSum G 0 segs = runSum G 0 (startOf H b b.txs.length + (segs - startOf H b b.txs.length)) := by
    rw [Nat.add_sub_cancel' (by omega)]
  rw [e, runSum_add, claim _ (le_refl _)]
  have hz : runSum G (0 + startOf H b b.txs.length) (segs - startOf H b b.txs.length) = 0 :=
    runSum_all_zero G _ _ (fun t ht => hrel _ (by omega))
  rw [hz, Int.add_zero]

/-- The `DEL` column at a segment's first row is the segment's op-0 indicator. -/
theorem del_col (F : RecFacts H b T segs h n s wired pub rest) (q : Nat) :
    (frOf (witOf s) wired) (q * h) 2954 = match (segSpecsOf H b)[q]? with | some a => (if a.op = 0 then 1 else 0) | none => 0 := by
  have hh := F.hh
  obtain ⟨hD, -⟩ := F.hp
  rw [Specie.Machines.WitnessOf.at_2954]
  show (if s.pDEL (q * h) then (1 : Int) else 0) = _
  rw [hD]
  simp only [otOf, Nat.mul_div_cancel q (show 0 < h by omega)]
  cases (segSpecsOf H b)[q]? with
  | none => simp
  | some a => by_cases h0 : a.op = 0 <;> simp [h0]

/-- The `DEL` column vanishes on the coinbase/matured segments and on the release segments. -/
theorem del_zero_off (F : RecFacts H b T segs h n s wired pub rest) (q : Nat)
    (hq : q < (cbmat H b).length ∨ startOf H b b.txs.length ≤ q) : (frOf (witOf s) wired) (q * h) 2954 = 0 := by
  rw [del_col F q]
  rcases hq with hq | hq
  · have hget : (segSpecsOf H b)[q]? = (cbmat H b)[q]? := by
      rw [segSpecs_eq, List.append_assoc, List.getElem?_append_left hq]
    obtain ⟨a, ha⟩ : ∃ a, (cbmat H b)[q]? = some a := ⟨(cbmat H b)[q], List.getElem?_eq_getElem hq⟩
    rw [hget, ha]
    have := cbmat_nodel H b a (List.mem_of_getElem? ha)
    simp [this]
  · unfold startOf at hq
    rw [segSpecs_eq, List.getElem?_append_right (by simpa using hq)]
    cases hr : (List.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)) b.releases)[q - (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length]? with
    | none => simp
    | some a =>
      have hm := List.mem_of_getElem? hr
      simp only [List.mem_map] at hm
      obtain ⟨r, -, rfl⟩ := hm
      simp

/-- Over transaction `i`'s segments the weight sums to the limb of its inputs' amounts. -/
theorem block_in_sum (F : RecFacts H b T segs h n s wired pub rest) (l : Nat) (hl : l = 0 ∨ l = 1) (i : Nat) (tx : Tx Sig)
    (htx : b.txs[i]? = some tx) :
    runSum (fun q => (frOf (witOf s) wired) (q * h) 2954 * (frOf (witOf s) wired) (q * h) l) (startOf H b i) (blk H b i).length
      = (tx.inputs.map (fun x => if l = 0 then x.coin.amount % 65536 else x.coin.amount / 65536)).sum := by
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  have hblkc : (blkC b i).length = (blk H b i).length := blkC_len H b i
  have hnin : tx.inputs.length ≤ (blk H b i).length := by
    rw [blk_parts H b i tx htx]; simp
  have e : (blk H b i).length = tx.inputs.length + ((blk H b i).length - tx.inputs.length) := by omega
  rw [e, runSum_add]
  have hz : runSum (fun q => (frOf (witOf s) wired) (q * h) 2954 * (frOf (witOf s) wired) (q * h) l)
      (startOf H b i + tx.inputs.length) ((blk H b i).length - tx.inputs.length) = 0 :=
    runSum_all_zero _ _ _ (fun t ht => by
      obtain ⟨x, hx, -, hne⟩ := blk_ops (H := H) (b := b) i tx htx (tx.inputs.length + t) (by omega)
      have hsp : (segSpecsOf H b)[startOf H b i + (tx.inputs.length + t)]? = (blk H b i)[tx.inputs.length + t]? :=
        spec_at_block H b i (tx.inputs.length + t) hi (by omega)
      have hne' := hne (by omega)
      show (frOf (witOf s) wired) ((startOf H b i + tx.inputs.length + t) * h) 2954 * _ = 0
      rw [show startOf H b i + tx.inputs.length + t = startOf H b i + (tx.inputs.length + t) by omega, del_col F, hsp, hx]
      simp [hne'])
  rw [hz, Int.add_zero]
  refine runSum_list (fun x : Input Sig => if l = 0 then x.coin.amount % 65536 else x.coin.amount / 65536) _ tx.inputs _ (fun t ht => ?_)
  obtain ⟨inp, hinp⟩ : ∃ inp, tx.inputs[t]? = some inp := ⟨tx.inputs[t], List.getElem?_eq_getElem ht⟩
  refine ⟨inp, hinp, ?_⟩
  obtain ⟨x, hx, hop, -⟩ := blk_ops (H := H) (b := b) i tx htx t (by omega)
  have hsp : (segSpecsOf H b)[startOf H b i + t]? = (blk H b i)[t]? := spec_at_block H b i t hi (by omega)
  have hcoin := coin_at_block H b i t hi (by omega)
  have hbc : (blkC b i)[t]? = some (some (amountWord inp.coin.amount, inp.coin.owner, inp.coin.salt)) := by
    unfold blkC
    rw [htx]
    simp only []
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simpa using ht)]
    simp [hinp]
  have hc : (commitCoins H b)[startOf H b i + t]? = some (some (amountWord inp.coin.amount, inp.coin.owner, inp.coin.salt)) := by
    unfold startOf; rw [hcoin, hbc]
  obtain ⟨i0, i1⟩ := Specie.Block.TxExact.ino_val F _ _ _ _ hc
  obtain ⟨a0, a1⟩ := Specie.Block.TxExact.amount_limbs inp.coin.amount
  show (frOf (witOf s) wired) ((startOf H b i + t) * h) 2954 * _ = _
  rw [del_col F, hsp, hx]
  have hx0 : x.op = 0 := hop ht
  rcases hl with rfl | rfl
  · simp [hx0, i0, a0]
  · simp [hx0, i1, a1]

/-- The input-amount limb accumulator at the last real row is the sum of input limbs. -/
theorem ain_total (F : RecFacts H b T segs h n s wired pub rest) (hseg2 : 2 ≤ segs) (l : Nat) (hl : l = 0 ∨ l = 1) (A : Nat → Int)
    (hA0 : A 0 = (frOf (witOf s) wired) 0 2954 * (frOf (witOf s) wired) 0 l)
    (hA : ∀ r, A (r + 1) = A r + (Specie.Machines.LayoutJoint.ppAll segs h n) (r + 1) 0 * ((frOf (witOf s) wired) (r + 1) 2954 * (frOf (witOf s) wired) (r + 1) l)) :
    A ((segs - 1) * h + (h - 1))
      = (b.txs.map (fun tx => (tx.inputs.map (fun x => if l = 0 then x.coin.amount % 65536 else x.coin.amount / 65536)).sum)).sum := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hacc := acc_first segs h n h2 A (fun rr => (frOf (witOf s) wired) rr 2954 * (frOf (witOf s) wired) rr l)
    (fun q => (frOf (witOf s) wired) (q * h) 2954 * (frOf (witOf s) wired) (q * h) l) hA0 hA (fun q _ => rfl) (segs - 1) (by omega) (h - 1) (by omega)
  rw [hacc, show segs - 1 + 1 = segs by omega]
  let Phi : Nat → Int := fun i => match b.txs[i]? with
    | some tx => (tx.inputs.map (fun x => if l = 0 then x.coin.amount % 65536 else x.coin.amount / 65536)).sum
    | none => 0
  have hws := blocks_sum (H := H) (b := b) (fun q => (frOf (witOf s) wired) (q * h) 2954 * (frOf (witOf s) wired) (q * h) l) Phi
    (fun q hq => by (try simp only []); rw [del_zero_off F q (Or.inl hq)]; ring)
    (fun q hq => by (try simp only []); rw [del_zero_off F q (Or.inr hq)]; ring)
    (fun i tx htx => by
      rw [block_in_sum F l hl i tx htx]
      simp only [Phi, htx])
    segs F.hL
  rw [hws]
  exact runSum_list (fun tx : Tx Sig => (tx.inputs.map (fun x => if l = 0 then x.coin.amount % 65536 else x.coin.amount / 65536)).sum) Phi b.txs 0
    (fun t ht' => by
      obtain ⟨x, hx⟩ : ∃ x, b.txs[t]? = some x := ⟨b.txs[t], List.getElem?_eq_getElem ht'⟩
      exact ⟨x, hx, by simp only [Phi, Nat.zero_add, hx]⟩)

end Specie.Block.DelSum
