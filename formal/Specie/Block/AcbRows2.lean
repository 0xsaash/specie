import Specie.Block.AcbRows1
import Specie.Block.FloorRows

/-!
Coinbase limb sums and the release count at the block's last row.

coinbase_total shows the accumulators c531 and c532 equal the sums of the low and high limbs
of the coinbase amounts. release_total shows c5388 plus the last SRELW cell equals the number of
releases in the block. Both are read off the record facts and the first-row and last-row
accumulator lemmas of the previous file.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.AcbRows2

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.AcbRows1

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The commitment record lists coinbase output i as the coin built from that coin. -/
theorem coin_cb (i : Nat) (c : Coin) (hc : b.coinbase[i]? = some c) :
    (commitCoins H b)[i]? = some (some (amountWord c.amount, c.owner, c.salt)) := by
  have hi : i < b.coinbase.length := (List.getElem?_eq_some_iff.1 hc).1
  rw [Specie.Block.TxExact.commitCoins_eq]
  have e1 : i < (Specie.Block.TxExact.cbmatC b ++ (List.range b.txs.length).flatMap (Specie.Block.TxExact.blkC b)).length := by
    simp only [List.length_append, Specie.Block.TxExact.cbmatC, List.length_map]; omega
  have e2 : i < (Specie.Block.TxExact.cbmatC b).length := by simp only [Specie.Block.TxExact.cbmatC, List.length_append, List.length_map]; omega
  have e3 : i < (b.coinbase.map (fun c => some (amountWord c.amount, c.owner, c.salt))).length := by simp; exact hi
  rw [List.getElem?_append_left (by simp only [List.length_append] at e1 ⊢; omega), List.getElem?_append_left e2]
  unfold Specie.Block.TxExact.cbmatC
  rw [List.getElem?_append_left e3]
  simp [hc]

/-- A limb accumulator over the coinbase segments equals the sum of the coinbase coins' limbs. -/
theorem coinbase_total (F : RecFacts H b T segs h n s wired pub rest) (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2) (hseg2 : 2 ≤ segs) (l : Nat) (hl : l = 0 ∨ l = 1)
    (A : Nat → Int) (hA0 : A 0 = ((Specie.Machines.LayoutJoint.ppAll segs h n) 0 6 + (frOf (witOf s) wired) 0 4608) * (frOf (witOf s) wired) 0 l)
    (hA : ∀ r, A (r + 1) = A r + (Specie.Machines.LayoutJoint.ppAll segs h n) (r + 1) 0 * (((Specie.Machines.LayoutJoint.ppAll segs h n) (r + 1) 6 + (frOf (witOf s) wired) (r + 1) 4608) * (frOf (witOf s) wired) (r + 1) l)) :
    A ((segs - 1) * h + (h - 1)) = (b.coinbase.map (fun c => if l = 0 then c.amount % 65536 else c.amount / 65536)).sum := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hacc := acc_first segs h n h2 A (fun rr => ((Specie.Machines.LayoutJoint.ppAll segs h n) rr 6 + (frOf (witOf s) wired) rr 4608) * (frOf (witOf s) wired) rr l) (fun q => ((Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) 6 + (frOf (witOf s) wired) (q * h) 4608) * (frOf (witOf s) wired) (q * h) l) hA0 hA (fun q _ => rfl)
    (segs - 1) (by omega) (h - 1) (by omega)
  rw [hacc, show segs - 1 + 1 = segs by omega]
  have w6 : ∀ q, (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) 6 = if q = 0 then 1 else 0 := fun q => by
    rw [Specie.Machines.EnvOf.pp_6]
    by_cases hq : q = 0
    · subst hq; simp; omega
    · have : ¬ q * h < h := by
        have : 1 * h ≤ q * h := Nat.mul_le_mul_right h (by omega)
        omega
      simp [hq, this]
  have w08 : ∀ q, (frOf (witOf s) wired) (q * h) 4608 = if q = 1 ∧ 2 ≤ b.coinbase.length then 1 else 0 := fun q => by
    rw [Specie.Machines.CommitAtWitness.frOf_flag08]
    show (if s.pSCB2 (q * h) then (1 : Int) else 0) = _
    rw [F.hscb]
    simp [Nat.mul_div_cancel q (by omega : 0 < h)]
  have hsplit : ∀ W : Nat → Int, (∀ q, 2 ≤ q → W q = 0) → runSum W 0 segs = runSum W 0 2 := by
    intro W hW
    have e : runSum W 0 segs = runSum W 0 (2 + (segs - 2)) := by rw [Nat.add_sub_cancel' hseg2]
    rw [e, runSum_add, runSum_all_zero _ (0 + 2) (segs - 2) (fun t ht => hW _ (by omega)), Int.add_zero]
  rw [hsplit _ (fun q hq => by
    simp only [w6, w08]
    have h1 : ¬ (q = 0) := by omega
    have h2' : ¬ (q = 1) := by omega
    simp [h1, h2'])]
  have hr2 : ∀ W : Nat → Int, runSum W 0 2 = W 0 + W 1 := fun W => by
    simp [runSum_succ, runSum_zero]
  have hlane : ∀ i (c : Coin), b.coinbase[i]? = some c → (frOf (witOf s) wired) (i * h) l = if l = 0 then c.amount % 65536 else c.amount / 65536 := by
    intro i c hc
    have hv := ino_val F i _ _ _ (coin_cb i c hc)
    have hl' := amount_limbs c.amount
    rcases hl with rfl | rfl
    · rw [hv.1, hl'.1]; simp
    · rw [hv.2, hl'.2]; simp
  have hL : b.coinbase.length = 1 ∨ b.coinbase.length = 2 := by omega
  rcases hL with hL | hL
  · obtain ⟨c0, hcl⟩ := List.length_eq_one_iff.1 hL
    have hc0 : b.coinbase[0]? = some c0 := by rw [hcl]; rfl
    have e0 := hlane 0 c0 hc0
    rw [hr2]
    beta_reduce
    rw [w6 0, w08 0, w6 1, w08 1, e0, hcl]
    have : ¬ (2 ≤ b.coinbase.length) := by omega
    simp [this]
  · obtain ⟨c0, c1, hcl⟩ := List.length_eq_two.1 hL
    have hc0 : b.coinbase[0]? = some c0 := by rw [hcl]; rfl
    have hc1 : b.coinbase[1]? = some c1 := by rw [hcl]; rfl
    have e0 := hlane 0 c0 hc0
    have e1 := hlane 1 c1 hc1
    rw [hr2]
    beta_reduce
    rw [w6 0, w08 0, w6 1, w08 1, e0, e1, hcl]
    simp [hL]

/-- No transaction-block spec is a release (op = 4). -/
theorem blk_op_ne4 (k : Nat) (x : OpSpec) (hx : x ∈ blk H b k) : x.op ≠ 4 := by
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hx
  cases htx : b.txs[k]? with
  | none =>
    have : blk H b k = [] := by unfold blk; rw [htx]
    rw [this] at hx; simp at hx
  | some tx =>
    rcases Specie.Block.FloorRows.blk_spec_cases (H := H) (b := b) k tx htx t x ht with ⟨-, h0⟩ | ⟨-, -, h1⟩ | ⟨-, h3⟩
    · omega
    · omega
    · omega

/-- The release accumulator at the last row equals the number of releases in the block. -/
theorem release_total (F : RecFacts H b T segs h n s wired pub rest) (hp : opPreds (otOf (segSpecsOf H b) h) s)
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs)
    (A : Nat → Int) (hA0 : A 0 = 0)
    (hA : ∀ r, A (r + 1) = (Specie.Machines.LayoutJoint.ppAll segs h n) r 3 * (A r + (frOf (witOf s) wired) r 4375) + (1 - (Specie.Machines.LayoutJoint.ppAll segs h n) r 3) * A r) :
    A ((segs - 1) * h + (h - 1)) + (frOf (witOf s) wired) ((segs - 1) * h + (h - 1)) 4375 = (b.releases.length : Int) := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  obtain ⟨hD, hI, hM, hL, hG, hR, hA'⟩ := hp
  let Wseg : Nat → Int := fun q => match (segSpecsOf H b)[q]? with | some a => (if a.op = 4 then 1 else 0) | none => 0
  have hrow : ∀ q, q < segs → (frOf (witOf s) wired) (q * h + (h - 1)) 4375 = Wseg q := by
    intro q _
    show (if s.pSRELW (q * h + (h - 1)) then (1 : Int) else 0) = _
    rw [hR]
    simp only [otOf, Specie.Machines.SlotBits.seg_div h q (h - 1) (by omega), Wseg]
    cases ha : (segSpecsOf H b)[q]? with
    | none => simp
    | some a => by_cases h4 : a.op = 4 <;> simp [h4]
  have hacc := acc_last segs h n h2 A (fun rr => (frOf (witOf s) wired) rr 4375) Wseg hA0 hA hrow (segs - 1) (by omega)
  rw [hacc, show segs - 1 + 1 = segs by omega]
  have hsplit : runSum Wseg 0 segs = runSum Wseg 0 (segSpecsOf H b).length := by
    have e : runSum Wseg 0 segs = runSum Wseg 0 ((segSpecsOf H b).length + (segs - (segSpecsOf H b).length)) := by
      rw [Nat.add_sub_cancel' hseg]
    have hz0 : runSum Wseg (0 + (segSpecsOf H b).length) (segs - (segSpecsOf H b).length) = 0 :=
      runSum_all_zero Wseg _ _ (fun t ht => by
        have : (segSpecsOf H b)[0 + (segSpecsOf H b).length + t]? = none := by
          rw [List.getElem?_eq_none_iff]; omega
        simp only [Wseg]
        rw [this])
    rw [e, runSum_add, hz0, Int.add_zero]
  rw [hsplit, runSum_list (fun a : OpSpec => if a.op = 4 then (1 : Int) else 0) Wseg (segSpecsOf H b) 0 (fun t ht => by
    obtain ⟨x, hx⟩ : ∃ x, (segSpecsOf H b)[t]? = some x := ⟨(segSpecsOf H b)[t], List.getElem?_eq_getElem ht⟩
    exact ⟨x, hx, by simp only [Wseg, Nat.zero_add, hx]⟩)]
  rw [segSpecs_eq H b, List.map_append, List.sum_append]
  have hz : ((cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).map (fun a : OpSpec => if a.op = 4 then (1 : Int) else 0)).sum = (0 : Int) := by
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, List.mem_append, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have : a.op ≠ 4 := by
      rcases ha with hc | ⟨k, -, hk⟩
      · simp only [cbmat, List.mem_append, List.mem_map] at hc
        rcases hc with ⟨c, -, rfl⟩ | ⟨m, -, rfl⟩ <;> simp
      · exact blk_op_ne4 k a hk
    simp [this]
  rw [hz]
  simp [List.map_map, Function.comp_def, List.map_const', List.sum_replicate]

end Specie.Block.AcbRows2
