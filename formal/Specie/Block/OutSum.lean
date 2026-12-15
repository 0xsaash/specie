import Specie.Block.DelSum
import Specie.Block.MatRest

/-!
Sums of the output-amount limbs over a block's segments.
The coefficient INS - pp6 - SCB2 + SLOCKW - SRELW of the output accumulators is 1 exactly on a
transaction's outputs and its lock tail (the coinbase and release inserts cancel). Over the
segments the accumulators therefore total the transactions' output limbs plus the limbs of the
lock amounts.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.OutSum

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.AcbRows1 Specie.Block.AcbRows3 Specie.Block.DerivRest.FirstDeleteCount Specie.Block.DelSum

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The output coefficient at a segment's first row. -/
def Ecoef (fr pp : Nat → Specie.Machines.ColBuilder.Row) (r : Nat) : Int := fr r 2955 - pp r 6 - fr r 4608 + fr r 4374 - fr r 4375

theorem ecoef (F : RecFacts H b T segs h n s wired pub rest) (q : Nat) :
    Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h)
      = match (segSpecsOf H b)[q]? with
        | some a => (if b.coinbase.length ≤ q then (if a.op = 1 then 1 else 0) else 0) + (if a.op = 3 then 1 else 0)
        | none => 0 := by
  have hh := F.hh
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := F.hp
  have hd : q * h / h = q := Nat.mul_div_cancel q (by omega)
  unfold Ecoef
  have eI : (frOf (witOf s) wired) (q * h) 2955 = if (otOf (segSpecsOf H b) h (q * h) = some 1 ∨ otOf (segSpecsOf H b) h (q * h) = some 4) then 1 else 0 := by
    rw [Specie.Machines.WitnessOf.at_2955]; show (if s.pINS (q * h) then (1 : Int) else 0) = _; rw [hI]; simp
  have eL : (frOf (witOf s) wired) (q * h) 4374 = if otOf (segSpecsOf H b) h (q * h) = some 3 then 1 else 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag74]; show (if s.pSLOCKW (q * h) then (1 : Int) else 0) = _; rw [hL]; simp
  have eR : (frOf (witOf s) wired) (q * h) 4375 = if otOf (segSpecsOf H b) h (q * h) = some 4 then 1 else 0 := by
    rw [Specie.Machines.WitnessOf.at_4375]; show (if s.pSRELW (q * h) then (1 : Int) else 0) = _; rw [hR]; simp
  have eS : (frOf (witOf s) wired) (q * h) 4608 = if (q = 1 ∧ 2 ≤ b.coinbase.length) then 1 else 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag08]; show (if s.pSCB2 (q * h) then (1 : Int) else 0) = _; rw [F.hscb]; simp [hd]
  have e6 : Specie.Machines.LayoutJoint.ppAll segs h n (q * h) 6 = if q = 0 then 1 else 0 := by
    rw [Specie.Machines.EnvOf.pp_6]
    by_cases hq : q = 0
    · subst hq; simp; omega
    · have : ¬ q * h < h := by
        have : 1 * h ≤ q * h := Nat.mul_le_mul_right h (by omega)
        omega
      simp [hq, this]
  rw [eI, eL, eR, eS, e6]
  have hcb := F.h1
  by_cases hq : q < b.coinbase.length
  · have ho := Specie.Block.DerivRest.Structural.ot_cb (H := H) (b := b) (h := h) hcb (q * h) q hq hd
    rw [ho]
    have hs : (segSpecsOf H b)[q]?.map (·.op) = some 1 := by simpa [otOf, hd] using ho
    cases hsp : (segSpecsOf H b)[q]? with
    | none => rw [hsp] at hs; simp at hs
    | some a =>
      rw [hsp] at hs
      have : a.op = 1 := Option.some.inj hs
      simp only [this]
      have hc2 := F.h2
      by_cases h0 : q = 0
      · simp [h0, show ¬ b.coinbase.length ≤ 0 by omega]
      · have h1 : q = 1 := by omega
        simp [h1, show 2 ≤ b.coinbase.length by omega, show ¬ b.coinbase.length ≤ 1 by omega]
  · have e0 : ¬ q = 0 := by omega
    have e1 : ¬ (q = 1 ∧ 2 ≤ b.coinbase.length) := by omega
    rw [if_neg e0, if_neg e1]
    simp only [otOf, hd]
    cases hsp : (segSpecsOf H b)[q]? with
    | none => simp [hq]
    | some a =>
      have hq' : b.coinbase.length ≤ q := by omega
      by_cases h1 : a.op = 1 <;> by_cases h3 : a.op = 3 <;> by_cases h4 : a.op = 4 <;> simp [hq', h1, h3, h4]

def lim (l : Nat) (x : Int) : Int := if l = 0 then x % 65536 else x / 65536

theorem lane_of_coin (F : RecFacts H b T segs h n s wired pub rest) (l : Nat) (hl : l = 0 ∨ l = 1) (j : Nat) (aw ow sl : Specie.Machines.LockAuth.Word) (amt : Int)
    (haw : aw = amountWord amt) (hc : (commitCoins H b)[j]? = some (some (aw, ow, sl))) :
    (frOf (witOf s) wired) (j * h) l = lim l amt := by
  obtain ⟨i0, i1⟩ := Specie.Block.TxExact.ino_val F _ _ _ _ hc
  obtain ⟨a0, a1⟩ := Specie.Block.TxExact.amount_limbs amt
  subst haw
  rcases hl with rfl | rfl
  · simp [lim, i0, a0]
  · simp [lim, i1, a1]

theorem startOf_ge_cb (i : Nat) : b.coinbase.length ≤ startOf H b i := by
  unfold startOf; simp [cbmat, List.length_append]

/-- Position t of transaction i's block: the coefficient is 1 for an output or lock spec. -/
theorem term_at (F : RecFacts H b T segs h n s wired pub rest) (l : Nat) (i t : Nat) (hi : i < b.txs.length) (ht : t < (blk H b i).length) :
    Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) ((startOf H b i + t) * h)
      = match (blk H b i)[t]? with | some a => (if a.op = 1 then 1 else 0) + (if a.op = 3 then 1 else 0) | none => 0 := by
  rw [ecoef F]
  have hsp : (segSpecsOf H b)[startOf H b i + t]? = (blk H b i)[t]? := spec_at_block H b i t hi ht
  rw [hsp]
  have hge := startOf_ge_cb (H := H) (b := b) i
  cases (blk H b i)[t]? with
  | none => rfl
  | some a => simp only [if_pos (show b.coinbase.length ≤ startOf H b i + t by omega)]

/-- Block i's output limbs sum to its outputs' amounts plus the lock amount. -/
theorem block_out_sum (F : RecFacts H b T segs h n s wired pub rest) (l : Nat) (hl : l = 0 ∨ l = 1) (i : Nat) (tx : Tx Sig)
    (htx : b.txs[i]? = some tx) :
    runSum (fun q => Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) * (frOf (witOf s) wired) (q * h) l)
      (startOf H b i) (blk H b i).length
      = (tx.outputs.map (fun o => lim l o.coin.amount)).sum + lim l (Specie.Gen.PubOfBlock.lockAmount tx.kind) := by
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  have hpart := blk_parts H b i tx htx
  have hlenb : (blk H b i).length = tx.inputs.length + tx.outputs.length + (blk H b i).length - tx.inputs.length - tx.outputs.length := by omega
  have hnin : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [hpart]; simp
  have e1 : (blk H b i).length = tx.inputs.length + ((blk H b i).length - tx.inputs.length) := by omega
  have p1 : runSum (fun q => Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) * (frOf (witOf s) wired) (q * h) l)
      (startOf H b i) tx.inputs.length = 0 :=
    runSum_all_zero _ _ _ (fun t ht => by
      show Ecoef _ _ ((startOf H b i + t) * h) * _ = 0
      rw [term_at F l i t hi (by omega), hpart, get_ins _ _ _ t (by simpa using ht)]
      obtain ⟨inp, hinp⟩ : ∃ inp, tx.inputs[t]? = some inp := ⟨_, List.getElem?_eq_getElem ht⟩
      simp [hinp])
  have p2 : runSum (fun q => Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) * (frOf (witOf s) wired) (q * h) l)
      (startOf H b i + tx.inputs.length) tx.outputs.length = (tx.outputs.map (fun o => lim l o.coin.amount)).sum := by
    refine runSum_list (fun o : Output => lim l o.coin.amount) _ tx.outputs _ (fun t ht => ?_)
    obtain ⟨o, ho⟩ : ∃ o, tx.outputs[t]? = some o := ⟨_, List.getElem?_eq_getElem ht⟩
    refine ⟨o, ho, ?_⟩
    have hsp := term_at F l i (tx.inputs.length + t) hi (by omega)
    have hcoin := coin_at_block H b i (tx.inputs.length + t) hi (by rw [blkC_len H b i]; omega)
    have hbc : (blkC b i)[tx.inputs.length + t]? = some (some (amountWord o.coin.amount, o.coin.owner, o.coin.salt)) := by
      unfold blkC
      rw [htx]
      simp only []
      rw [get_outs' _ _ _ tx.inputs.length t (by simp) (by simpa using ht)]
      simp [ho]
    have hc : (commitCoins H b)[startOf H b i + (tx.inputs.length + t)]? = some (some (amountWord o.coin.amount, o.coin.owner, o.coin.salt)) := by
      unfold startOf; rw [hcoin, hbc]
    have hlane := lane_of_coin F l hl _ _ _ _ _ rfl hc
    show Ecoef _ _ ((startOf H b i + tx.inputs.length + t) * h) * _ = _
    rw [show startOf H b i + tx.inputs.length + t = startOf H b i + (tx.inputs.length + t) by omega, hsp, hlane, hpart,
      get_outs' _ _ _ tx.inputs.length t (by simp) (by simpa using ht)]
    simp [ho]
  have p3 : runSum (fun q => Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) * (frOf (witOf s) wired) (q * h) l)
      (startOf H b i + tx.inputs.length + tx.outputs.length) ((blk H b i).length - tx.inputs.length - tx.outputs.length)
      = lim l (Specie.Gen.PubOfBlock.lockAmount tx.kind) := by
    rcases hk : tx.kind with _ | ⟨a, o, mc⟩ | ⟨cid, pr⟩
    · have hblen : (blk H b i).length = tx.inputs.length + tx.outputs.length := by rw [hpart, hk]; simp [Nat.add_assoc]
      rw [show (blk H b i).length - tx.inputs.length - tx.outputs.length = 0 by omega, runSum_zero]
      simp [Specie.Gen.PubOfBlock.lockAmount, lim]
    · have hblen : (blk H b i).length = tx.inputs.length + tx.outputs.length + 1 := by rw [hpart, hk]; simp [Nat.add_assoc]
      rw [show (blk H b i).length - tx.inputs.length - tx.outputs.length = 0 + 1 by omega, runSum_succ, runSum_zero]
      have hsp := term_at F l i (tx.inputs.length + tx.outputs.length) hi (by omega)
      have hcoin := coin_at_block H b i (tx.inputs.length + tx.outputs.length) hi (by rw [blkC_len H b i]; omega)
      have hbc : (blkC b i)[tx.inputs.length + tx.outputs.length]? = some (some (amountWord a, mc, o.chainId)) := by
        unfold blkC; rw [htx]
        simp only []
        rw [hk]
        simp only []
        rw [get_tail0 _ _ _ (tx.inputs.length + tx.outputs.length) (by simp)]
        simp
      have hc : (commitCoins H b)[startOf H b i + (tx.inputs.length + tx.outputs.length)]? = some (some (amountWord a, mc, o.chainId)) := by
        unfold startOf; rw [hcoin, hbc]
      have hlane := lane_of_coin F l hl _ _ _ _ _ rfl hc
      show Ecoef _ _ ((startOf H b i + tx.inputs.length + tx.outputs.length) * h) * _ + 0 = _
      rw [show startOf H b i + tx.inputs.length + tx.outputs.length = startOf H b i + (tx.inputs.length + tx.outputs.length) by omega, hsp, hlane, hpart, hk]
      simp only []
      rw [get_tail0 _ _ _ (tx.inputs.length + tx.outputs.length) (by simp)]
      simp [Specie.Gen.PubOfBlock.lockAmount]
    · have hblen : (blk H b i).length = tx.inputs.length + tx.outputs.length + 1 := by rw [hpart, hk]; simp [Nat.add_assoc]
      rw [show (blk H b i).length - tx.inputs.length - tx.outputs.length = 0 + 1 by omega, runSum_succ, runSum_zero]
      have hsp := term_at F l i (tx.inputs.length + tx.outputs.length) hi (by omega)
      show Ecoef _ _ ((startOf H b i + tx.inputs.length + tx.outputs.length) * h) * _ + 0 = _
      rw [show startOf H b i + tx.inputs.length + tx.outputs.length = startOf H b i + (tx.inputs.length + tx.outputs.length) by omega, hsp, hpart, hk]
      simp only []
      rw [get_tail0 _ _ _ (tx.inputs.length + tx.outputs.length) (by simp)]
      simp [Specie.Gen.PubOfBlock.lockAmount, lim]
  rw [e1, runSum_add, p1, zero_add, show (blk H b i).length - tx.inputs.length = tx.outputs.length + ((blk H b i).length - tx.inputs.length - tx.outputs.length) by omega,
    runSum_add, p2, p3]

theorem ecoef_off (F : RecFacts H b T segs h n s wired pub rest) (q : Nat)
    (hq : q < (cbmat H b).length ∨ startOf H b b.txs.length ≤ q) :
    Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) = 0 := by
  rw [ecoef F]
  have hcbm : (cbmat H b).length = b.coinbase.length + b.matured.length := by simp [cbmat]
  rcases hq with hq | hq
  · by_cases hqc : q < b.coinbase.length
    · have ho := Specie.Block.DerivRest.Structural.ot_cb (H := H) (b := b) (h := h) F.h1 (q * h) q hqc (Nat.mul_div_cancel q (by have := F.hh; omega))
      have hs : (segSpecsOf H b)[q]?.map (·.op) = some 1 := by simpa [otOf, Nat.mul_div_cancel q (show 0 < h by have := F.hh; omega)] using ho
      cases hsp : (segSpecsOf H b)[q]? with
      | none => simp [hsp] at hs
      | some a =>
        rw [hsp] at hs
        have : a.op = 1 := Option.some.inj hs
        simp [this, show ¬ b.coinbase.length ≤ q by omega]
    · have hs := (Specie.Block.MatRest.MaturedSegments.mat_op H b q).2 ⟨by omega, by omega⟩
      cases hsp : (segSpecsOf H b)[q]? with
      | none => simp [hsp] at hs
      | some a =>
        rw [hsp] at hs
        have : a.op = 2 := Option.some.inj hs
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

/-- The output-amount limb accumulators at the last real row. -/
theorem aout_total (F : RecFacts H b T segs h n s wired pub rest) (hseg2 : 2 ≤ segs) (l : Nat) (hl : l = 0 ∨ l = 1) (A : Nat → Int)
    (hA0 : A 0 = Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) 0 * (frOf (witOf s) wired) 0 l)
    (hA : ∀ r, A (r + 1) = A r + (Specie.Machines.LayoutJoint.ppAll segs h n) (r + 1) 0
      * (Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (r + 1) * (frOf (witOf s) wired) (r + 1) l)) :
    A ((segs - 1) * h + (h - 1))
      = (b.txs.map (fun tx => (tx.outputs.map (fun o => lim l o.coin.amount)).sum + lim l (Specie.Gen.PubOfBlock.lockAmount tx.kind))).sum := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hacc := acc_first segs h n h2 A
    (fun rr => Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) rr * (frOf (witOf s) wired) rr l)
    (fun q => Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) * (frOf (witOf s) wired) (q * h) l)
    (by rw [hA0]) hA (fun q _ => rfl) (segs - 1) (by omega) (h - 1) (by omega)
  rw [hacc, show segs - 1 + 1 = segs by omega]
  let Phi : Nat → Int := fun i => match b.txs[i]? with
    | some tx => (tx.outputs.map (fun o => lim l o.coin.amount)).sum + lim l (Specie.Gen.PubOfBlock.lockAmount tx.kind)
    | none => 0
  have hws := blocks_sum (H := H) (b := b)
    (fun q => Ecoef (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) * (frOf (witOf s) wired) (q * h) l) Phi
    (fun q hq => by (try simp only []); rw [ecoef_off F q (Or.inl hq)]; ring)
    (fun q hq => by (try simp only []); rw [ecoef_off F q (Or.inr hq)]; ring)
    (fun i tx htx => by
      rw [block_out_sum F l hl i tx htx]
      simp only [Phi, htx])
    segs F.hL
  rw [hws]
  exact runSum_list (fun tx : Tx Sig => (tx.outputs.map (fun o => lim l o.coin.amount)).sum + lim l (Specie.Gen.PubOfBlock.lockAmount tx.kind)) Phi b.txs 0
    (fun t ht' => by
      obtain ⟨x, hx⟩ : ∃ x, b.txs[t]? = some x := ⟨b.txs[t], List.getElem?_eq_getElem ht'⟩
      exact ⟨x, hx, by simp only [Phi, Nat.zero_add, hx]⟩)

end Specie.Block.OutSum
