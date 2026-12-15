
import Specie.Block.DigWords
import Specie.Block.MsgWeld
import Specie.Machines.SigLanes
import Specie.Block.TxMsgRun

/-!
Message-lane fidelity for transaction messages, in three sections.
Register: the TXMSG register is loaded on a transaction's first delete row and held along its block.
Segments: a segment with SLO_SEG set is a spend's last output or a lock/register tail.
Fidelity: at a lane segment, TXMSG on row s+18 equals tx_message of DIGACC on row s+2.
-/



set_option maxHeartbeats 4000000

namespace Specie.Block.LaneMsg.Register

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.SegmentWord Specie.Block.DigWords.TxFold Specie.Block.DigWords.RowOneAndNoReset

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The first-delete flag c2962 is zero at the first row of every later segment of a block. -/
theorem c2962_in_block (F : RecFacts H b T segs h n s wired pub rest) (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (h1 : 1 ≤ t) (ht : t < (blk H b i).length) :
    Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + t) * h) = 0 := by
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  have hq := pos_lt_segs F i t hi ht
  have hd : ∀ r, frOf (witOf s) wired r 2954 = if decide (dS (segSpecsOf H b) (r / h) = 1) = true then 1 else 0 := by
    intro r
    rw [d_row F r]
    unfold dS
    cases hs : (segSpecsOf H b)[r / h]? with
    | none => simp
    | some a => by_cases ha : a.op = 0 <;> simp [ha]
  have hp3 : ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 3 = if r < segs * h ∧ r % h = h - 1 then 1 else 0 := fun r => Specie.Machines.EnvOf.pp_3 segs h n r
  have pv := Specie.Block.TxMsgRun.prevdel h segs (fun r => Specie.Machines.LayoutJoint.ppAll segs h n r 3) (fun r => frOf (witOf s) wired r 2954)
    (Specie.Machines.ColBuilder.c2960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun q => decide (dS (segSpecsOf H b) q = 1))
    (by omega) hp3 hd rfl (fun r => rfl) ((startOf H b i + t) * h) (by
      have : (startOf H b i + t + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
      rw [Nat.succ_mul] at this; nlinarith)
  have hdv : (startOf H b i + t) * h / h = startOf H b i + t := Nat.mul_div_cancel _ (by omega)
  rw [hdv] at pv
  have e1 := dS_block (H := H) (b := b) hsh i tx htx t ht
  have e0 := dS_block (H := H) (b := b) hsh i tx htx (t - 1) (by omega)
  have ee : startOf H b i + t - 1 = startOf H b i + (t - 1) := by omega
  unfold Specie.Machines.ColBuilder.c2962
  rw [pv, hd, hdv, ee]
  by_cases hin : t < tx.inputs.length
  · have : t - 1 < tx.inputs.length := by omega
    simp [e1, e0, hin, this, show 1 ≤ startOf H b i + t by have := start_ge_cb (H := H) (b := b) i; omega]
  · simp [e1, hin]

/-- On the first row of segment q, c2960 (PREVDEL) says whether segment q-1 is a delete. -/
theorem c2960_at (F : RecFacts H b T segs h n s wired pub rest) (q : Nat) (hq : q < segs) :
    Specie.Machines.ColBuilder.c2960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h)
      = if 1 ≤ q ∧ dS (segSpecsOf H b) (q - 1) = 1 then 1 else 0 := by
  have hh := F.hh
  have hd : ∀ r, frOf (witOf s) wired r 2954 = if decide (dS (segSpecsOf H b) (r / h) = 1) = true then 1 else 0 := by
    intro r
    rw [d_row F r]
    unfold dS
    cases hs : (segSpecsOf H b)[r / h]? with
    | none => simp
    | some a => by_cases ha : a.op = 0 <;> simp [ha]
  have hp3 : ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 3 = if r < segs * h ∧ r % h = h - 1 then 1 else 0 := fun r => Specie.Machines.EnvOf.pp_3 segs h n r
  have pv := Specie.Block.TxMsgRun.prevdel h segs (fun r => Specie.Machines.LayoutJoint.ppAll segs h n r 3) (fun r => frOf (witOf s) wired r 2954)
    (Specie.Machines.ColBuilder.c2960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun q => decide (dS (segSpecsOf H b) q = 1))
    (by omega) hp3 hd rfl (fun r => rfl) (q * h) (by
      have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
      rw [Nat.succ_mul] at this; nlinarith)
  have hdv : q * h / h = q := Nat.mul_div_cancel _ (by omega)
  rw [hdv] at pv
  rw [pv]
  simp

/-- One step of TXMSG register lane k. -/
theorem txmsg_step (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r k : Nat) (hk : k < 12) :
    Specie.Machines.ColBuilder.col (3948 + k) fr pp pub (r + 1)
      = (Specie.Machines.ColBuilder.c2962 fr pp pub (r + 1) * pp (r + 1) 0) * fr (r + 1) (1520 + k)
        + (1 - Specie.Machines.ColBuilder.c2962 fr pp pub (r + 1) * pp (r + 1) 0) * Specie.Machines.ColBuilder.col (3948 + k) fr pp pub r := by
  interval_cases k <;> rfl

/-- The TXMSG register holds along a transaction's block once loaded. -/
theorem txmsg_hold (F : RecFacts H b T segs h n s wired pub rest) (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < (blk H b i).length) (k : Nat) (hk : k < 12) :
    ∀ d, startOf H b i * h + d ≤ (startOf H b i + t) * h + 18 →
      Specie.Machines.ColBuilder.col (3948 + k) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (startOf H b i * h + d)
        = Specie.Machines.ColBuilder.col (3948 + k) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (startOf H b i * h) := by
  have hh := F.hh
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    rw [← Nat.add_assoc, txmsg_step _ _ _ _ k hk, ih (by omega)]
    have hz : Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (startOf H b i * h + d + 1)
        * Specie.Machines.LayoutJoint.ppAll segs h n (startOf H b i * h + d + 1) 0 = 0 := by
      by_cases hm : (startOf H b i * h + d + 1) % h = 0
      ·
        obtain ⟨q', hq'⟩ : ∃ q', startOf H b i * h + d + 1 = q' * h :=
          ⟨(startOf H b i * h + d + 1) / h, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm⟩
        have hlo : startOf H b i < q' := by
          by_contra hn
          have : q' * h ≤ startOf H b i * h := Nat.mul_le_mul_right h (by omega)
          omega
        have hhi : q' ≤ startOf H b i + t := by
          by_contra hn
          have : (startOf H b i + t + 1) * h ≤ q' * h := Nat.mul_le_mul_right h (by omega)
          rw [Nat.succ_mul] at this; nlinarith
        have := c2962_in_block F hsh i tx htx (q' - startOf H b i) (by omega) (by omega)
        rw [hq', show startOf H b i + (q' - startOf H b i) = q' by omega] at *
        rw [this]; simp
      · have : Specie.Machines.LayoutJoint.ppAll segs h n (startOf H b i * h + d + 1) 0 = 0 := by
          rw [Specie.Machines.EnvOf.pp_0, if_neg]; rintro ⟨-, h2⟩; exact hm h2
        rw [this]; simp
    rw [hz]; simp

/-- The register on a transaction's first delete row equals the lane there. -/
theorem txmsg_load (F : RecFacts H b T segs h n s wired pub rest) (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (k : Nat) (hk : k < 12) :
    Specie.Machines.ColBuilder.col (3948 + k) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (startOf H b i * h)
      = frOf (witOf s) wired (startOf H b i * h) (1520 + k) := by
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨hfd, sp, hsp, hop, htxi⟩ := first_del (H := H) hsh F.h1 i tx htx
  obtain ⟨hs1, y, hy, hy0⟩ := prev_nodel (H := H) hsh F.h1 i tx htx
  have hq : startOf H b i < segs := by
    have := pos_lt_segs F i 0 hi (by
      obtain ⟨h1, h2⟩ := hsh tx (List.mem_of_getElem? htx); rw [blk_parts H b i tx htx]; simp; omega)
    simpa using this
  obtain ⟨p, hp⟩ : ∃ p, startOf H b i * h = p + 1 := ⟨startOf H b i * h - 1, by
    have : 1 ≤ startOf H b i * h := Nat.mul_pos (by omega) (by omega); omega⟩
  rw [hp, txmsg_step _ _ _ _ k hk, ← hp]
  have c60 := c2960_at F (startOf H b i) hq
  have d0 : dS (segSpecsOf H b) (startOf H b i - 1) = 0 := by
    unfold dS; rw [hy]; simp [hy0]
  have c62 : Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (startOf H b i * h) = 1 := by
    unfold Specie.Machines.ColBuilder.c2962
    have d1 : dS (segSpecsOf H b) (startOf H b i) = 1 := by unfold dS; rw [hsp]; simp [hop]
    rw [c60, d_row F, Nat.mul_div_cancel _ (by omega), d0, d1]
    simp
  have p0 : Specie.Machines.LayoutJoint.ppAll segs h n (startOf H b i * h) 0 = 1 := by
    rw [Specie.Machines.EnvOf.pp_0, if_pos]
    refine ⟨?_, Nat.mul_mod_left _ _⟩
    have : (startOf H b i + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.succ_mul] at this; omega
  rw [← hp] at *
  rw [c62, p0]; simp

end Specie.Block.LaneMsg.Register



set_option maxHeartbeats 4000000

namespace Specie.Block.LaneMsg.Segments

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.SegmentFacts Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.TxFold

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- A position inside the transaction region lies in the block of some transaction. -/
theorem locate (q : Nat) : ∀ m, startOf H b 0 ≤ q → q < startOf H b m →
    ∃ k tx, b.txs[k]? = some tx ∧ startOf H b k ≤ q ∧ q < startOf H b k + (blk H b k).length := by
  intro m
  induction m with
  | zero => intro h1 h2; omega
  | succ m ih =>
    intro h1 h2
    by_cases hq : q < startOf H b m
    · exact ih h1 hq
    · rw [startOf_succ] at h2
      have hl : 0 < (blk H b m).length := by omega
      cases hk : b.txs[m]? with
      | none => unfold blk at hl; rw [hk] at hl; simp at hl
      | some tx => exact ⟨m, tx, hk, by omega, h2⟩

/-- SLO_SEG on row 2 of segment q means a spend's last output or a lock/register tail. -/
theorem slo_classify (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (q : Nat) (hf : frOf (witOf s) wired (q * h + 2) 3458 = 1) :
    ∃ i tx, b.txs[i]? = some tx ∧
      ((tx.kind = .spend ∧ q = startOf H b i + (tx.inputs.length + tx.outputs.length - 1))
      ∨ ((∃ a o mc, tx.kind = .lock a o mc) ∨ (∃ cid p, tx.kind = .register cid p)) ∧ q = startOf H b i + (tx.inputs.length + tx.outputs.length)) := by
  have hh := F.hh
  have hmod : (q * h + 2) / h = q := Specie.Machines.SlotBits.seg_div h q 2 (by omega)
  rw [Specie.Machines.WitnessOf.at_3458] at hf
  have hs : s.pSLO_SEG (q * h + 2) = true := by
    have : (if s.pSLO_SEG (q * h + 2) then (1 : Int) else 0) = 1 := hf
    by_contra hn; simp [hn] at this
  rw [hpl.slo] at hs
  unfold sloAt sloOf at hs
  rw [hmod] at hs
  cases hq : (segSpecsOf H b)[q]? with
  | none => rw [hq] at hs; simp at hs
  | some a =>
    rw [hq] at hs
    simp only [decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true, decide_eq_true_iff, Bool.decide_or, Bool.or_eq_true] at hs
    have hseg := segSpecs_eq H b
    have hq' := hq
    rw [hseg] at hq'
    have hcl : (cbmat H b).length = startOf H b 0 := by unfold startOf; simp
    by_cases hc : q < (cbmat H b).length
    · exfalso
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hc] at hq'
      have hm := List.mem_of_getElem? hq'
      have := cbmat_nodel H b a hm
      have htxi := cbmat_txi H b a hm
      simp only [cbmat, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨c, -, rfl⟩ | ⟨m, -, rfl⟩ <;> simp at hs htxi <;> omega
    · by_cases hm : q < startOf H b b.txs.length
      · obtain ⟨k, tx, htx, hlo, hhi⟩ := locate (H := H) (b := b) q b.txs.length (by omega) hm
        obtain ⟨h1, h2⟩ := hsh tx (List.mem_of_getElem? htx)
        have hpar := blk_parts H b k tx htx
        have hlen : (blk H b k).length = tx.inputs.length + tx.outputs.length ∨ (blk H b k).length = tx.inputs.length + tx.outputs.length + 1 := by
          rw [hpar]; cases tx.kind <;> simp <;> omega
        obtain ⟨x, hx, hxt, h0, h1', h3⟩ := seg_spec (H := H) (b := b) k tx htx (q - startOf H b k) (by omega)
        rw [show startOf H b k + (q - startOf H b k) = q by omega, hq] at hx
        have hxa : x = a := (Option.some.inj hx).symm
        subst hxa
        refine ⟨k, tx, htx, ?_⟩
        rcases hs with ⟨ho1, htxi, hl, hr, hn⟩ | ho
        ·
          left
          have hv2 : txVersionOf (segSpecsOf H b) h b (q * h + 2) ≠ some 2 := by rw [hS2] at hl; simpa using hl
          have hv3 : txVersionOf (segSpecsOf H b) h b (q * h + 2) ≠ some 3 := by rw [hS3] at hr; simpa using hr
          have hver : txVersionOf (segSpecsOf H b) h b (q * h + 2) = some tx.kind.version := by
            unfold txVersionOf; rw [hmod, hq]
            simp only [hxt, ho1]
            rw [if_pos ⟨by omega, by omega⟩]; simp [htx]
          rw [hver] at hv2 hv3
          have hk : tx.kind = .spend := by cases hkk : tx.kind <;> simp_all [Kind.version]
          have hge : tx.inputs.length ≤ q - startOf H b k := by
            by_contra hn'; have := h0 (by omega); omega
          have hlt : q - startOf H b k < tx.inputs.length + tx.outputs.length := by
            by_contra hn'; have := h3 (by omega); omega
          refine ⟨hk, ?_⟩
          by_contra hne
          have hlt2 : q - startOf H b k + 1 < tx.inputs.length + tx.outputs.length := by omega
          obtain ⟨y, hy, hyt, -, hy1, -⟩ := seg_spec (H := H) (b := b) k tx htx (q - startOf H b k + 1) (by omega)
          have hy1' := hy1 (by omega) hlt2
          have : hasNextAt (segSpecsOf H b) h (q * h + 2) = true := by
            unfold hasNextAt; rw [hmod, show q + 1 = startOf H b k + (q - startOf H b k + 1) by omega, hy]
            simp [hy1', hyt]
          rw [this] at hn; simp at hn
        ·
          right
          have hge : tx.inputs.length + tx.outputs.length ≤ q - startOf H b k := by
            by_contra hn'
            rcases ho with ho | ho
            · by_cases hin : q - startOf H b k < tx.inputs.length
              · have := h0 hin; omega
              · have := h1' (by omega) (by omega); omega
            · by_cases hin : q - startOf H b k < tx.inputs.length
              · have := h0 hin; omega
              · have := h1' (by omega) (by omega); omega
          have hnk : tx.kind ≠ .spend := by
            intro hk; rw [hpar, hk] at hhi; simp at hhi; omega
          refine ⟨?_, by omega⟩
          cases hkk : tx.kind with
          | spend => exact absurd hkk hnk
          | lock a o mc => exact Or.inl ⟨a, o, mc, rfl⟩
          | register cid p => exact Or.inr ⟨cid, p, rfl⟩
      · exfalso
        have hq2 : startOf H b b.txs.length ≤ q := by omega
        have hq3 : (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length ≤ q := by
          have : startOf H b b.txs.length = (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length := rfl
          omega
        rw [List.getElem?_append_right hq3] at hq'
        have hm := List.mem_of_getElem? hq'
        simp only [List.mem_map] at hm
        obtain ⟨r, -, rfl⟩ := hm
        simp at hs



set_option maxHeartbeats 4000000

end Specie.Block.LaneMsg.Segments

namespace Specie.Block.LaneMsg.Fidelity

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.SegmentFacts Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.SegmentWord Specie.Block.DigWords.TxFold Specie.Block.DigWords.IsDig Specie.Block.LaneMsg.Register Specie.Block.LaneMsg.Segments

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem col_1520 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r k : Nat) (hk : k < 12) :
    Specie.Machines.ColBuilder.col (1520 + k) fr pp pub r = fr r (1520 + k) := by
  interval_cases k <;> rfl

/-- TXMSG on row 18 of any later segment of transaction i's block is its message. -/
theorem txmsg_value (D : DigHyp H b T segs h n s wired pub rest Q height)
    (hmsg : s.dMSG = Specie.Machines.SigLanes.msgLaneTx Q height H b (segSpecsOf H b) h)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < (blk H b i).length) :
    Specie.Machines.LockAuth.word (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      ((startOf H b i + t) * h + 18) 3948 = message Q height H tx := by
  have hh := D.F.hh
  obtain ⟨hfd, sp, hsp, hop, htxi⟩ := first_del (H := H) D.hsh D.F.h1 i tx htx
  funext k
  show Specie.Machines.ColBuilder.col (3948 + k.val) _ _ _ _ = _
  rw [show (startOf H b i + t) * h + 18 = startOf H b i * h + (t * h + 18) by rw [Nat.add_mul]; omega]
  rw [txmsg_hold D.F D.hsh i tx htx t ht k.val k.isLt (t * h + 18) (by rw [Nat.add_mul]; omega),
    txmsg_load D.F D.hsh i tx htx k.val k.isLt]
  have mc := Specie.Block.MsgWeld.msg_cell T segs h n s wired pub (startOf H b i * h) k.val k.isLt
  rw [Specie.Machines.DigestSpend.main_col, col_1520 _ _ _ _ _ k.isLt, hmsg] at mc
  rw [mc]
  unfold Specie.Machines.SigLanes.msgLaneTx
  rw [if_pos ⟨Nat.mul_mod_left _ _, by rw [Nat.mul_div_cancel _ (by omega), hsp]; simp [hop]⟩]
  rw [Nat.mul_div_cancel _ (by omega), hsp]
  simp only [Option.map_some, Option.getD_some, htxi]
  unfold Specie.Machines.SigLanes.txMsgOf
  rw [if_neg (by omega)]
  simp only [Nat.add_sub_cancel, htx]
  simp [Specie.Gen.PubOfBlock.lb, k.isLt]

/-- At a lane segment, TXMSG on row 18 is tx_message of DIGACC on row 2. -/
theorem lane_msg_at (D : DigHyp H b T segs h n s wired pub rest Q height)
    (hmsg : s.dMSG = Specie.Machines.SigLanes.msgLaneTx Q height H b (segSpecsOf H b) h)
    (same : H.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ)
    (q : Nat) (hf : frOf (witOf s) wired (q * h + 2) 3458 = 1) :
    Specie.Machines.LockAuth.word (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (q * h + 18) 3948
      = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ
          (Specie.Machines.LockAuth.word (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (q * h + 2) 2989) := by
  obtain ⟨i, tx, htx, hcase⟩ := slo_classify D.F D.hpl D.hS2 D.hS3 D.hsh q hf
  obtain ⟨h1, h2⟩ := D.hsh tx (List.mem_of_getElem? htx)
  have hdg : Specie.Machines.LockAuth.word (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (q * h + 2) 2989
      = dig Q height H tx ∧ ∃ t, t < (blk H b i).length ∧ q = startOf H b i + t := by
    rcases hcase with ⟨hk, hq⟩ | ⟨hk, hq⟩
    · have hlen : tx.inputs.length + tx.outputs.length - 1 < (blk H b i).length := by
        rw [blk_parts H b i tx htx, hk]; simp; omega
      refine ⟨?_, _, hlen, hq⟩
      have := dig_spend D i tx htx hk
      rw [← hq] at this
      exact this
    · have hlen : tx.inputs.length + tx.outputs.length < (blk H b i).length := by
        rcases hk with ⟨a, o, mc, hk⟩ | ⟨cid, p, hk⟩ <;> (rw [blk_parts H b i tx htx, hk]; simp)
      refine ⟨?_, _, hlen, hq⟩
      rcases hk with ⟨a, o, mc, hk⟩ | ⟨cid, p, hk⟩
      · have := dig_lock D i tx htx a o mc hk
        rw [← hq] at this
        exact this
      · have := dig_reg D i tx htx cid p hk
        rw [← hq] at this
        exact this
  obtain ⟨hd, t, ht, hqt⟩ := hdg
  rw [hd]
  have hm := txmsg_value D hmsg i tx htx t ht
  rw [← hqt] at hm
  rw [hm]
  unfold message
  rw [same]

end Specie.Block.LaneMsg.Fidelity

