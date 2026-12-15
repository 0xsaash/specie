import Specie.Block.TxCounts
import Specie.Machines.RailLeafSeg
import Specie.Machines.RailCells

/-!
The counters on the constructed trace: at a transaction's end window (`STXEW = 1`),
`c4827` / `c4828` equal the transaction's input and output counts.
It connects the row-level counter columns to the list-level machine of `Specie.Block.TxCounts`:
each row's delete flag and each segment's output bit match the segment specs, so the accumulators
agree with the machine, and the window flag identifies the segment whose counts are read.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.TxCountsRows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Machines.DigestSpend

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem accSeq_congr (d w w' : Nat → Int) (q : Nat) (h : ∀ j, j ≤ q → w j = w' j) : accSeq d w q = accSeq d w' q := by
  induction q with
  | zero => simpa [accSeq] using h 0 (le_refl 0)
  | succ q ih =>
    simp only [accSeq]
    rw [ih (fun j hj => h j (by omega)), h (q + 1) (le_refl _)]

/-- Every row's DEL equals its segment's delete bit. -/
theorem d_row (F : RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    frOf (witOf s) wired r 2954 = dS (segSpecsOf H b) (r / h) := by
  obtain ⟨hD, -⟩ := F.hp
  rw [at_2954]
  show (if s.pDEL r then (1 : Int) else 0) = _
  rw [hD]
  unfold dS otOf
  cases hq : (segSpecsOf H b)[r / h]? with
  | none => simp [hq]
  | some a => simp [hq]

open Specie.Machines.LiveSlots Specie.Machines.RailCells in
/-- The output bit at a segment's first row is 1 exactly on a transaction's ordinary outputs. -/
theorem w_row (F : RecFacts H b T segs h n s wired pub rest) (q : Nat) (hq : q < segs) :
    frOf (witOf s) wired (q * h) 2955 - Specie.Machines.LayoutJoint.ppAll segs h n (q * h) 6 - frOf (witOf s) wired (q * h) 4608
      - frOf (witOf s) wired (q * h) 4375 = ovS (segSpecsOf H b) q := by
  have hh := F.hh
  have h1 := F.h1
  have h2 := F.h2
  obtain ⟨-, hI, -, -, -, hR, -⟩ := F.hp
  have hdiv : q * h / h = q := Nat.mul_div_cancel q (by omega)
  have fI : frOf (witOf s) wired (q * h) 2955 = if ((segSpecsOf H b)[q]?.map (·.op)) = some 1 ∨ ((segSpecsOf H b)[q]?.map (·.op)) = some 4 then 1 else 0 := by
    rw [at_2955]; show (if s.pINS (q * h) then (1 : Int) else 0) = _; rw [hI]; simp [otOf, hdiv]
  have fR : frOf (witOf s) wired (q * h) 4375 = if ((segSpecsOf H b)[q]?.map (·.op)) = some 4 then 1 else 0 := by
    rw [at_4375]; show (if s.pSRELW (q * h) then (1 : Int) else 0) = _; rw [hR]; simp [otOf, hdiv]
  have fS : frOf (witOf s) wired (q * h) 4608 = if q = 1 ∧ 2 ≤ b.coinbase.length then 1 else 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag08]; show (if s.pSCB2 (q * h) then (1 : Int) else 0) = _; rw [F.hscb]; simp [hdiv]
  have f6 : Specie.Machines.LayoutJoint.ppAll segs h n (q * h) 6 = if q = 0 then 1 else 0 := by
    rw [Specie.Machines.EnvOf.pp_6]
    by_cases hq0 : q = 0
    · subst hq0; simp; omega
    · have : ¬ q * h < h := by
        have : 1 * h ≤ q * h := Nat.mul_le_mul_right h (by omega)
        omega
      simp [hq0, this]
  rw [fI, fR, fS, f6]
  unfold ovS
  cases ha : (segSpecsOf H b)[q]? with
  | none =>
    have hlen : (segSpecsOf H b).length ≤ q := List.getElem?_eq_none_iff.1 ha
    have hlen2 : b.coinbase.length ≤ (segSpecsOf H b).length := by
      unfold segSpecsOf; simp only [List.length_append, List.length_map]; omega
    have hq0 : ¬ q = 0 := by omega
    have hq1 : ¬ (q = 1 ∧ 2 ≤ b.coinbase.length) := by omega
    simp [hq0, hq1]
  | some a =>
    by_cases hqL : q < b.coinbase.length
    · have o1 := seg_cb_op H b q a ha hqL
      have t0 := seg_cb_txi q a ha hqL
      have : q = 0 ∨ (q = 1 ∧ 2 ≤ b.coinbase.length) := by omega
      rcases this with hq0 | hq1
      · subst hq0; simp [o1, t0]
      · simp [o1, t0, hq1.1, hq1.2]
    · have hge : b.coinbase.length ≤ q := by omega
      have hmem : a ∈ opSpecs H b := List.mem_of_getElem? (by rw [← seg_op_index H b q hge]; exact ha)
      have hq0 : ¬ q = 0 := by omega
      have hq1 : ¬ (q = 1 ∧ 2 ≤ b.coinbase.length) := by omega
      simp only [ha, Option.map_some, hq0, hq1, if_false]
      by_cases ho1 : a.op = 1
      · have := opSpecs_txi a hmem ho1
        simp [ho1, this]
      · by_cases ho4 : a.op = 4
        · simp [ho4]
        · simp [ho1, ho4]

open Specie.Machines.LiveSlots Specie.Machines.RailCells in
/-- The counters at the last row of segment q, given the machine's state after the segments up to it. -/
theorem counts_core (F : RecFacts H b T segs h n s wired pub rest) (q : Nat) (hqs : q < segs) (hqlen : q < (segSpecsOf H b).length)
    (tx : Tx Sig)
    (hst : ((segSpecsOf H b).take (q + 1)).foldl stepL (0, 0, 0) = ((tx.inputs.length : Int), (tx.outputs.length : Int), 0)) :
    Specie.Machines.ColBuilder.c4827 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) = (tx.inputs.length : Int)
      ∧ Specie.Machines.ColBuilder.c4828 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) = (tx.outputs.length : Int) := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hdiv : ∀ j, j * h / h = j := fun j => Nat.mul_div_cancel j (by omega)
  have hseq : ∀ rr, rr < segs * h → frOf (witOf s) wired rr 2954 = dS (segSpecsOf H b) (rr / h) := fun rr _ => d_row F rr
  have hA4827 : ∀ rr, Specie.Machines.ColBuilder.c4827 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) = Specie.Machines.ColBuilder.c4827 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr
      * (1 - (Specie.Machines.LayoutJoint.ppAll segs h n) (rr + 1) 0 * Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1)) + (Specie.Machines.LayoutJoint.ppAll segs h n) (rr + 1) 0 * frOf (witOf s) wired (rr + 1) 2954 := by
    intro rr; rw [rec4827]; ring
  have hacc1 := acc_seg (frOf (witOf s) wired) pub segs h n h2 (Specie.Machines.ColBuilder.c4827 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun rr => frOf (witOf s) wired rr 2954) (dS (segSpecsOf H b)) rfl hA4827 hseq q hqs
  have hrun := accSeq_runL (segSpecsOf H b) q hqlen
  have e1 : accSeq (dS (segSpecsOf H b)) (fun j => frOf (witOf s) wired (j * h) 2954) q = accSeq (dS (segSpecsOf H b)) (dS (segSpecsOf H b)) q :=
    accSeq_congr _ _ _ q (fun j _ => by rw [d_row F, hdiv])
  have hov0 : ovS (segSpecsOf H b) 0 = 0 := by
    unfold ovS
    cases ha0 : (segSpecsOf H b)[0]? with
    | none => simp
    | some a =>
      have ht := seg_cb_txi 0 a ha0 (by have := F.h1; omega)
      simp [ht]
  have hW0 : frOf (witOf s) wired 0 2955 - (Specie.Machines.LayoutJoint.ppAll segs h n) 0 6 - frOf (witOf s) wired 0 4608 - frOf (witOf s) wired 0 4375 = 0 := by
    have := w_row F 0 (by omega)
    rw [Nat.zero_mul] at this
    rw [this]; exact hov0
  have hA4828 : ∀ rr, Specie.Machines.ColBuilder.c4828 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) = Specie.Machines.ColBuilder.c4828 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr
      * (1 - (Specie.Machines.LayoutJoint.ppAll segs h n) (rr + 1) 0 * Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1))
      + (Specie.Machines.LayoutJoint.ppAll segs h n) (rr + 1) 0 * (frOf (witOf s) wired (rr + 1) 2955 - (Specie.Machines.LayoutJoint.ppAll segs h n) (rr + 1) 6 - frOf (witOf s) wired (rr + 1) 4608 - frOf (witOf s) wired (rr + 1) 4375) := fun rr => rec4828 _ _ _ rr
  have hacc2 := acc_seg (frOf (witOf s) wired) pub segs h n h2 (Specie.Machines.ColBuilder.c4828 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
    (fun rr => frOf (witOf s) wired rr 2955 - (Specie.Machines.LayoutJoint.ppAll segs h n) rr 6 - frOf (witOf s) wired rr 4608 - frOf (witOf s) wired rr 4375) (dS (segSpecsOf H b))
    hW0.symm hA4828 hseq q hqs
  have e2 : accSeq (dS (segSpecsOf H b)) (fun j => frOf (witOf s) wired (j * h) 2955 - (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h) 6 - frOf (witOf s) wired (j * h) 4608
      - frOf (witOf s) wired (j * h) 4375) q = accSeq (dS (segSpecsOf H b)) (ovS (segSpecsOf H b)) q :=
    accSeq_congr _ _ _ q (fun j hj => w_row F j (by omega))
  refine ⟨?_, ?_⟩
  · rw [hacc1.1, e1, hrun.1, hst]
  · rw [hacc2.1, e2, hrun.2.1, hst]

open Specie.Machines.LiveSlots Specie.Machines.RailCells in
/-- STXEW = 1 at row r means r is the last row of a last non-tail segment. -/
theorem window_seg (F : RecFacts H b T segs h n s wired pub rest) (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (r : Nat)
    (hr : frOf (witOf s) wired r 2963 = 1) :
    ∃ q, r = q * h + (h - 1) ∧ q < (segSpecsOf H b).length ∧ q < segs ∧ lastNonTail (segSpecsOf H b) q = true := by
  have hh := F.hh
  rw [at_2963] at hr
  have hr' : stxewAt (segSpecsOf H b) h r = 1 := by rw [← hstx]; exact hr
  unfold stxewAt at hr'
  have hcond : r % h = h - 1 ∧ lastNonTail (segSpecsOf H b) (r / h) = true := by
    by_contra hn; simp [hn] at hr'
  obtain ⟨hm, hlnt⟩ := hcond
  obtain ⟨q, hqr⟩ : ∃ q, r = q * h + (h - 1) := ⟨r / h, by have := Nat.div_add_mod r h; rw [hm] at this; rw [Nat.mul_comm]; omega⟩
  have hqd : r / h = q := by rw [hqr, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  rw [hqd] at hlnt
  have hqlen : q < (segSpecsOf H b).length := by
    unfold lastNonTail at hlnt
    cases hq : (segSpecsOf H b)[q]? with
    | none => rw [hq] at hlnt; simp at hlnt
    | some a => exact (List.getElem?_eq_some_iff.1 hq).1
  exact ⟨q, hqr, hqlen, lt_of_lt_of_le hqlen F.hL, hlnt⟩

open Specie.Machines.LiveSlots Specie.Machines.RailCells in
/-- The counters at a transaction's end window are the transaction's counts. -/
theorem counts_at_window (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (r : Nat) (hr : frOf (witOf s) wired r 2963 = 1) :
    ∃ (i : Nat) (tx : Tx Sig), b.txs[i]? = some tx
      ∧ Specie.Machines.ColBuilder.c4827 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.length : Int)
      ∧ Specie.Machines.ColBuilder.c4828 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.outputs.length : Int) := by
  obtain ⟨q, hqr, hqlen, hqs, hlnt⟩ := window_seg F hstx r hr
  obtain ⟨i, tx, htx, hst, -⟩ := lnt_state H b hsh q hlnt
  have := counts_core F q hqs hqlen tx hst
  exact ⟨i, tx, htx, by rw [hqr]; exact this.1, by rw [hqr]; exact this.2⟩

end Specie.Block.TxCountsRows
