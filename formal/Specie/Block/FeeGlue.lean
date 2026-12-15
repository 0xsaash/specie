import Specie.Block.TxCountsRows
import Specie.Machines.GateLedger
import Specie.Block.FeeSat
import Specie.Block.SecSat

/-!
Fee-derivation inputs at a transaction's end window. The input and output counts and the
two version flags (SLKTX / SRGTX) are the transaction's own, so the AIR's vsize
(19 + 156 * slktx + 200 * srgtx + 7300 * n_in + 104 * n_out) equals Prim.vsize of the
transaction's kind and counts. This file glues those facts to the FeeDeriv gate lemmas.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.FeeGlue

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem flags_at_window (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (r : Nat) (hr : frOf (witOf s) wired r 2963 = 1) :
    ∃ (i : Nat) (tx : Tx Sig), b.txs[i]? = some tx
      ∧ Specie.Machines.ColBuilder.c4827 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.length : Int)
      ∧ Specie.Machines.ColBuilder.c4828 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.outputs.length : Int)
      ∧ frOf (witOf s) wired r 4378 = (if tx.kind.version = 2 then 1 else 0)
      ∧ frOf (witOf s) wired r 4380 = (if tx.kind.version = 3 then 1 else 0) := by
  have hh := F.hh
  obtain ⟨q, hqr, hqlen, hqs, hlnt⟩ := window_seg F hstx r hr
  obtain ⟨i, tx, htx, hst, hdec⟩ := lnt_state H b hsh q hlnt
  have hcnt := counts_core F q hqs hqlen tx hst
  have ho := (hsh tx (List.mem_of_getElem? htx)).2
  obtain ⟨a, ha, htxi, hop⟩ : ∃ a : OpSpec, (segSpecsOf H b)[q]? = some a ∧ a.txi = i + 1 ∧ a.op = 1 := by
    have hlen0 : ((segSpecsOf H b).take (q + 1)).length = q + 1 := by rw [List.length_take]; omega
    have e1 : ((segSpecsOf H b).take (q + 1)).getLast? = (segSpecsOf H b)[q]? := by
      rw [List.getLast?_eq_getElem?, hlen0, List.getElem?_take]; simp
    rw [← e1, hdec]
    cases hl : tx.outputs.getLast? with
    | none => simp at hl; simp [hl] at ho
    | some o =>
      refine ⟨⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩, ?_, rfl, rfl⟩
      simp [List.getLast?_append, List.getLast?_map, hl]
  have hrq : r / h = q := by rw [hqr, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have hver : txVersionOf (segSpecsOf H b) h b r = some tx.kind.version := by
    unfold txVersionOf
    rw [hrq, ha]
    simp only [htxi, hop]
    rw [if_pos (by omega)]
    simp [htx]
  refine ⟨i, tx, htx, ?_, ?_, ?_, ?_⟩
  · rw [hqr]; exact hcnt.1
  · rw [hqr]; exact hcnt.2
  · have e : frOf (witOf s) wired r 4378 = if s.pSLKTX r then 1 else 0 := by
      show (witOf s).SLKTX r = _; rfl
    rw [e, hS2]
    simp [hver]
  · have e : frOf (witOf s) wired r 4380 = if s.pSRGTX r then 1 else 0 := rfl
    rw [e, hS3]
    simp [hver]

/-- The seven FeeDeriv gates (ogc0 to ogc6) hold on the constructed trace, given fee < 2^32. -/
theorem fee_sat (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (bf : Int) (hbf0 : 0 ≤ bf) (hbf1 : bf ≤ 4294967295) (hpub : pub 90 = bf % 65536 ∧ pub 91 = bf / 65536)
    (hfeeTx : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      bf * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527 < 4294967296) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.FeeDeriv.ogc0, Specie.Extracted.FeeDeriv.ogc1, Specie.Extracted.FeeDeriv.ogc2, Specie.Extracted.FeeDeriv.ogc3,
       Specie.Extracted.FeeDeriv.ogc4, Specie.Extracted.FeeDeriv.ogc5, Specie.Extracted.FeeDeriv.ogc6] := by
  refine Specie.Block.FeeSat.fee_gates_sat _ _ _ (Specie.Block.SecSat.at2963 F hstx) ?_ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  intro r hr
  obtain ⟨i, tx, htx, e1, e2, e3, e4⟩ := flags_at_window F hsh hstx hS2 hS3 r hr
  have hb := hbound tx (List.mem_of_getElem? htx)
  have hf := hfeeTx i tx htx
  rw [e1, e2, e3, e4]
  have hpb : pub 90 + 65536 * pub 91 = bf := by omega
  rw [hpb]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_, hf⟩
  · split_ifs <;> simp
  · split_ifs <;> simp

end Specie.Block.FeeGlue
