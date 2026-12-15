import Specie.Block.ConsRows
import Specie.Block.TxLatch
import Specie.Block.FeeCeilAlg

/-!
Window-row facts for the fee-ceiling gates, tied back to the transaction.
The ceiling latches c3960 / c3961 are the transaction's feeMax limbs (the head latch, applied at
the transaction the sums and the fee come from). The fee and security-fee limbs are those of
ConsRows, and ValidTx.fee_ceiling states fee + sec <= feeMax, which discharges the gate
hypotheses of FeeCeilAlg on the constructed trace.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.FeeCeilRows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.ConsRows Specie.Block.TxLatch

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem fee_ceil_sat (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hp : opPreds (otOf (segSpecsOf H b) h) s)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (htxA : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (ht : Int) (hht : 0 ≤ ht) (hpub : pub 118 = ht % 65536 ∧ pub 119 = ht / 65536)
    (bf : Int) (hbf0 : 0 ≤ bf) (hbf1 : bf ≤ 4294967295) (hpb : pub 90 = bf % 65536 ∧ pub 91 = bf / 65536)
    (hfeeTx : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      bf * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527 < 4294967296)
    (hfm : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295)
    (hceil : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      bf * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527
        + (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight ht / 10000 ≤ tx.feeMax) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.FeeCeilFull.ogc14, Specie.Extracted.FeeCeilFull.oid_fsum_hi, Specie.Extracted.FeeCeilFull.ogc13,
       Specie.Extracted.FeeCeilFull.ogc9, Specie.Extracted.FeeCeilFull.oid_fsum_lo] := by
  refine Specie.Block.FeeCeilAlg.fee_ceil_alg _ _ _ (Specie.Block.SecSat.at2963 F hstx) ?_
  intro r hr
  obtain ⟨i, tx, htx, e538, e539, e540, e541, en, em, f4378, f4380, el0, el1, q, hqr, hqs, hqlen, hdec⟩ := window_facts F hsh hstx hp hS2 hS3 r hr
  obtain ⟨hI, hO, hL⟩ := htxA i tx htx
  have hb := hbound tx (List.mem_of_getElem? htx)
  have bIlo := sum_bound (fun x : Input Sig => x.coin.amount % 65536) 65535 (by norm_num) tx.inputs (fun x _ => ⟨Int.emod_nonneg _ (by norm_num), by (try dsimp only); omega⟩)
  have bIhi := sum_bound (fun x : Input Sig => x.coin.amount / 65536) 65535 (by norm_num) tx.inputs (fun x hx => by have := hI x hx; (try dsimp only); constructor <;> omega)
  have bOlo := sum_bound (fun x : Output => x.coin.amount % 65536) 65535 (by norm_num) tx.outputs (fun x _ => ⟨Int.emod_nonneg _ (by norm_num), by (try dsimp only); omega⟩)
  have bOhi := sum_bound (fun x : Output => x.coin.amount / 65536) 65535 (by norm_num) tx.outputs (fun x hx => by have := hO x hx; (try dsimp only); constructor <;> omega)
  have bIamt := sum_bound (fun x : Input Sig => x.coin.amount) 4294967295 (by norm_num) tx.inputs hI
  have lsI : (tx.inputs.map (fun x => x.coin.amount % 65536)).sum + 65536 * (tx.inputs.map (fun x => x.coin.amount / 65536)).sum
      = (tx.inputs.map (fun x => x.coin.amount)).sum := by
    simpa [List.map_map, Function.comp_def] using limbs_sum (tx.inputs.map (fun x => x.coin.amount))
  have lsO : (tx.outputs.map (fun x => x.coin.amount % 65536)).sum + 65536 * (tx.outputs.map (fun x => x.coin.amount / 65536)).sum
      = (tx.outputs.map (fun x => x.coin.amount)).sum := by
    simpa [List.map_map, Function.comp_def] using limbs_sum (tx.outputs.map (fun x => x.coin.amount))
  have hbfp : pub 90 + 65536 * pub 91 = bf := by omega
  have hS : Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r + 65536 * Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.map (fun x => x.coin.amount)).sum := by
    rw [e538, e539]; exact lsI
  have hera := Specie.Block.EraBps.era_bps_val (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ht hht (by omega) r
  have hv0 : 0 ≤ 19 + 156 * (if tx.kind.version = 2 then (1 : Int) else 0) + 200 * (if tx.kind.version = 3 then (1 : Int) else 0)
      + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int) := by split_ifs <;> omega
  have hfeel := fee_limbs_eq (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r hr
    (by rw [en, em, f4378, f4380, hbfp]; exact Int.ediv_nonneg (mul_nonneg hbf0 hv0) (by norm_num))
    (by rw [en, em, f4378, f4380, hbfp]; exact hfeeTx i tx htx)
  rw [en, em, f4378, f4380, hbfp] at hfeel
  have hsecl := sec_limbs_eq (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r hr
    (by
      rw [hera.2, hS]
      rcases Specie.Machines.SecFee.rate_cases ht with h4 | h4 | h4 | h4 | h4 | h4 <;> rw [h4] <;> omega)
    (by
      rw [hera.2, hS]
      rcases Specie.Machines.SecFee.rate_cases ht with h4 | h4 | h4 | h4 | h4 | h4 <;> rw [h4] <;> omega)
  rw [hera.2, hS, Int.mul_comm (Specie.Machines.SecFee.bpsAtHeight ht) _] at hsecl
  have bf1 : Specie.Machines.ColBuilder.c2658 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c2658 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c2658, hr, one_mul]; constructor <;> omega
  have bf2 : Specie.Machines.ColBuilder.c2659 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c2659 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c2659, hr, one_mul]; constructor <;> omega
  have bs1 : Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c5864, hr, one_mul]; constructor <;> omega
  have bs2 : Specie.Machines.ColBuilder.c5865 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c5865 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c5865, hr, one_mul]; constructor <;> omega
  have hA3960 : ∀ rr, Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) = Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr * (1 - Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1))
      + Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) * frOf (witOf s) wired (rr + 1) (2971 + 2) := fun rr => by
    simp only [Specie.Machines.ColBuilder.c3960, Nat.reduceAdd]; ring
  have hA3961 : ∀ rr, Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) = Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr * (1 - Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1))
      + Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) * frOf (witOf s) wired (rr + 1) (2971 + 3) := fun rr => by
    simp only [Specie.Machines.ColBuilder.c3961, Nat.reduceAdd]; ring
  have hz : ∀ k, k < 6 → frOf (witOf s) wired 0 (2971 + k) = 0 := fun k hk => by
    rw [frOf_w0f _ _ _ _ hk]
    show s.dW0F 0 k = 0
    rw [hw0]; simp [w0fOf]
  have hA30 : Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 = 0 := hz 2 (by norm_num)
  have hA31 : Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 = 0 := hz 3 (by norm_num)
  have l2 := latch_core F hsh hw0 2 (by norm_num) (Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) hA30 hA3960 q hqs hqlen i tx htx hdec
  have l3 := latch_core F hsh hw0 3 (by norm_num) (Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) hA31 hA3961 q hqs hqlen i tx htx hdec
  rw [← hqr] at l2 l3
  have hfmb := hfm i tx htx
  have hc := hceil i tx htx
  have hl2 : Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = tx.feeMax % 65536 := by rw [l2]; simp [w0Lane, lo16]
  have hl3 : Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = tx.feeMax / 65536 := by rw [l3]; simp [w0Lane, hi16]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨bf1.1, bf1.2⟩, ⟨bf2.1, bf2.2⟩, ⟨bs1.1, bs1.2⟩, ⟨bs2.1, bs2.2⟩, ?_⟩
  omega

end Specie.Block.FeeCeilRows
