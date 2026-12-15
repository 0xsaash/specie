import Specie.Block.AcbRows4
import Specie.Block.DerivRest

/-!
Payload-length weld on the constructed trace: the last-row gate (extracted as SloSeg.ogc44) holds.
On the last trace row, the length accumulator c5025 (each transaction's virtual size, added at the
end of its window) plus the release counter c5388, plus the constant header and coinbase bytes,
equals the public payload length. The file shows the accumulator sums to the total transaction vsize
once the segments end, and that no transaction window or release is open past that point.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.PayloadRows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.AcbRows1 Specie.Block.AcbRows3 Specie.Block.AcbRows4 Specie.Block.DerivRest.Structural

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The virtual size of a transaction as a function of its version and its input and output counts. -/
def vsz (tx : Tx Sig) : Int :=
  19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
    + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)

/-- An accumulator adding at each segment's last row holds the whole sum from the segments' end on. -/
theorem acc_final (segs h n : Nat) (hh : 2 ≤ h) (hs : 1 ≤ segs) (A Vrow : Nat → Int) (hA0 : A 0 = 0)
    (hA : ∀ r, A (r + 1) = (Specie.Machines.LayoutJoint.ppAll segs h n) r 3 * (A r + Vrow r) + (1 - (Specie.Machines.LayoutJoint.ppAll segs h n) r 3) * A r)
    (k : Nat) (hk : segs * h ≤ k) :
    A k = A ((segs - 1) * h + (h - 1)) + Vrow ((segs - 1) * h + (h - 1)) := by
  have hx : segs * h = ((segs - 1) * h + (h - 1)) + 1 := by
    obtain ⟨q, rfl⟩ : ∃ q, segs = q + 1 := ⟨segs - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; omega
  have hend : A (segs * h) = A ((segs - 1) * h + (h - 1)) + Vrow ((segs - 1) * h + (h - 1)) := by
    rw [hx, hA, Specie.Block.TxCounts.pp3_last segs h n hh (segs - 1) (by omega)]; ring
  have pad : ∀ k, segs * h ≤ k → A k = A (segs * h) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [hA, ih, Specie.Machines.EnvOf.pp_3, if_neg (by omega)]; ring
  rw [pad k hk, hend]

/-- From the end of the segments on, no transaction window and no release is open. -/
theorem past_end (F : RecFacts H b T segs h n s wired pub rest) (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (k : Nat) (hk : segs * h ≤ k) :
    (frOf (witOf s) wired) k 2963 = 0 ∧ (frOf (witOf s) wired) k 4375 = 0 := by
  have hh := F.hh
  constructor
  · by_contra hc
    have := stxew_pp3 F hstx k hc
    rw [Specie.Machines.EnvOf.pp_3, if_neg (fun hc' => absurd hc'.1 (by omega))] at this
    omega
  · obtain ⟨-, -, -, -, -, hR, -⟩ := F.hp
    have hq : segs ≤ k / h := (Nat.le_div_iff_mul_le (by omega)).2 hk
    have hn : (segSpecsOf H b)[k / h]? = none := List.getElem?_eq_none (by have := F.hL; omega)
    show (if s.pSRELW k then (1 : Int) else 0) = 0
    rw [hR]
    simp [otOf, hn]

/-- The per-row length contribution of a transaction window. -/
def Vr (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) : Int :=
  fr r 2963 * (19 + 156 * fr r 4378 + 200 * fr r 4380 + 7300 * Specie.Machines.ColBuilder.c4827 fr pp pub r + 104 * Specie.Machines.ColBuilder.c4828 fr pp pub r)

/-- The length accumulator at the end of the segments equals the sum of transaction vsizes. -/
theorem vsacc_total (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs) (k : Nat) (hk : segs * h ≤ k) :
    Specie.Machines.ColBuilder.c5025 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub k = (b.txs.map vsz).sum := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hA : ∀ r, Specie.Machines.ColBuilder.c5025 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1) = (Specie.Machines.LayoutJoint.ppAll segs h n) r 3 * (Specie.Machines.ColBuilder.c5025 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r + Vr (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
      + (1 - (Specie.Machines.LayoutJoint.ppAll segs h n) r 3) * Specie.Machines.ColBuilder.c5025 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun r => by
    simp only [Specie.Machines.ColBuilder.c5025, Vr]; ring
  rw [acc_final segs h n h2 (by omega) (Specie.Machines.ColBuilder.c5025 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (Vr (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) rfl hA k hk]
  have hlo := acc_last segs h n h2 (Specie.Machines.ColBuilder.c5025 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (Vr (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun q => Vr (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1))) rfl hA
    (fun q _ => rfl) (segs - 1) (by omega)
  rw [hlo, show segs - 1 + 1 = segs by omega]
  let Phi : Nat → Int := fun i => match b.txs[i]? with
    | some tx => vsz tx
    | none => 0
  have hws := window_sum (H := H) hsh (fun q => Vr (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1))) Phi
    (fun q hq => by
      have hf := stxew_row (H := H) (b := b) (wired := wired) hstx h2 q
      simp only [Vr]
      rw [hf, hq]; simp)
    (fun i tx htx => by
      obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
      obtain ⟨Tl, R, hss, hblk, hTl, hR⟩ := ss_decomp (H := H) i tx htx
      have hlen : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [hblk]; simp
      have hqt : startOf H b i + tx.inputs.length + tx.outputs.length - 1 = startOf H b i + (tx.inputs.length + tx.outputs.length - 1) := by omega
      have hlnt := (block_lnt (H := H) i tx htx (tx.inputs.length + tx.outputs.length - 1) (by omega)).2 (by omega)
      have hfr := stxew_row (H := H) (b := b) (wired := wired) hstx h2 (startOf H b i + tx.inputs.length + tx.outputs.length - 1)
      rw [hqt, if_pos hlnt] at hfr
      rw [hqt]
      obtain ⟨i', tx', q', a, htx', hqr, hqs, hqlen, hq1, hlockf, ⟨sp, hsp, hop, htxi⟩, c1, c2, s1, s2, s3, s4, hdecw⟩ :=
        sums_at_window F hsh hstx _ hfr
      have hq'q : q' = startOf H b i + (tx.inputs.length + tx.outputs.length - 1) := by
        have : q' * h = (startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) * h := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      obtain ⟨x, hx, hxt⟩ := txi_in_block (H := H) i tx htx (tx.inputs.length + tx.outputs.length - 1) (by omega)
      rw [← hq'q] at hx
      have hxsp : x = sp := Option.some.inj (hx.symm.trans hsp)
      have hii : i' = i := by subst hxsp; omega
      subst hii
      have htt : tx' = tx := Option.some.inj (htx'.symm.trans htx)
      subst htt
      rw [← hq'q] at hfr c1 c2
      have hrq : (q' * h + (h - 1)) / h = q' := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
      have hver : txVersionOf (segSpecsOf H b) h b (q' * h + (h - 1)) = some tx'.kind.version := by
        unfold txVersionOf
        rw [hrq, hsp]
        simp only [htxi, hop]
        rw [if_pos (by omega)]
        simp [htx']
      have f4378 : (frOf (witOf s) wired) (q' * h + (h - 1)) 4378 = (if tx'.kind.version = 2 then 1 else 0) := by
        show (witOf s).SLKTX _ = _
        show (if s.pSLKTX _ then (1 : Int) else 0) = _
        rw [hS2]; simp [hver]
      have f4380 : (frOf (witOf s) wired) (q' * h + (h - 1)) 4380 = (if tx'.kind.version = 3 then 1 else 0) := by
        show (if s.pSRGTX _ then (1 : Int) else 0) = _
        rw [hS3]; simp [hver]
      simp only [Vr, Phi, htx, vsz]
      rw [← hq'q]
      rw [hfr, f4378, f4380, c1, c2]; ring)
    segs hseg
  rw [hws]
  exact runSum_list vsz Phi b.txs 0
    (fun t ht' => by
      obtain ⟨x, hx⟩ : ∃ x, b.txs[t]? = some x := ⟨b.txs[t], List.getElem?_eq_getElem ht'⟩
      exact ⟨x, hx, by simp only [Phi, Nat.zero_add, hx]⟩)

/-- Given the payload length in the public input, the payload-length weld gate holds on every row. -/
theorem sat_payload (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hseg2 : 2 ≤ segs)
    (hpay : pub 158 = 13 + (1 + pub 144) * 56 + (b.txs.map vsz).sum + 152 * (b.releases.length : Int))
    (T' : Nat) (hT : segs * h < T') :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.AccumulatorRanges.g_payload_weld := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.SloSeg.ogc44 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.SloSeg.ogc44, mc_tr, mp_tr]
  show Specie.Trace.last T' r * (((Specie.Machines.ColBuilder.col 5025 _ _ _ r + Specie.Machines.ColBuilder.col 2963 _ _ _ r * (((((19 : Int) + Specie.Machines.ColBuilder.col 4378 _ _ _ r * 156) + Specie.Machines.ColBuilder.col 4380 _ _ _ r * 200) + Specie.Machines.ColBuilder.col 4827 _ _ _ r * 7300) + Specie.Machines.ColBuilder.col 4828 _ _ _ r * 104)) + (13 + (1 + pub 144) * 56)) + (Specie.Machines.ColBuilder.col 5388 _ _ _ r + Specie.Machines.ColBuilder.col 4375 _ _ _ r) * 152 - pub 158) = 0
  unfold Specie.Trace.last
  by_cases hl : r + 1 = T'
  · rw [if_pos hl]
    have hk : segs * h ≤ r := by omega
    obtain ⟨p1, p2⟩ := past_end F hstx r hk
    rw [col_unb _ _ _ _ 2963 (by omega) (by decide +kernel), col_unb _ _ _ _ 4375 (by omega) (by decide +kernel), p1, p2,
      Specie.Machines.ColBuilder.col_5025, Specie.Machines.ColBuilder.col_5388, vsacc_total F hsh hstx hS2 hS3 F.hL hseg2 r hk, hpay]
    have hrel := Specie.Block.AcbRows2.release_total F F.hp F.hL hseg2 (Specie.Machines.ColBuilder.c5388 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) rfl (fun r => rfl)
    have hfin := acc_final segs h n h2 (by omega) (Specie.Machines.ColBuilder.c5388 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun rr => (frOf (witOf s) wired) rr 4375) rfl (fun r => rfl) r hk
    rw [hfin, hrel]; ring
  · rw [if_neg hl]; ring

end Specie.Block.PayloadRows
