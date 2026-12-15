
import Specie.Block.AcbRows4
import Specie.Block.BridgeWeldRows
import Specie.Machines.DerivedRanges
import Specie.Block.ExpirySat
import Specie.Block.FeeCeilAlg
import Specie.Block.FeeCeilRows
import Specie.Block.FloorRows
import Specie.Machines.LiveSlots
import Specie.Block.TxExact
import Specie.Machines.Lemmas

/-!
Proves the structural gates of `DerivGatesRest` on the block's constructed trace.

Six sections, each a family of gates shown to vanish mod p on the trace built from a block:
`Structural` (path-bit booleanity, SLKTX/SRGTX exclusion, INS-implied-by-flag, tx-end gates),
`BitRecon` (ten 16-bit reconstruction gates `value = sum bit_k 2^k`, abstractly),
`BitReconTrace` (the same gates on the trace, from the transaction's value ranges),
`BorrowPins` (high-bit pins on the limb-sum borrow at a tx-end window),
`StxeSet` (the tx-end window equals the ordinary-output indicator on a segment's last row),
`FirstDeleteCount` (the number of first-delete segments equals the number of transactions).
-/



set_option maxHeartbeats 4000000

namespace Specie.Block.DerivRest.Structural

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.DigestSpend Specie.Block.TxCounts Specie.Block.TxExact Specie.Machines.Lemmas

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- A gate holds mod p on a trace if it vanishes over the integers on every row. -/
theorem sat_rows (t : Specie.Trace.Trace) (g : Specie.Trace.Gate)
    (h : ∀ r, r < t.T → g (t.main r) (t.main (Specie.Trace.nextRow t.T r)) (t.pp r) (t.pp (Specie.Trace.nextRow t.T r)) t.pub_
      (Specie.Trace.first r) (Specie.Trace.last t.T r) (Specie.Trace.trans t.T r) = 0) : Specie.Lift.SatModP t g :=
  fun r hr => by rw [h r hr]; rfl

theorem col_unb (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r c : Nat) (hc : c < 6203)
    (h : c ∉ Specie.Machines.HbOf.builtCols) : Specie.Machines.ColBuilder.col c fr pp pub r = fr r c := Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ hc h

theorem mc_tr (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r c : Nat) :
    (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = Specie.Machines.ColBuilder.col c fr pp pub r := rfl

theorem mp_tr (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pp r = pp r := rfl

theorem bit514 (r : Nat) : (frOf (witOf s) wired) r 514 = 0 ∨ (frOf (witOf s) wired) r 514 = 1 := by
  rw [Specie.Machines.WitnessOf.at_514]
  show (if s.pBIT r then (1 : Int) else 0) = 0 ∨ (if s.pBIT r then (1 : Int) else 0) = 1
  by_cases hb : s.pBIT r <;> simp [hb]

/-- The path-bit booleanity gate holds on the constructed trace. -/
theorem sat_bit (T : Nat) : Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_bit := by
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.PathBit.ogc0 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.PathBit.ogc0, mc_tr, mp_tr]
  rw [col_unb _ _ _ _ 514 (by omega) (by decide +kernel)]
  rcases bit514 (s := s) (wired := wired) r with h0 | h0 <;> rw [h0] <;> ring

theorem ot_cb (hL : 1 ≤ b.coinbase.length) (r j : Nat) (hj : j < b.coinbase.length) (hr : r / h = j) :
    otOf (segSpecsOf H b) h r = some 1 := by
  have hlen : j < (segSpecsOf H b).length := by
    unfold segSpecsOf; simp only [List.length_append, List.length_map]; omega
  have ha : (segSpecsOf H b)[j]? = some (segSpecsOf H b)[j] := List.getElem?_eq_getElem hlen
  have := Specie.Machines.LiveSlots.seg_cb_op H b j _ ha hj
  simp [otOf, hr, ha, this]

/-- The INS flag is 1 on every row whose op is an insert or a release. -/
theorem ins_one (F : RecFacts H b T segs h n s wired pub rest) (r : Nat)
    (hop : otOf (segSpecsOf H b) h r = some 1 ∨ otOf (segSpecsOf H b) h r = some 4) : (frOf (witOf s) wired) r 2955 = 1 := by
  obtain ⟨-, hI, -⟩ := F.hp
  rw [Specie.Machines.WitnessOf.at_2955]
  show (if s.pINS r then (1 : Int) else 0) = 1
  rw [hI]; simp [hop]

/-- The SLKTX / SRGTX exclusion gate holds on the constructed trace. -/
theorem sat_excl (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3)) (T : Nat) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_excl := by
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.SloSeg.ogc81 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.SloSeg.ogc81, mc_tr, mp_tr]
  rw [col_unb _ _ _ _ 4378 (by omega) (by decide +kernel), col_unb _ _ _ _ 4380 (by omega) (by decide +kernel),
    Specie.Machines.WitnessOf.at_4378, Specie.Machines.WitnessOf.at_4380]
  show (if s.pSLKTX r then (1 : Int) else 0) * (if s.pSRGTX r then (1 : Int) else 0) = 0
  rw [hS2, hS3]
  cases hv : txVersionOf (segSpecsOf H b) h b r <;> simp [hv]
  rename_i v
  by_cases h2 : v = 2 <;> by_cases h3 : v = 3 <;> simp [h2, h3]

/-- The coinbase-implies-INS gate holds on the constructed trace. -/
theorem sat_cb_ins (F : RecFacts H b T segs h n s wired pub rest) (T' : Nat) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_cb_ins := by
  have hh := F.hh
  have h1 := F.h1
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.OpSelectors.ogc16 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.OpSelectors.ogc16, mc_tr, mp_tr]
  rw [col_unb _ _ _ _ 2955 (by omega) (by decide +kernel), Specie.Machines.EnvOf.pp_6]
  by_cases hr : r < h
  · have := ins_one F r (Or.inl (ot_cb F.h1 r 0 (by omega) (Nat.div_eq_of_lt hr)))
    rw [if_pos hr, this]; ring
  · rw [if_neg hr]; ring

/-- The second-coinbase-implies-INS gate holds on the constructed trace. -/
theorem sat_scb2_ins (F : RecFacts H b T segs h n s wired pub rest) (T' : Nat) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_scb2_ins := by
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.OpSelectors.ogc15 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.OpSelectors.ogc15, mc_tr, mp_tr]
  rw [col_unb _ _ _ _ 4608 (by omega) (by decide +kernel), col_unb _ _ _ _ 2955 (by omega) (by decide +kernel),
    Specie.Machines.CommitAtWitness.frOf_flag08]
  show (if s.pSCB2 r then (1 : Int) else 0) * (1 - (frOf (witOf s) wired) r 2955) = 0
  rw [F.hscb]
  by_cases hc : r / h = 1 ∧ 2 ≤ b.coinbase.length
  · have := ins_one F r (Or.inl (ot_cb F.h1 r 1 (by have := F.h1; omega) hc.1))
    simp [hc, this]
  · simp [hc]

/-- The release-implies-INS gate holds on the constructed trace. -/
theorem sat_rel_ins (F : RecFacts H b T segs h n s wired pub rest) (T' : Nat) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_rel_ins := by
  obtain ⟨-, -, -, -, -, hR, -⟩ := F.hp
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.OpSelectors.ogc11 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.OpSelectors.ogc11, mc_tr, mp_tr]
  rw [col_unb _ _ _ _ 4375 (by omega) (by decide +kernel), col_unb _ _ _ _ 2955 (by omega) (by decide +kernel), Specie.Machines.WitnessOf.at_4375]
  show (if s.pSRELW r then (1 : Int) else 0) * (1 - (frOf (witOf s) wired) r 2955) = 0
  rw [hR]
  by_cases h4 : otOf (segSpecsOf H b) h r = some 4
  · have := ins_one F r (Or.inr h4)
    simp [h4, this]
  · simp [h4]

theorem stxew_cases (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (r : Nat) : (frOf (witOf s) wired) r 2963 = 0 ∨ (frOf (witOf s) wired) r 2963 = 1 := by
  rw [Specie.Machines.WitnessOf.at_2963]
  show s.dSTXEW r = 0 ∨ s.dSTXEW r = 1
  rw [hstx]; unfold stxewAt; split_ifs <;> simp

/-- A tx-end window sits on the last row of a real segment (`pp 3 = 1`). -/
theorem stxew_pp3 (F : RecFacts H b T segs h n s wired pub rest) (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (r : Nat)
    (hr : (frOf (witOf s) wired) r 2963 ≠ 0) : (Specie.Machines.LayoutJoint.ppAll segs h n) r 3 = 1 := by
  have hh := F.hh
  have hL := F.hL
  rw [Specie.Machines.WitnessOf.at_2963] at hr
  change s.dSTXEW r ≠ 0 at hr
  rw [hstx] at hr
  unfold stxewAt at hr
  split_ifs at hr with hc
  · obtain ⟨hm, hl⟩ := hc
    have hlt : r / h < (segSpecsOf H b).length := by
      unfold lastNonTail at hl
      cases ha : (segSpecsOf H b)[r / h]? with
      | none => rw [ha] at hl; simp at hl
      | some x => exact (List.getElem?_eq_some_iff.1 ha).1
    rw [Specie.Machines.EnvOf.pp_3, if_pos]
    refine ⟨?_, hm⟩
    have : r / h < segs := by omega
    have := Nat.div_lt_iff_lt_mul (show 0 < h by omega) |>.1 this
    exact this
  · exact absurd rfl hr

/-- The `n_in` zero gate holds on the constructed trace. -/
theorem sat_nin0 (T' : Nat) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_nin0 := by
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.OpSelectors.ogc18 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.OpSelectors.ogc18, mc_tr, mp_tr]
  rw [Specie.Machines.EnvOf.pp_7, col4827, col_unb _ _ _ _ 2954 (by omega) (by decide +kernel)]
  by_cases h0 : r = 0
  · subst h0
    simp only [Specie.Machines.ColBuilder.c4827]; ring
  · rw [if_neg h0]; ring

/-- The tx-end-off gate holds on the constructed trace. -/
theorem sat_stxe_off (F : RecFacts H b T segs h n s wired pub rest) (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (T' : Nat) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_stxe_off := by
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.LastRowStxe.ogc27 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.LastRowStxe.ogc27, mc_tr, mp_tr]
  rw [col_unb _ _ _ _ 2963 (by omega) (by decide +kernel)]
  by_cases h0 : (frOf (witOf s) wired) r 2963 = 0
  · rw [h0]; ring
  · rw [stxew_pp3 F hstx r h0]; ring

/-- The tx-end-last gate holds on the constructed trace. -/
theorem sat_stxe_last (F : RecFacts H b T segs h n s wired pub rest) (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (T' : Nat) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_stxe_last := by
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.LastRowStxe.ogc14 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.LastRowStxe.ogc14, mc_tr, mp_tr]
  rw [col_unb _ _ _ _ 2963 (by omega) (by decide +kernel)]
  by_cases h0 : (frOf (witOf s) wired) r 2963 = 0
  · rw [h0]; ring
  · rw [stxew_pp3 F hstx r h0]; ring

/-- The tail of a lock transaction follows its tx-end window. -/
theorem sat_slktx_next (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hLk : s.pSLOCKW = fun r => decide (otOf (segSpecsOf H b) h r = some 3)) (hT : segs * h < T) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_slktx_next := by
  have hh := F.hh
  refine sat_rows _ _ (fun r hr => ?_)
  show Specie.Extracted.LastRowStxe.ogc40 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.LastRowStxe.ogc40, mc_tr, mp_tr]
  rw [col_unb _ _ _ _ 2963 (by omega) (by decide +kernel), col_unb _ _ _ _ 4378 (by omega) (by decide +kernel),
    col_unb _ _ _ _ 4374 (by omega) (by decide +kernel)]
  rcases stxew_cases hstx r with h0 | h1
  · rw [h0]; ring
  · obtain ⟨i, tx, q, a, htx, hqr, hqs, hqlen, hq1, hlockf, ⟨sp, hsp, hop, htxi⟩, -⟩ := sums_at_window F hsh hstx r h1
    have hrq : r / h = q := by
      rw [hqr, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have hver : txVersionOf (segSpecsOf H b) h b r = some tx.kind.version := by
      unfold txVersionOf
      rw [hrq, hsp]
      simp only [htxi, hop]
      rw [if_pos (by omega)]
      simp [htx]
    have f4378 : (frOf (witOf s) wired) r 4378 = if tx.kind.version = 2 then 1 else 0 := by
      rw [Specie.Machines.WitnessOf.at_4378]
      show (if s.pSLKTX r then (1 : Int) else 0) = _
      rw [hS2]; simp [hver]
    by_cases hv : tx.kind.version = 2
    · cases hk : tx.kind with
      | spend => simp [hk, Kind.version] at hv
      | register cid p => simp [hk, Kind.version] at hv
      | lock a' o mc =>
        obtain ⟨hnext, -⟩ := hlockf a' o mc hk
        have e : r + 1 = (q + 1) * h := by
          rw [hqr, Nat.succ_mul, Nat.add_assoc, Nat.sub_add_cancel (by omega)]
        have hd : (r + 1) / h = q + 1 := by rw [e]; exact Nat.mul_div_cancel _ (by omega)
        have hlt : r + 1 < T := by
          have : q + 1 ≤ segs := by omega
          have := Nat.mul_le_mul_right h this
          omega
        have hnr : Specie.Trace.nextRow (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).T r = r + 1 := Nat.mod_eq_of_lt hlt
        have f4374 : (frOf (witOf s) wired) (r + 1) 4374 = 1 := by
          rw [Specie.Machines.WitnessOf.at_4374]
          show (if s.pSLOCKW (r + 1) then (1 : Int) else 0) = 1
          rw [hLk]; simp [otOf, hd, hnext]
        rw [hnr, f4378, f4374, if_pos hv]; ring
    · rw [f4378, if_neg hv]; ring

end Specie.Block.DerivRest.Structural



set_option maxHeartbeats 8000000

namespace Specie.Block.DerivRest.BitRecon

open Specie.Machines.ColBuilder (col)

theorem recon16 (f X x b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Int) (hf : f = 0 ∨ f = 1)
    (hx : f = 1 → X = x ∧ 0 ≤ x ∧ x < 65536)
    (e0 : b0 = f * (x / 1 % 2)) (e1 : b1 = f * (x / 2 % 2)) (e2 : b2 = f * (x / 4 % 2)) (e3 : b3 = f * (x / 8 % 2))
    (e4 : b4 = f * (x / 16 % 2)) (e5 : b5 = f * (x / 32 % 2)) (e6 : b6 = f * (x / 64 % 2)) (e7 : b7 = f * (x / 128 % 2))
    (e8 : b8 = f * (x / 256 % 2)) (e9 : b9 = f * (x / 512 % 2)) (e10 : b10 = f * (x / 1024 % 2)) (e11 : b11 = f * (x / 2048 % 2))
    (e12 : b12 = f * (x / 4096 % 2)) (e13 : b13 = f * (x / 8192 % 2)) (e14 : b14 = f * (x / 16384 % 2)) (e15 : b15 = f * (x / 32768 % 2)) :
    f * (0 + b0 * 1 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128 + b8 * 256 + b9 * 512 + b10 * 1024
      + b11 * 2048 + b12 * 4096 + b13 * 8192 + b14 * 16384 + b15 * 32768 - X) = 0 := by
  rcases hf with rfl | rfl
  · ring
  · obtain ⟨hX, h0, h1⟩ := hx rfl
    subst hX e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    have := Specie.Block.FeeCeilAlg.bits16 X h0 h1
    simp only [one_mul]
    linarith

theorem sat_recon_fmax_lo {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1)
    (hrng : ∀ r, fr r 2963 = 1 → 0 ≤ Specie.Machines.ColBuilder.c3960 fr pp pub r ∧ Specie.Machines.ColBuilder.c3960 fr pp pub r < 65536) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_fmax_lo := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.FeeCeil.ogc1 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.FeeCeil.ogc1, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 2963 fr pp pub r = 0 ∨ col 2963 fr pp pub r = 1 := by
    have e : col 2963 fr pp pub r = fr r 2963 := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ (Specie.Machines.ColBuilder.c3960 fr pp pub r) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : fr r 2963 = 1 := h1
  exact ⟨rfl, hrng r h1'⟩


theorem sat_recon_fmax_hi {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1)
    (hrng : ∀ r, fr r 2963 = 1 → 0 ≤ Specie.Machines.ColBuilder.c3961 fr pp pub r ∧ Specie.Machines.ColBuilder.c3961 fr pp pub r < 65536) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_fmax_hi := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.FeeCeilFull.ogc3 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.FeeCeilFull.ogc3, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 2963 fr pp pub r = 0 ∨ col 2963 fr pp pub r = 1 := by
    have e : col 2963 fr pp pub r = fr r 2963 := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ (Specie.Machines.ColBuilder.c3961 fr pp pub r) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : fr r 2963 = 1 := h1
  exact ⟨rfl, hrng r h1'⟩


theorem sat_recon_fee_lo {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_fee_lo := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.Cons.ogc0 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.Cons.ogc0, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 2963 fr pp pub r = 0 ∨ col 2963 fr pp pub r = 1 := by
    have e : col 2963 fr pp pub r = fr r 2963 := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ (Specie.Machines.ColBuilder.c2658 fr pp pub r) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : fr r 2963 = 1 := h1
  refine ⟨rfl, ?_⟩
  simp only [Specie.Machines.ColBuilder.c2658, h1', one_mul]
  exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩


theorem sat_recon_fee_hi {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_fee_hi := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.Cons.ogc1 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.Cons.ogc1, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 2963 fr pp pub r = 0 ∨ col 2963 fr pp pub r = 1 := by
    have e : col 2963 fr pp pub r = fr r 2963 := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ (Specie.Machines.ColBuilder.c2659 fr pp pub r) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : fr r 2963 = 1 := h1
  refine ⟨rfl, ?_⟩
  simp only [Specie.Machines.ColBuilder.c2659, h1', one_mul]
  exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩


theorem sat_recon_exp_lo {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, Specie.Machines.ColBuilder.c3444 fr pp pub r = 0 ∨ Specie.Machines.ColBuilder.c3444 fr pp pub r = 1)
    (hrng : ∀ r, Specie.Machines.ColBuilder.c3444 fr pp pub r = 1 → 0 ≤ fr r 2975 ∧ fr r 2975 < 65536) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_exp_lo := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.ExpiryFull.ogc0 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.ExpiryFull.ogc0, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 3444 fr pp pub r = 0 ∨ col 3444 fr pp pub r = 1 := by
    have e : col 3444 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ (fr r 2975) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : Specie.Machines.ColBuilder.c3444 fr pp pub r = 1 := h1
  exact ⟨rfl, hrng r h1'⟩


theorem sat_recon_exp_hi {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, Specie.Machines.ColBuilder.c3444 fr pp pub r = 0 ∨ Specie.Machines.ColBuilder.c3444 fr pp pub r = 1)
    (hrng : ∀ r, Specie.Machines.ColBuilder.c3444 fr pp pub r = 1 → 0 ≤ fr r 2976 ∧ fr r 2976 < 65536) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_exp_hi := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.ExpiryFull.ogc1 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.ExpiryFull.ogc1, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 3444 fr pp pub r = 0 ∨ col 3444 fr pp pub r = 1 := by
    have e : col 3444 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ (fr r 2976) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : Specie.Machines.ColBuilder.c3444 fr pp pub r = 1 := h1
  exact ⟨rfl, hrng r h1'⟩


theorem sat_recon_h_lo {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, Specie.Machines.ColBuilder.c3444 fr pp pub r = 0 ∨ Specie.Machines.ColBuilder.c3444 fr pp pub r = 1)
    (hrng : ∀ r, Specie.Machines.ColBuilder.c3444 fr pp pub r = 1 → 0 ≤ pub 118 ∧ pub 118 < 65536) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_h_lo := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.ExpiryFull.ogc2 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.ExpiryFull.ogc2, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 3444 fr pp pub r = 0 ∨ col 3444 fr pp pub r = 1 := by
    have e : col 3444 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ (pub 118) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : Specie.Machines.ColBuilder.c3444 fr pp pub r = 1 := h1
  exact ⟨rfl, hrng r h1'⟩


theorem sat_recon_h_hi {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, Specie.Machines.ColBuilder.c3444 fr pp pub r = 0 ∨ Specie.Machines.ColBuilder.c3444 fr pp pub r = 1)
    (hrng : ∀ r, Specie.Machines.ColBuilder.c3444 fr pp pub r = 1 → 0 ≤ pub 119 ∧ pub 119 < 65536) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_h_hi := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.ExpiryFull.ogc3 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.ExpiryFull.ogc3, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 3444 fr pp pub r = 0 ∨ col 3444 fr pp pub r = 1 := by
    have e : col 3444 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ (pub 119) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : Specie.Machines.ColBuilder.c3444 fr pp pub r = 1 := h1
  exact ⟨rfl, hrng r h1'⟩


theorem sat_recon_sec_lo {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_sec_lo := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.SecAccum.ogc8 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.SecAccum.ogc8, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 2963 fr pp pub r = 0 ∨ col 2963 fr pp pub r = 1 := by
    have e : col 2963 fr pp pub r = fr r 2963 := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ ((((4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) * (Specie.Machines.ColBuilder.c538 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c539 fr pp pub r) / 10000) % 65536)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : fr r 2963 = 1 := h1
  have e : col 5864 fr pp pub r = Specie.Machines.ColBuilder.c5864 fr pp pub r := rfl
  refine ⟨?_, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  rw [e]; simp only [Specie.Machines.ColBuilder.c5864, h1', one_mul]


theorem sat_recon_sec_hi {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hflag : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_recon_sec_hi := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.SecAccum.ogc9 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.SecAccum.ogc9, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  have hf : col 2963 fr pp pub r = 0 ∨ col 2963 fr pp pub r = 1 := by
    have e : col 2963 fr pp pub r = fr r 2963 := rfl
    rw [e]; exact hflag r
  refine recon16 _ _ (((((4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) * (Specie.Machines.ColBuilder.c538 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c539 fr pp pub r) / 10000) / 65536) % 65536)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro h1
  have h1' : fr r 2963 = 1 := h1
  have e : col 5865 fr pp pub r = Specie.Machines.ColBuilder.c5865 fr pp pub r := rfl
  refine ⟨?_, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  rw [e]; simp only [Specie.Machines.ColBuilder.c5865, h1', one_mul]


end Specie.Block.DerivRest.BitRecon



set_option maxHeartbeats 4000000

namespace Specie.Block.DerivRest.BitReconTrace

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.ConsRows Specie.Block.TxLatch

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- At a tx-end window the ceiling latches are the transaction's `feeMax` limbs, hence 16-bit. -/
theorem fmax_win (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hp : opPreds (otOf (segSpecsOf H b) h) s)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (hfm : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295)
    (r : Nat) (hr : (frOf (witOf s) wired) r 2963 = 1) :
    (0 ≤ Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ∧ Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r < 65536) ∧ (0 ≤ Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ∧ Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r < 65536) := by
  obtain ⟨i, tx, htx, e538, e539, e540, e541, en, em, f4378, f4380, el0, el1, q, hqr, hqs, hqlen, hdec⟩ := window_facts F hsh hstx hp hS2 hS3 r hr
  have hA3960 : ∀ rr, Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) = Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr * (1 - Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1))
      + Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) * (frOf (witOf s) wired) (rr + 1) (2971 + 2) := fun rr => by
    simp only [Specie.Machines.ColBuilder.c3960, Nat.reduceAdd]; ring
  have hA3961 : ∀ rr, Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) = Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr * (1 - Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1))
      + Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) * (frOf (witOf s) wired) (rr + 1) (2971 + 3) := fun rr => by
    simp only [Specie.Machines.ColBuilder.c3961, Nat.reduceAdd]; ring
  have hz : ∀ k, k < 6 → (frOf (witOf s) wired) 0 (2971 + k) = 0 := fun k hk => by
    rw [frOf_w0f _ _ _ _ hk]
    show s.dW0F 0 k = 0
    rw [hw0]; simp [w0fOf]
  have hA30 : Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 = 0 := hz 2 (by norm_num)
  have hA31 : Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 = 0 := hz 3 (by norm_num)
  have l2 := latch_core F hsh hw0 2 (by norm_num) (Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) hA30 hA3960 q hqs hqlen i tx htx hdec
  have l3 := latch_core F hsh hw0 3 (by norm_num) (Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) hA31 hA3961 q hqs hqlen i tx htx hdec
  rw [← hqr] at l2 l3
  have hfmb := hfm i tx htx
  have hl2 : Specie.Machines.ColBuilder.c3960 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = tx.feeMax % 65536 := by rw [l2]; simp [w0Lane, lo16]
  have hl3 : Specie.Machines.ColBuilder.c3961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = tx.feeMax / 65536 := by rw [l3]; simp [w0Lane, hi16]
  rw [hl2, hl3]
  refine ⟨⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩, ⟨by omega, by omega⟩⟩

/-- At a transaction's start row the expiry cells are its `expiry` limbs, hence 16-bit. -/
theorem exp_win (F : RecFacts H b T segs h n s wired pub rest) (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (hexp : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.expiry ∧ tx.expiry ≤ 4294967295)
    (r : Nat) (hr : Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1) :
    (0 ≤ (frOf (witOf s) wired) r 2975 ∧ (frOf (witOf s) wired) r 2975 < 65536) ∧ (0 ≤ (frOf (witOf s) wired) r 2976 ∧ (frOf (witOf s) wired) r 2976 < 65536) := by
  rcases Specie.Block.ExpirySat.c3444_cases F r with h0 | ⟨h1, q, hqr, hqs, hfd⟩
  · rw [h0] at hr; exact absurd hr (by norm_num)
  · obtain ⟨i, tx, htx, hw⟩ := Specie.Block.ExpirySat.w0_at_firstdel F hw0 q hfd
    have e4 := hw 4 (by norm_num)
    have e5 := hw 5 (by norm_num)
    rw [← hqr] at e4 e5
    have hb := hexp i tx htx
    simp only [w0Lane, Nat.reduceAdd] at e4 e5
    have e4' : (frOf (witOf s) wired) r 2975 = lo16 tx.expiry := by simpa using e4
    have e5' : (frOf (witOf s) wired) r 2976 = hi16 tx.expiry := by simpa using e5
    rw [e4', e5']
    refine ⟨⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩, ⟨by unfold hi16; omega, by unfold hi16; omega⟩⟩

theorem flag3444 (F : RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by
  rcases Specie.Block.ExpirySat.c3444_cases F r with h0 | ⟨h1, -⟩
  · exact Or.inl h0
  · exact Or.inr h1

/-- The ten bit-reconstruction gates hold on the constructed trace. -/
theorem recon_sats (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (hfm : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295)
    (hexp : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.expiry ∧ tx.expiry ≤ 4294967295)
    (ht : Int) (hht : 0 ≤ ht) (hhmax : ht ≤ 4294967295) (hpub : pub 118 = ht % 65536 ∧ pub 119 = ht / 65536) (T' : Nat) :
    let t := Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub
    Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_fmax_lo ∧ Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_fmax_hi
    ∧ Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_fee_lo ∧ Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_fee_hi
    ∧ Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_exp_lo ∧ Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_exp_hi
    ∧ Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_sec_lo ∧ Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_sec_hi
    ∧ Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_h_lo ∧ Specie.Lift.SatModP t Specie.Machines.DerivedRanges.g_recon_h_hi := by
  have hp := F.hp
  have f63 := fun r => Specie.Block.DerivRest.Structural.stxew_cases (H := H) (b := b) (s := s) (wired := wired) hstx r
  have hf := fun r => flag3444 F r
  have hw := fun r hr => fmax_win F hsh hstx hp hS2 hS3 hw0 hfm r hr
  have he := fun r hr => exp_win F hw0 hexp r hr
  have h118 : 0 ≤ pub 118 ∧ pub 118 < 65536 := by rw [hpub.1]; exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have h119 : 0 ≤ pub 119 ∧ pub 119 < 65536 := by rw [hpub.2]; constructor <;> omega
  exact ⟨Specie.Block.DerivRest.BitRecon.sat_recon_fmax_lo _ _ _ f63 (fun r hr => (hw r hr).1),
    Specie.Block.DerivRest.BitRecon.sat_recon_fmax_hi _ _ _ f63 (fun r hr => (hw r hr).2),
    Specie.Block.DerivRest.BitRecon.sat_recon_fee_lo _ _ _ f63, Specie.Block.DerivRest.BitRecon.sat_recon_fee_hi _ _ _ f63,
    Specie.Block.DerivRest.BitRecon.sat_recon_exp_lo _ _ _ hf (fun r hr => (he r hr).1),
    Specie.Block.DerivRest.BitRecon.sat_recon_exp_hi _ _ _ hf (fun r hr => (he r hr).2),
    Specie.Block.DerivRest.BitRecon.sat_recon_sec_lo _ _ _ f63, Specie.Block.DerivRest.BitRecon.sat_recon_sec_hi _ _ _ f63,
    Specie.Block.DerivRest.BitRecon.sat_recon_h_lo _ _ _ hf (fun _ _ => h118), Specie.Block.DerivRest.BitRecon.sat_recon_h_hi _ _ _ hf (fun _ _ => h119)⟩

end Specie.Block.DerivRest.BitReconTrace



set_option maxHeartbeats 4000000

namespace Specie.Block.DerivRest.BorrowPins

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.ConsRows

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The limb-sum borrow plus 64 lies in `[0, 128)` at a transaction's tx-end window. -/
theorem borrow_win (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (htxA : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (r : Nat) (hr : (frOf (witOf s) wired) r 2963 = 1) :
    0 ≤ (Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c540 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c4377 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r * Specie.Machines.ColBuilder.c1759 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - (frOf (witOf s) wired) r 4380 * 13392 - Specie.Machines.ColBuilder.c2658 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) / 65536 + 64
    ∧ (Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c540 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c4377 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r * Specie.Machines.ColBuilder.c1759 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - (frOf (witOf s) wired) r 4380 * 13392 - Specie.Machines.ColBuilder.c2658 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) / 65536 + 64 < 128 := by
  obtain ⟨i, tx, htx, e538, e539, e540, e541, en, em, f4378, f4380, el0, el1, -⟩ := window_facts F hsh hstx F.hp hS2 hS3 r hr
  obtain ⟨hI, hO, hL⟩ := htxA i tx htx
  have hb := hbound tx (List.mem_of_getElem? htx)
  have bIlo := sum_bound (fun x : Input Sig => x.coin.amount % 65536) 65535 (by norm_num) tx.inputs (fun x _ => ⟨Int.emod_nonneg _ (by norm_num), by (try dsimp only); omega⟩)
  have bOlo := sum_bound (fun x : Output => x.coin.amount % 65536) 65535 (by norm_num) tx.outputs (fun x _ => ⟨Int.emod_nonneg _ (by norm_num), by (try dsimp only); omega⟩)
  have bf1 : Specie.Machines.ColBuilder.c2658 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c2658 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c2658, hr, one_mul]; constructor <;> omega
  have bs1 : Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c5864, hr, one_mul]; constructor <;> omega
  have hlock : 0 ≤ lockLo tx.kind ∧ lockLo tx.kind ≤ 65535 := by
    cases hk : tx.kind with
    | spend => simp [lockLo]
    | register cid p => simp [lockLo]
    | lock a' o mc => simp only [lockLo]; exact ⟨Int.emod_nonneg _ (by norm_num), by omega⟩
  have h4380 : (frOf (witOf s) wired) r 4380 = 0 ∨ (frOf (witOf s) wired) r 4380 = 1 := by rw [f4380]; split_ifs <;> simp
  rw [e538, e540, el0]
  try simp only [List.length_map] at bIlo bOlo
  have hi32 : (tx.inputs.length : Int) ≤ 32 := by exact_mod_cast hb.1
  have ho32 : (tx.outputs.length : Int) ≤ 32 := by exact_mod_cast hb.2
  constructor <;> rcases h4380 with h0 | h1 <;> omega

/-- The ten high-bit pin gates on the borrow hold on the constructed trace. -/
theorem fdlo_sat (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (htxA : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295)) (T' : Nat) :
    ∀ c, c ∈ Specie.Machines.LiftCore.fdloHighCols → Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (Specie.Machines.DerivedRanges.gpin_stxe c) := by
  intro c hc
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  simp only [Specie.Machines.DerivedRanges.gpin_stxe, Specie.Block.DerivRest.Structural.mc_tr]
  have hcc : c = 551 ∨ c = 552 ∨ c = 553 ∨ c = 554 ∨ c = 555 ∨ c = 556 ∨ c = 557 ∨ c = 558 ∨ c = 559 := by
    simp only [Specie.Machines.LiftCore.fdloHighCols, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc; omega
  rw [Specie.Block.DerivRest.Structural.col_unb _ _ _ _ 2963 (by omega) (by decide +kernel)]
  rcases Specie.Block.DerivRest.Structural.stxew_cases hstx r with h0 | hr
  · rw [h0]; ring
  · have hv := borrow_win F hsh hbound hstx hS2 hS3 htxA r hr
    rw [hr, one_mul]
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show Specie.Machines.ColBuilder.c551 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0
      simp only [Specie.Machines.ColBuilder.c551, hr, one_mul]; rw [Int.ediv_eq_zero_of_lt hv.1 (by omega)]; rfl
    · show Specie.Machines.ColBuilder.c552 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0
      simp only [Specie.Machines.ColBuilder.c552, hr, one_mul]; rw [Int.ediv_eq_zero_of_lt hv.1 (by omega)]; rfl
    · show Specie.Machines.ColBuilder.c553 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0
      simp only [Specie.Machines.ColBuilder.c553, hr, one_mul]; rw [Int.ediv_eq_zero_of_lt hv.1 (by omega)]; rfl
    · show Specie.Machines.ColBuilder.c554 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0
      simp only [Specie.Machines.ColBuilder.c554, hr, one_mul]; rw [Int.ediv_eq_zero_of_lt hv.1 (by omega)]; rfl
    · show Specie.Machines.ColBuilder.c555 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0
      simp only [Specie.Machines.ColBuilder.c555, hr, one_mul]; rw [Int.ediv_eq_zero_of_lt hv.1 (by omega)]; rfl
    · show Specie.Machines.ColBuilder.c556 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0
      simp only [Specie.Machines.ColBuilder.c556, hr, one_mul]; rw [Int.ediv_eq_zero_of_lt hv.1 (by omega)]; rfl
    · show Specie.Machines.ColBuilder.c557 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0
      simp only [Specie.Machines.ColBuilder.c557, hr, one_mul]; rw [Int.ediv_eq_zero_of_lt hv.1 (by omega)]; rfl
    · show Specie.Machines.ColBuilder.c558 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0
      simp only [Specie.Machines.ColBuilder.c558, hr, one_mul]; rw [Int.ediv_eq_zero_of_lt hv.1 (by omega)]; rfl
    · show Specie.Machines.ColBuilder.c559 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0
      simp only [Specie.Machines.ColBuilder.c559, hr, one_mul]; rw [Int.ediv_eq_zero_of_lt hv.1 (by omega)]; rfl

end Specie.Block.DerivRest.BorrowPins



set_option maxHeartbeats 4000000

namespace Specie.Block.DerivRest.StxeSet

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Machines.DigestSpend

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- `lastNonTail` marks an ordinary output whose successor is not one, by the adjacency grammar. -/
theorem lnt_ovS (hpl : PlaceRec (segSpecsOf H b) h s) (q : Nat) :
    (if lastNonTail (segSpecsOf H b) q = true then (1 : Int) else 0) = ovS (segSpecsOf H b) q * (1 - ovS (segSpecsOf H b) (q + 1)) := by
  obtain ⟨ver, hgr, -, hlast, -, -, -, -, -⟩ := hpl.seg
  unfold lastNonTail ovS
  cases ha : (segSpecsOf H b)[q]? with
  | none => simp
  | some a =>
    cases hb : (segSpecsOf H b)[q + 1]? with
    | none =>
      have hl := hlast q a ha hb
      by_cases hc : 1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1)
      · have : a.op = 1 := by rcases hc.2 with h0 | h1; exact absurd h0 hl.1; exact h1
        simp [hc, this, hc.1]
      · have hn1 : ¬ (a.op = 1 ∧ 1 ≤ a.txi) := fun ⟨h1, h2⟩ => hc ⟨h2, Or.inr h1⟩
        simp [hc, hn1]
    | some b' =>
      have g := hgr q a b' ha hb
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := g
      by_cases hc : 1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1)
      · by_cases hn : b'.txi = a.txi ∧ (b'.op = 0 ∨ b'.op = 1)
        ·
          by_cases ho : a.op = 1
          · by_cases hb1 : b'.op = 1
            · have : 1 ≤ b'.txi := by omega
              simp [hc, hn, ho, hb1, this]
            · have hb0 : b'.op = 0 := by omega
              exfalso
              rcases g4 hb0 with ⟨h0, -⟩ | h0 | ⟨-, h2⟩
              · omega
              · omega
              · omega
          · have ha0 : a.op = 0 := by omega
            simp [hc, hn, ha0]
        ·
          have ha1 : a.op = 1 := by
            by_contra hne
            have ha0 : a.op = 0 := by omega
            have := g3 ha0
            rcases this.2 with h0 | h1 | h3
            · exact hn ⟨this.1, Or.inl h0⟩
            · exact hn ⟨this.1, Or.inr h1⟩
            · have := g10 (Or.inl h3); omega
          have hnb : ¬ (b'.op = 1 ∧ 1 ≤ b'.txi) := by
            rintro ⟨h1, h2⟩
            obtain ⟨⟨h0 | h0, h3, h4⟩, -⟩ := (⟨g1 h1 h2, trivial⟩ : _ ∧ True)
            · exact hn ⟨h3.symm, Or.inr h1⟩
            · exact hn ⟨h3.symm, Or.inr h1⟩
          simp [hc, hn, ha1, hnb]
      · have hn1 : ¬ (a.op = 1 ∧ 1 ≤ a.txi) := fun ⟨h1, h2⟩ => hc ⟨h2, Or.inr h1⟩
        simp [hc, hn1]

theorem ovS_bit (ss : List OpSpec) (q : Nat) : ovS ss q = 0 ∨ ovS ss q = 1 := by
  unfold ovS; cases ss[q]? with
  | none => simp
  | some a => by_cases hc : a.op = 1 ∧ 1 ≤ a.txi <;> simp [hc]

theorem c2959_any (F : RecFacts H b T segs h n s wired pub rest) (hp : opPreds (otOf (segSpecsOf H b) h) s) (q : Nat) :
    Specie.Machines.ColBuilder.c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h) = ovS (segSpecsOf H b) q := by
  have hh := F.hh
  by_cases hq : q < segs
  · exact Specie.Block.FloorRows.c2959_first F q hq
  · obtain ⟨-, hI, -⟩ := hp
    have hnone : (segSpecsOf H b)[q]? = none := by
      rw [List.getElem?_eq_none_iff]; have := F.hL; omega
    have e : (frOf (witOf s) wired) (q * h) 2955 = 0 := by
      rw [Specie.Machines.WitnessOf.at_2955]
      show (if s.pINS (q * h) then (1 : Int) else 0) = 0
      rw [hI]
      have hd : q * h / h = q := Nat.mul_div_cancel q (by omega)
      simp [otOf, hd, hnone]
    simp only [Specie.Machines.ColBuilder.c2959, e, zero_mul]
    simp [ovS, hnone]

/-- The tx-end window gate holds on the constructed trace. -/
theorem sat_stxe_set (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (hT : segs * h < T) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_stxe_set := by
  have hh := F.hh
  have hp := F.hp
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r hr => ?_)
  show Specie.Extracted.LastRowStxe.ogc45 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.LastRowStxe.ogc45, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  by_cases h3 : (Specie.Machines.LayoutJoint.ppAll segs h n) r 3 = 1
  · have h3e := h3
    rw [Specie.Machines.EnvOf.pp_3] at h3e
    have hc : r < segs * h ∧ r % h = h - 1 := by
      by_contra hn; rw [if_neg hn] at h3e; exact absurd h3e (by norm_num)
    obtain ⟨hrs, hrm⟩ := hc
    obtain ⟨q, rfl⟩ : ∃ q, r = q * h + (h - 1) := ⟨r / h, by have := Nat.div_add_mod r h; rw [hrm] at this; rw [Nat.mul_comm]; omega⟩
    have hdq : (q * h + (h - 1)) / h = q := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have hmq : (q * h + (h - 1)) % h = h - 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    have e1 : q * h + (h - 1) + 1 = (q + 1) * h := by rw [Nat.succ_mul, Nat.add_assoc, Nat.sub_add_cancel (by omega)]
    have hqs : q + 1 ≤ segs := by
      by_contra hn
      have : segs * h ≤ q * h := Nat.mul_le_mul_right h (by omega)
      omega
    have hlt : q * h + (h - 1) + 1 < T := by
      rw [e1]
      have := Nat.mul_le_mul_right h hqs
      omega
    have hnr : Specie.Trace.nextRow (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).T (q * h + (h - 1)) = (q + 1) * h := by
      show (q * h + (h - 1) + 1) % T = _
      rw [e1]; exact Nat.mod_eq_of_lt (by rw [← e1]; exact hlt)
    rw [hnr]
    rw [Specie.Block.DerivRest.Structural.col_unb _ _ _ _ 2963 (by omega) (by decide +kernel)]
    have c2959a : Specie.Machines.ColBuilder.col 2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) = ovS (segSpecsOf H b) q := by
      have e : Specie.Machines.ColBuilder.col 2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) = Specie.Machines.ColBuilder.c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) := rfl
      rw [e, Specie.Block.FloorRows.c2959_const F hp hpl (q * h + (h - 1)) (q * h) (by rw [hdq, Nat.mul_div_cancel q (by omega)])]
      exact c2959_any F hp q
    have c2959b : Specie.Machines.ColBuilder.col 2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((q + 1) * h) = ovS (segSpecsOf H b) (q + 1) := by
      have e : Specie.Machines.ColBuilder.col 2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((q + 1) * h) = Specie.Machines.ColBuilder.c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((q + 1) * h) := rfl
      rw [e]; exact c2959_any F hp (q + 1)
    have c4377 : Specie.Machines.ColBuilder.col 4377 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) = (frOf (witOf s) wired) (q * h + (h - 1)) 2963 * (frOf (witOf s) wired) (q * h + (h - 1)) 4378 := rfl
    rw [c2959a, c2959b, c4377]
    have hf : (frOf (witOf s) wired) (q * h + (h - 1)) 2963 = if lastNonTail (segSpecsOf H b) q = true then 1 else 0 := by
      rw [Specie.Machines.WitnessOf.at_2963]
      show s.dSTXEW _ = _
      rw [hstx]; unfold stxewAt; rw [hmq, hdq]; simp
    rw [hf, h3]
    have hl := lnt_ovS hpl q
    rcases ovS_bit (segSpecsOf H b) q with h0 | h1 <;> rcases ovS_bit (segSpecsOf H b) (q + 1) with g0 | g1 <;>
      simp_all
  · have h30 : (Specie.Machines.LayoutJoint.ppAll segs h n) r 3 = 0 := by
      rw [Specie.Machines.EnvOf.pp_3]
      by_cases hc : r < segs * h ∧ r % h = h - 1
      · exfalso; apply h3; rw [Specie.Machines.EnvOf.pp_3, if_pos hc]
      · rw [if_neg hc]
    rw [h30]; ring

end Specie.Block.DerivRest.StxeSet



set_option maxHeartbeats 4000000

namespace Specie.Block.DerivRest.FirstDeleteCount

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.AcbRows1 Specie.Block.AcbRows3 Specie.Block.TxLatch

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- Inside a transaction's block the first `n_in` specs are deletes and no later one is. -/
theorem blk_ops (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < (blk H b i).length) :
    ∃ x : OpSpec, (blk H b i)[t]? = some x ∧ (t < tx.inputs.length → x.op = 0) ∧ (tx.inputs.length ≤ t → x.op ≠ 0) := by
  obtain ⟨x, hx⟩ : ∃ x, (blk H b i)[t]? = some x := ⟨_, List.getElem?_eq_getElem ht⟩
  refine ⟨x, hx, fun htn => ?_, fun htn => ?_⟩
  · rw [blk_parts H b i tx htx, List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_map] at hx
    have hin : tx.inputs[t]? = some tx.inputs[t] := List.getElem?_eq_getElem htn
    rw [hin] at hx
    simp at hx
    rw [← hx]
  · obtain ⟨Tl, R, hss, hblk, hTl, hR⟩ := ss_decomp (H := H) i tx htx
    rw [hblk, List.append_assoc, List.getElem?_append_right (by simp; omega)] at hx
    have hm' := List.mem_of_getElem? hx
    simp only [List.mem_append, List.mem_map] at hm'
    rcases hm' with ⟨o, -, rfl⟩ | hm'
    · simp
    · exact (hTl x hm').1

theorem ss_get (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < (blk H b i).length) :
    (segSpecsOf H b)[startOf H b i + t]? = (blk H b i)[t]? := by
  obtain ⟨Tl, R, hss, hblk, -, -⟩ := ss_decomp (H := H) i tx htx
  rw [← hblk] at hss
  rw [hss]
  have := get_in_slice (cbmat H b ++ (List.range i).flatMap (blk H b)) (blk H b i) R
    ((cbmat H b ++ (List.range i).flatMap (blk H b)).length + t) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at this
  exact this

theorem blk_len_ge (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) :
    tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by
  rw [blk_parts H b i tx htx]; simp

/-- The spec right before transaction `i`'s block is not a delete. -/
theorem prev_not_del (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (hcb : 1 ≤ b.coinbase.length)
    (i : Nat) (hi : i < b.txs.length) : ∃ p, (segSpecsOf H b)[startOf H b i - 1]? = some p ∧ p.op ≠ 0 := by
  cases i with
  | zero =>
    have hl : (cbmat H b).length = b.coinbase.length + b.matured.length := by simp [cbmat]
    have hs : startOf H b 0 = (cbmat H b).length := by simp [startOf]
    have hlt : (cbmat H b).length - 1 < (cbmat H b).length := by omega
    obtain ⟨p, hp⟩ : ∃ p, (cbmat H b)[(cbmat H b).length - 1]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
    refine ⟨p, ?_, ?_⟩
    · rw [hs, segSpecs_eq, List.append_assoc, List.getElem?_append_left hlt, hp]
    · have := Specie.Block.BridgeWeldRows.cbmat_op p (List.mem_of_getElem? hp); omega
  | succ m =>
    obtain ⟨tx, htx⟩ : ∃ tx, b.txs[m]? = some tx := ⟨b.txs[m], List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
    have hge := blk_len_ge (H := H) m tx htx
    have e : startOf H b (m + 1) - 1 = startOf H b m + ((blk H b m).length - 1) := by
      rw [Specie.Block.AcbRows3.startOf_succ]; omega
    obtain ⟨x, hx, -, hx2⟩ := blk_ops (H := H) m tx htx ((blk H b m).length - 1) (by omega)
    exact ⟨x, by rw [e, ss_get m tx htx _ (by omega)]; exact hx, hx2 (by omega)⟩

theorem rseg_blk (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (hcb : 1 ≤ b.coinbase.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < (blk H b i).length) :
    Rseg (segSpecsOf H b) (startOf H b i + t) = if t = 0 then 1 else 0 := by
  obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨x, hx, hx1, hx2⟩ := blk_ops (H := H) i tx htx t ht
  have hd : dS (segSpecsOf H b) (startOf H b i + t) = if t < tx.inputs.length then 1 else 0 := by
    unfold dS; rw [ss_get i tx htx t ht, hx]
    by_cases hlt : t < tx.inputs.length
    · simp [hlt, hx1 hlt]
    · have := hx2 (by omega); simp [hlt, this]
  unfold Rseg dprevS
  rw [hd]
  by_cases h0 : t = 0
  · subst h0
    obtain ⟨p, hp, hp0⟩ := prev_not_del hsh hcb i hi
    have hpos : startOf H b i ≠ 0 := by
      intro h; rw [h] at hp; simp at hp
      have : startOf H b i = (cbmat H b ++ (List.range i).flatMap (blk H b)).length := rfl
      simp [cbmat] at this; omega
    have hq0 : ¬ (startOf H b i + 0 = 0) := by omega
    rw [if_neg hq0]
    have : dS (segSpecsOf H b) (startOf H b i + 0 - 1) = 0 := by
      unfold dS; simp only [Nat.add_zero]; rw [hp]; simp [hp0]
    rw [this]; simp [show 0 < tx.inputs.length by omega]
  · have hq : startOf H b i + t ≠ 0 := by
      have : startOf H b i ≥ 1 := by
        have : startOf H b i = (cbmat H b ++ (List.range i).flatMap (blk H b)).length := rfl
        simp [cbmat] at this; omega
      omega
    rw [if_neg hq, if_neg h0]
    have hprev : dS (segSpecsOf H b) (startOf H b i + t - 1) = if t - 1 < tx.inputs.length then 1 else 0 := by
      have := hd
      have e : startOf H b i + t - 1 = startOf H b i + (t - 1) := by omega
      rw [e]
      unfold dS; rw [ss_get i tx htx (t - 1) (by omega)]
      obtain ⟨y, hy, hy1, hy2⟩ := blk_ops (H := H) i tx htx (t - 1) (by omega)
      rw [hy]
      by_cases hlt : t - 1 < tx.inputs.length
      · simp [hlt, hy1 hlt]
      · have := hy2 (by omega); simp [hlt, this]
    rw [hprev]
    by_cases h1 : t < tx.inputs.length
    · have : t - 1 < tx.inputs.length := by omega
      simp [h1, this]
    · simp [h1]

theorem dS_cb (q : Nat) (hq : q < (cbmat H b).length) : dS (segSpecsOf H b) q = 0 := by
  have hget : (segSpecsOf H b)[q]? = (cbmat H b)[q]? := by
    rw [segSpecs_eq, List.append_assoc, List.getElem?_append_left hq]
  obtain ⟨a, ha⟩ : ∃ a, (cbmat H b)[q]? = some a := ⟨(cbmat H b)[q], List.getElem?_eq_getElem hq⟩
  have := Specie.Block.BridgeWeldRows.cbmat_op a (List.mem_of_getElem? ha)
  unfold dS; rw [hget, ha]; simp; omega

theorem dS_rel (q : Nat) (hq : (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length ≤ q) :
    dS (segSpecsOf H b) q = 0 := by
  unfold dS
  cases hs : (segSpecsOf H b)[q]? with
  | none => simp
  | some a =>
    have hget : (segSpecsOf H b)[q]? = (b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)))[q - (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length]? := by
      rw [segSpecs_eq, List.getElem?_append_right hq]
    rw [hget] at hs
    have hm := List.mem_of_getElem? hs
    simp only [List.mem_map] at hm
    obtain ⟨r, -, rfl⟩ := hm
    simp

/-- The number of first-delete segments equals the number of transactions. -/
theorem rseg_total (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (hcb : 1 ≤ b.coinbase.length)
    (segs : Nat) (hseg : (segSpecsOf H b).length ≤ segs) :
    runSum (fun q => Rseg (segSpecsOf H b) q) 0 segs = (b.txs.length : Int) := by
  have claim : ∀ m, m ≤ b.txs.length → runSum (fun q => Rseg (segSpecsOf H b) q) 0 (startOf H b m) = (m : Int) := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : startOf H b 0 = (cbmat H b).length := by simp [startOf]
      rw [e]
      have : runSum (fun q => Rseg (segSpecsOf H b) q) 0 (cbmat H b).length = 0 :=
        runSum_all_zero _ 0 _ (fun t ht => by
          simp only [Rseg]; rw [Nat.zero_add, dS_cb t ht]; ring)
      simpa using this
    | succ m ih =>
      intro hm
      obtain ⟨tx, htx⟩ : ∃ tx, b.txs[m]? = some tx := ⟨b.txs[m], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
      have hge := blk_len_ge (H := H) m tx htx
      rw [Specie.Block.AcbRows3.startOf_succ, runSum_add, ih (by omega)]
      have : runSum (fun q => Rseg (segSpecsOf H b) q) (0 + startOf H b m) (blk H b m).length = 1 := by
        rw [runSum_single _ _ _ 0 (by omega) (fun t ht hne => by
          rw [Nat.zero_add, rseg_blk hsh hcb m tx htx t ht, if_neg hne])]
        rw [Nat.zero_add, rseg_blk hsh hcb m tx htx 0 (by omega), if_pos rfl]
      rw [this]; push_cast; ring
  have hle : startOf H b b.txs.length ≤ (segSpecsOf H b).length := by
    rw [segSpecs_eq]; simp [startOf]
  have e : runSum (fun q => Rseg (segSpecsOf H b) q) 0 segs
      = runSum (fun q => Rseg (segSpecsOf H b) q) 0 (startOf H b b.txs.length + (segs - startOf H b b.txs.length)) := by
    rw [Nat.add_sub_cancel' (by omega)]
  rw [e, runSum_add, claim _ (le_refl _)]
  have hz : runSum (fun q => Rseg (segSpecsOf H b) q) (0 + startOf H b b.txs.length) (segs - startOf H b b.txs.length) = 0 :=
    runSum_all_zero _ _ _ (fun t ht => by
      simp only [Rseg]; rw [Nat.zero_add, dS_rel _ (by unfold startOf at *; omega)]; ring)
  rw [hz, Int.add_zero]

theorem rseg_zero (hcb : 1 ≤ b.coinbase.length) : Rseg (segSpecsOf H b) 0 = 0 := by
  have : dS (segSpecsOf H b) 0 = 0 := dS_cb 0 (by simp [cbmat]; omega)
  simp [Rseg, this]

/-- `c2962` at the first row of segment `q + 1` is that segment's first-delete bit. -/
theorem c2962_start (F : RecFacts H b T segs h n s wired pub rest) (q : Nat) (hq : q < segs) :
    Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((q + 1) * h) = Rseg (segSpecsOf H b) (q + 1) := by
  have hh := F.hh
  obtain ⟨-, hnext, -⟩ := c2960_facts (frOf (witOf s) wired) pub segs h n (by omega) (dS (segSpecsOf H b)) (fun rr _ => d_row F rr)
  have h60 := hnext q hq
  rw [show q * h + h = (q + 1) * h by rw [Nat.succ_mul]] at h60
  simp only [Specie.Machines.ColBuilder.c2962, h60, d_row F]
  have hd : (q + 1) * h / h = q + 1 := Nat.mul_div_cancel _ (by omega)
  rw [hd]
  simp [Rseg, dprevS]

/-- The tx-end weld gate holds on the constructed trace. -/
theorem sat_txend_weld (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (hseg2 : 2 ≤ segs) (T' : Nat) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.DerivedRanges.g_txend_weld := by
  have hh := F.hh
  have hL := F.hL
  have hcb := F.h1
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.TxEndCount.ogc3 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.TxEndCount.ogc3, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr]
  rw [Specie.Machines.EnvOf.pp_8]
  by_cases hr : r + 1 = segs * h
  · rw [if_pos hr]
    have hR : r = (segs - 1) * h + (h - 1) := by
      have e : segs * h = (segs - 1) * h + h := by
        conv_lhs => rw [show segs = (segs - 1) + 1 by omega]
        rw [Nat.succ_mul]
      omega
    subst hR
    have hA4 := acc_last segs h n (by omega) (Specie.Machines.ColBuilder.c4373 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun rr => Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1)) (fun q => Rseg (segSpecsOf H b) (q + 1))
      rfl (fun rr => by simp only [Specie.Machines.ColBuilder.c4373])
      (fun q hq => by
        have e : q * h + (h - 1) + 1 = (q + 1) * h := by rw [Nat.succ_mul, Nat.add_assoc, Nat.sub_add_cancel (by omega)]
        show Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1) + 1) = _
        rw [e]; exact c2962_start F q hq) (segs - 1) (by omega)
    have hA5 := acc_last segs h n (by omega) (Specie.Machines.ColBuilder.c5024 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun rr => (frOf (witOf s) wired) rr 2963)
      (fun q => if lastNonTail (segSpecsOf H b) q = true then (1 : Int) else 0)
      rfl (fun rr => by simp only [Specie.Machines.ColBuilder.c5024]; ring)
      (fun q hq => Specie.Block.AcbRows4.stxew_row hstx (by omega) q) (segs - 1) (by omega)
    rw [show segs - 1 + 1 = segs by omega] at hA4 hA5
    have hsum4 : runSum (fun q => Rseg (segSpecsOf H b) (q + 1)) 0 segs = (b.txs.length : Int) := by
      have h2 : runSum (fun q => Rseg (segSpecsOf H b) (q + 1)) 0 segs = runSum (fun q => Rseg (segSpecsOf H b) q) 1 segs := by
        unfold runSum; congr 1; apply List.map_congr_left; intro t _; simp [Nat.add_comm]
      rw [h2]
      have h3 : runSum (fun q => Rseg (segSpecsOf H b) q) 0 (segs + 1) = runSum (fun q => Rseg (segSpecsOf H b) q) 0 segs + Rseg (segSpecsOf H b) segs := runSum_snoc _ _
      have h4 : Rseg (segSpecsOf H b) segs = 0 := by
        have : dS (segSpecsOf H b) segs = 0 := by
          unfold dS; rw [(List.getElem?_eq_none_iff).2 (by omega)]
        simp [Rseg, this]
      have h5 := rseg_total hsh hcb segs hL
      have h6 : runSum (fun q => Rseg (segSpecsOf H b) q) 0 (segs + 1) = Rseg (segSpecsOf H b) 0 + runSum (fun q => Rseg (segSpecsOf H b) q) 1 segs := runSum_succ _ _ _
      rw [rseg_zero hcb] at h6
      omega
    have hsum5 : runSum (fun q => if lastNonTail (segSpecsOf H b) q = true then (1 : Int) else 0) 0 segs = (b.txs.length : Int) :=
      Specie.Block.AcbRows4.window_count hsh hL
    rw [hsum4] at hA4
    rw [hsum5] at hA5
    have hV : Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1) + 1) = 0 := by
      have e : (segs - 1) * h + (h - 1) + 1 = segs * h := hr
      rw [e]
      simp only [Specie.Machines.ColBuilder.c2962, d_row F]
      have : segs * h / h = segs := Nat.mul_div_cancel _ (by omega)
      rw [this]
      have : dS (segSpecsOf H b) segs = 0 := by
        unfold dS; rw [(List.getElem?_eq_none_iff).2 (by omega)]
      rw [this]; ring
    try simp only [] at hA4 hA5
    rw [hV] at hA4
    show 1 * (Specie.Machines.ColBuilder.col 4373 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) - Specie.Machines.ColBuilder.col 5024 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) - Specie.Machines.ColBuilder.col 2963 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1))) = 0
    have e1 : Specie.Machines.ColBuilder.col 4373 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) = Specie.Machines.ColBuilder.c4373 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) := rfl
    have e2 : Specie.Machines.ColBuilder.col 5024 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) = Specie.Machines.ColBuilder.c5024 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) := rfl
    rw [e1, e2, Specie.Block.DerivRest.Structural.col_unb _ _ _ _ 2963 (by omega) (by decide +kernel)]
    linarith
  · rw [if_neg hr]; ring

end Specie.Block.DerivRest.FirstDeleteCount

