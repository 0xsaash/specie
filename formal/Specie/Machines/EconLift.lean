import Specie.Machines.AuthorizationModP
import Specie.Machines.TxEconomics
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Economics lift: the tx-sums, conservation and floor-selector gates over the integers.

Derives `Specie.Machines.TxEconomics.EconSat` from the mod-p premises of `ModPremises`. The
generated `LiftTxSums` (output-count caps, count seeds and steps, sum seeds, tx-end count copies)
and `LiftCons` (the two conservation borrow gates) cover most gates. Hand lifts cover the 8
amount-sum steps, whose summand `sc0*sel*amount` on the next row is bounded only where the
selector is 1 (a delete, output or lock sc0 row; a register's amount limbs are 16-bit), and the
floor-selector chain OCM0 / SFLRW (`sflr_of_M`). The result `econ_of_M` feeds the block composition.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.EconLift

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Machines.LiftCore Specie.Machines.TxEconomics

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

theorem ts_ogc4_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.TxSums.ogc4 := by
  intro r hr
  have h := M.deriv.bsin_lo_step r hr
  simp only [Specie.Machines.DerivedRanges.g_bsin_lo_step, Specie.Extracted.TxSums.ogc4] at h
  simp only [Specie.Extracted.TxSums.ogc4]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 527 0 904264930 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 527 0 904264930 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide)
  have bs := (Specie.Machines.DerivedRanges.stxs_eq C B M.deriv (nextRow t.T r) hn).2
  have bd := B.b 2954 (by decide) (nextRow t.T r) hn
  have hamt : t.pp (nextRow t.T r) 0 = 1 → t.main (nextRow t.T r) c_DEL = 1 →
      0 ≤ t.main (nextRow t.T r) c_INO ∧ t.main (nextRow t.T r) c_INO ≤ 65535 := by
    intro h0 hd
    have oh := Specie.Machines.DerivedRanges.onehot C B M.deriv (nextRow t.T r) hn
    have r1 := b01_range (B.b 2955 (by decide) _ hn); have r2 := b01_range (B.b 2969 (by decide) _ hn)
    have r3 := b01_range (B.b 4374 (by decide) _ hn); have r4 := b01_range (B.b 4376 (by decide) _ hn)
    exact (Specie.Machines.DerivedRanges.amt16_of_sc0 C B M.deriv _ hn h0 (by omega)).1
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero]; omega
  · rcases bd with e | e
    · simp only [e0, e, one_mul, zero_mul, mul_zero, add_zero]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega
    · have := hamt e0 e; simp only [e0, e, one_mul, mul_one]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega

theorem ts_ogc5_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.TxSums.ogc5 := by
  intro r hr
  have h := M.deriv.bsin_hi_step r hr
  simp only [Specie.Machines.DerivedRanges.g_bsin_hi_step, Specie.Extracted.TxSums.ogc5] at h
  simp only [Specie.Extracted.TxSums.ogc5]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO_1
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 528 0 904264930 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 528 0 904264930 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide)
  have bs := (Specie.Machines.DerivedRanges.stxs_eq C B M.deriv (nextRow t.T r) hn).2
  have bd := B.b 2954 (by decide) (nextRow t.T r) hn
  have hamt : t.pp (nextRow t.T r) 0 = 1 → t.main (nextRow t.T r) c_DEL = 1 →
      0 ≤ t.main (nextRow t.T r) c_INO_1 ∧ t.main (nextRow t.T r) c_INO_1 ≤ 65535 := by
    intro h0 hd
    have oh := Specie.Machines.DerivedRanges.onehot C B M.deriv (nextRow t.T r) hn
    have r1 := b01_range (B.b 2955 (by decide) _ hn); have r2 := b01_range (B.b 2969 (by decide) _ hn)
    have r3 := b01_range (B.b 4374 (by decide) _ hn); have r4 := b01_range (B.b 4376 (by decide) _ hn)
    exact (Specie.Machines.DerivedRanges.amt16_of_sc0 C B M.deriv _ hn h0 (by omega)).2
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero]; omega
  · rcases bd with e | e
    · simp only [e0, e, one_mul, zero_mul, mul_zero, add_zero]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega
    · have := hamt e0 e; simp only [e0, e, one_mul, mul_one]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega

theorem ts_ogc6_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.TxSums.ogc6 := by
  intro r hr
  have h := M.deriv.bsout_lo_step r hr
  simp only [Specie.Machines.DerivedRanges.g_bsout_lo_step, Specie.Extracted.TxSums.ogc6] at h
  simp only [Specie.Extracted.TxSums.ogc6]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 529 0 904264930 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 529 0 904264930 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide)
  have bs := (Specie.Machines.DerivedRanges.stxs_eq C B M.deriv (nextRow t.T r) hn).2
  have hsel := Specie.Machines.DerivedRanges.bout_sel01 C B M.layout M.deriv (nextRow t.T r) hn
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero]; omega
  · rcases hsel with hs0 | ⟨hs1, hreg⟩
    · simp only [e0, hs0, one_mul, zero_mul, mul_zero, add_zero]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega
    · have := (Specie.Machines.DerivedRanges.amt16_of_sc0 C B M.deriv _ hn e0 hreg).1
      simp only [e0, hs1, one_mul, mul_one]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega

theorem ts_ogc7_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.TxSums.ogc7 := by
  intro r hr
  have h := M.deriv.bsout_hi_step r hr
  simp only [Specie.Machines.DerivedRanges.g_bsout_hi_step, Specie.Extracted.TxSums.ogc7] at h
  simp only [Specie.Extracted.TxSums.ogc7]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO_1
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 530 0 904264930 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 530 0 904264930 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide)
  have bs := (Specie.Machines.DerivedRanges.stxs_eq C B M.deriv (nextRow t.T r) hn).2
  have hsel := Specie.Machines.DerivedRanges.bout_sel01 C B M.layout M.deriv (nextRow t.T r) hn
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero]; omega
  · rcases hsel with hs0 | ⟨hs1, hreg⟩
    · simp only [e0, hs0, one_mul, zero_mul, mul_zero, add_zero]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega
    · have := (Specie.Machines.DerivedRanges.amt16_of_sc0 C B M.deriv _ hn e0 hreg).2
      simp only [e0, hs1, one_mul, mul_one]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega

theorem ts_ogc8_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.TxSums.ogc8 := by
  intro r hr
  have h := M.deriv.tsin_lo_step r hr
  simp only [Specie.Machines.DerivedRanges.g_tsin_lo_step, Specie.Extracted.TxSums.ogc8] at h
  simp only [Specie.Extracted.TxSums.ogc8]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 538 0 904264930 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 538 0 904264930 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide)
  have bs := (Specie.Machines.DerivedRanges.stxs_eq C B M.deriv (nextRow t.T r) hn).2
  have bd := B.b 2954 (by decide) (nextRow t.T r) hn
  have hamt : t.pp (nextRow t.T r) 0 = 1 → t.main (nextRow t.T r) c_DEL = 1 →
      0 ≤ t.main (nextRow t.T r) c_INO ∧ t.main (nextRow t.T r) c_INO ≤ 65535 := by
    intro h0 hd
    have oh := Specie.Machines.DerivedRanges.onehot C B M.deriv (nextRow t.T r) hn
    have r1 := b01_range (B.b 2955 (by decide) _ hn); have r2 := b01_range (B.b 2969 (by decide) _ hn)
    have r3 := b01_range (B.b 4374 (by decide) _ hn); have r4 := b01_range (B.b 4376 (by decide) _ hn)
    exact (Specie.Machines.DerivedRanges.amt16_of_sc0 C B M.deriv _ hn h0 (by omega)).1
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero]; omega
  · rcases bd with e | e
    · simp only [e0, e, one_mul, zero_mul, mul_zero, add_zero]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega
    · have := hamt e0 e; simp only [e0, e, one_mul, mul_one]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega

theorem ts_ogc9_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.TxSums.ogc9 := by
  intro r hr
  have h := M.deriv.tsin_hi_step r hr
  simp only [Specie.Machines.DerivedRanges.g_tsin_hi_step, Specie.Extracted.TxSums.ogc9] at h
  simp only [Specie.Extracted.TxSums.ogc9]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO_1
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 539 0 904264930 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 539 0 904264930 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide)
  have bs := (Specie.Machines.DerivedRanges.stxs_eq C B M.deriv (nextRow t.T r) hn).2
  have bd := B.b 2954 (by decide) (nextRow t.T r) hn
  have hamt : t.pp (nextRow t.T r) 0 = 1 → t.main (nextRow t.T r) c_DEL = 1 →
      0 ≤ t.main (nextRow t.T r) c_INO_1 ∧ t.main (nextRow t.T r) c_INO_1 ≤ 65535 := by
    intro h0 hd
    have oh := Specie.Machines.DerivedRanges.onehot C B M.deriv (nextRow t.T r) hn
    have r1 := b01_range (B.b 2955 (by decide) _ hn); have r2 := b01_range (B.b 2969 (by decide) _ hn)
    have r3 := b01_range (B.b 4374 (by decide) _ hn); have r4 := b01_range (B.b 4376 (by decide) _ hn)
    exact (Specie.Machines.DerivedRanges.amt16_of_sc0 C B M.deriv _ hn h0 (by omega)).2
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero]; omega
  · rcases bd with e | e
    · simp only [e0, e, one_mul, zero_mul, mul_zero, add_zero]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega
    · have := hamt e0 e; simp only [e0, e, one_mul, mul_one]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega

theorem ts_ogc10_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.TxSums.ogc10 := by
  intro r hr
  have h := M.deriv.tsout_lo_step r hr
  simp only [Specie.Machines.DerivedRanges.g_tsout_lo_step, Specie.Extracted.TxSums.ogc10] at h
  simp only [Specie.Extracted.TxSums.ogc10]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 540 0 904264930 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 540 0 904264930 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide)
  have bs := (Specie.Machines.DerivedRanges.stxs_eq C B M.deriv (nextRow t.T r) hn).2
  have hsel := Specie.Machines.DerivedRanges.out_sel01 C B M.layout M.deriv (nextRow t.T r) hn
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero]; omega
  · rcases hsel with hs0 | ⟨hs1, -, hreg⟩
    · simp only [e0, hs0, one_mul, zero_mul, mul_zero, add_zero]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega
    · have := (Specie.Machines.DerivedRanges.amt16_of_sc0 C B M.deriv _ hn e0 hreg).1
      simp only [e0, hs1, one_mul, mul_one]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega

theorem ts_ogc11_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.TxSums.ogc11 := by
  intro r hr
  have h := M.deriv.tsout_hi_step r hr
  simp only [Specie.Machines.DerivedRanges.g_tsout_hi_step, Specie.Extracted.TxSums.ogc11] at h
  simp only [Specie.Extracted.TxSums.ogc11]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO_1
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 541 0 904264930 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 541 0 904264930 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide)
  have bs := (Specie.Machines.DerivedRanges.stxs_eq C B M.deriv (nextRow t.T r) hn).2
  have hsel := Specie.Machines.DerivedRanges.out_sel01 C B M.layout M.deriv (nextRow t.T r) hn
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero]; omega
  · rcases hsel with hs0 | ⟨hs1, -, hreg⟩
    · simp only [e0, hs0, one_mul, zero_mul, mul_zero, add_zero]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega
    · have := (Specie.Machines.DerivedRanges.amt16_of_sc0 C B M.deriv _ hn e0 hreg).2
      simp only [e0, hs1, one_mul, mul_one]; rcases bs with f | f <;> (try simp only [f, mul_zero, mul_one, sub_zero, sub_self]) <;> omega

/-- OCM0 equals sc0 times OUT over the integers. -/
theorem ocm0_lift (M : ModPremises t segs h E P) : Sat t g_ocm0 := by
  intro r hr
  simp only [g_ocm0, Specie.Extracted.SlastOut.ogc50]
  have := (Specie.Machines.DerivedRanges.ocm0_eq (canon M) (bools M) M.layout M.deriv r hr).1
  linarith

/-- SFLRW equals OCM0 times the OR of PREVOUT and HASNEXT over the integers. -/
theorem sflrw_lift (M : ModPremises t segs h E P) : Sat t g_sflrw := by
  intro r hr
  have h := M.deriv.sflrw r hr
  simp only [Specie.Machines.DerivedRanges.g_sflrw, Specie.Extracted.SlastOut.ogc51] at h
  simp only [g_sflrw, Specie.Extracted.SlastOut.ogc51]
  have C := canon M; have B := bools M
  obtain ⟨he, ho⟩ := Specie.Machines.DerivedRanges.ocm0_eq C B M.layout M.deriv r hr
  have c := C.main r c_SFLRW
  rcases ho with o | o
  · rw [o] at h ⊢; simp only [zero_mul, sub_zero] at h ⊢
    exact lift1 C.prime h (by omega)
  · have hout : t.main r c_OUT ≠ 0 := by
      intro hz; rw [o, hz, mul_zero] at he; omega
    have hn := Specie.Machines.DerivedRanges.hasnext_out C B M.layout M.deriv M.hpos (hT M) (Specie.Machines.DerivedRanges.terminal_of_padded M.layout M.hpad) r hr hout
    have hp := Specie.Machines.DerivedRanges.prevout_bool C B M.layout M.deriv r hr
    rw [o] at h ⊢; simp only [one_mul] at h ⊢
    have hb := b01_range hn; have hb' := b01_range hp
    exact lift1 C.prime h (by rcases hn with e | e <;> rcases hp with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] <;> omega)

/-- The floor-selector chain gates hold over the integers. -/
theorem sflr_of_M (M : ModPremises t segs h E P) : SatAll t sflrGates := by
  intro g hg
  simp only [sflrGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ocm0_lift M
  · exact sflrw_lift M

/-- The economics gates hold over the integers, from the mod-p premises. -/
theorem econ_of_M (M : ModPremises t segs h E P) : EconSat t where
  sflr := sflr_of_M M
  sums := by
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ts_ogc8_lift M
    · exact ts_ogc9_lift M
    · exact ts_ogc10_lift M
    · exact ts_ogc11_lift M
    all_goals exact sat_tx_sums M _ (by simp [Specie.Gen.LiftTxSums.gates, Specie.Gen.LiftTxSums.gates0])
  counts := by
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact sat_tx_sums M _ (by simp [Specie.Gen.LiftTxSums.gates, Specie.Gen.LiftTxSums.gates0])
  lock_nout := sat_tx_sums M Specie.Extracted.TxSums.ogc0 (by simp [Specie.Gen.LiftTxSums.gates, Specie.Gen.LiftTxSums.gates0])
  reg_nout := sat_tx_sums M Specie.Extracted.TxSums.ogc1 (by simp [Specie.Gen.LiftTxSums.gates, Specie.Gen.LiftTxSums.gates0])
  cons_lo := sat_cons M Specie.Extracted.Cons.ogc2 (by simp [Specie.Gen.LiftCons.gates, Specie.Gen.LiftCons.gates0])
  cons_hi := sat_cons M Specie.Extracted.Cons.ogc3 (by simp [Specie.Gen.LiftCons.gates, Specie.Gen.LiftCons.gates0])

end Specie.Machines.EconLift
