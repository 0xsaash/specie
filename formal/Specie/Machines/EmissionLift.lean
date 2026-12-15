import Specie.Machines.KoalaLift
import Specie.Machines.AuthorizationModP
import Specie.Machines.CompositionEmission
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Emission and coinbase-sum lift over the integers.

Lifts `Composition.acbBindGates` and `Composition.emissionGates` from the mod-p premises
(`ModPremises.acb_bind_gates`, `emission_gates`, `emission_height`) through the generated
`LiftAcbBind` and `LiftEmission`. Three hand lifts cover what the generated ones cannot: the two
ACB accumulator steps, whose summand `sc0*(SCB + SCB2)*amount` on the next row is bounded only
where the selector is 1 (a coinbase sc0 row, whose amount limbs are 16-bit), and the height
tie, whose factor reads the height public-input combination `pub 118 + 65536*pub 119`, bounded
by the fold's height weld and the chain height being below p (the premise `hh`).
-/

set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Specie.Machines.EmissionLift

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Machines.LiftCore

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

theorem acb_step_lo_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.AcbBind.ogc0 := by
  intro r hr
  have h := M.deriv.acb_step_lo r hr
  simp only [Specie.Machines.DerivedRanges.g_acb_step_lo, Specie.Extracted.AcbBind.ogc0] at h
  simp only [Specie.Extracted.AcbBind.ogc0]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 531 0 131070 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 531 0 131070 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide); have p6 := C.pp01 (nextRow t.T r) 6 (by decide)
  have b6 := B.b 4608 (by decide) (nextRow t.T r) hn
  have hamt := fun h0 hsel => (Specie.Machines.DerivedRanges.cb_row_amt C B M.deriv (nextRow t.T r) hn h0 hsel).1
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, add_zero]; omega
  · rcases p6 with e6 | e6 <;> rcases b6 with e4 | e4
    · simp only [e0, e6, e4, add_zero, mul_zero, one_mul]; omega
    · have := hamt e0 (Or.inr e4); simp only [e0, e6, e4, zero_add, one_mul]; omega
    · have := hamt e0 (Or.inl e6); simp only [e0, e6, e4, add_zero, one_mul]; omega
    · have := hamt e0 (Or.inl e6); simp only [e0, e6, e4, one_mul]; omega

theorem acb_step_hi_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.AcbBind.ogc1 := by
  intro r hr
  have h := M.deriv.acb_step_hi r hr
  simp only [Specie.Machines.DerivedRanges.g_acb_step_hi, Specie.Extracted.AcbBind.ogc1] at h
  simp only [Specie.Extracted.AcbBind.ogc1]
  have C := canon M; have B := bools M; have D := dranges M
  have hsel_TRANS := trans_01 t.T r; have hselr_TRANS := b01_range hsel_TRANS
  have hn := nextRow_lt hr
  have ca := C.main (nextRow t.T r) c_INO_1
  obtain ⟨hlo_n, hhi_n⟩ := D.rg 532 0 131070 (by decide) (nextRow t.T r) hn
  obtain ⟨hlo_l, hhi_l⟩ := D.rg 532 0 131070 (by decide) r hr
  have p0 := C.pp01 (nextRow t.T r) 0 (by decide); have p6 := C.pp01 (nextRow t.T r) 6 (by decide)
  have b6 := B.b 4608 (by decide) (nextRow t.T r) hn
  have hamt := fun h0 hsel => (Specie.Machines.DerivedRanges.cb_row_amt C B M.deriv (nextRow t.T r) hn h0 hsel).2
  refine mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) h
  rcases p0 with e0 | e0
  · simp only [e0, zero_mul, add_zero]; omega
  · rcases p6 with e6 | e6 <;> rcases b6 with e4 | e4
    · simp only [e0, e6, e4, add_zero, mul_zero, one_mul]; omega
    · have := hamt e0 (Or.inr e4); simp only [e0, e6, e4, zero_add, one_mul]; omega
    · have := hamt e0 (Or.inl e6); simp only [e0, e6, e4, add_zero, one_mul]; omega
    · have := hamt e0 (Or.inl e6); simp only [e0, e6, e4, one_mul]; omega

/-- The coinbase identity over the integers, low limb: every term is bounded, so it is exact. -/
theorem acb_bind_lo_lift (M : ModPremises t segs h E P)
    (hsec : ∀ r, r < t.T → 0 ≤ t.main r c_ASEC ∧ t.main r c_ASEC ≤ 65535 * (segs : Int))
    (hsegs : (segs : Int) ≤ 13797) :
    Sat t Specie.Extracted.AcbBind.ogc4 := by
  intro r hr
  have gate := M.acb_cmp Specie.Extracted.AcbBind.ogc4 (by simp) r hr
  simp only [Specie.Extracted.AcbBind.ogc4] at gate ⊢
  have C := canon M; have B := bools M; have D := dranges M
  refine mul_liftable_gated C.prime (bounded_liftable _ (by
      rcases C.pp01 r 8 (by decide) with e | e <;> simp only [e] <;> omega))
    (fun hne => bounded_liftable _ ?_) gate
  have h8 : t.pp r 8 = 1 := by
    rcases C.pp01 r 8 (by decide) with e | e
    · exact absurd e hne
    · exact e
  have c5978 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc0 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc0] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5979 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc1 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc1] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_1) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_1) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5980 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc2 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc2] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_2) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_2) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5981 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc3 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc3] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_3) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_3) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5982 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc4 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc4] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_4) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_4) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5983 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc5 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc5] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_5) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_5) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5984 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc6 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc6] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_6) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_6) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5985 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc7 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc7] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_7) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_7) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5986 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc8 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc8] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_8) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_8) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5987 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc9 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc9] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_9) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_9) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5988 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc10 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc10] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_10) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_10) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5989 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc11 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc11] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_11) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_11) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  obtain ⟨a0, a1⟩ := D.rg 531 0 131070 (by decide) r hr
  obtain ⟨u0, u1⟩ := D.pubr 24 0 581876 (by decide)
  have active : r < segs*h := by
    by_contra hp
    have := M.layout.sfin_off r (by omega)
    omega
  obtain ⟨rl, rh⟩ := ReleaseFeeRanges.lo_range C B M.layout M.release_fee_range_gates hsegs r hr active
  obtain ⟨sl, sh⟩ := hsec r hr
  have hs : 0 ≤ t.main r c_STXEW * t.main r c_SEC_LO ∧ t.main r c_STXEW * t.main r c_SEC_LO ≤ 65535 := by
    rcases D.b01 2963 (by decide) r hr with e | e
    · simp only [e, zero_mul]; omega
    · obtain ⟨g1, g2⟩ := D.gr 5864 2963 0 65535 (by decide) r hr (by simp only [e]; omega)
      simp only [e, one_mul]; omega
  omega

/-- The coinbase identity over the integers, high limb: every term is bounded, so it is exact. -/
theorem acb_bind_hi_lift (M : ModPremises t segs h E P)
    (hsec : ∀ r, r < t.T → 0 ≤ t.main r c_ASEC_1 ∧ t.main r c_ASEC_1 ≤ 65535 * (segs : Int))
    (hsegs : (segs : Int) ≤ 13797) :
    Sat t Specie.Extracted.AcbBind.ogc5 := by
  intro r hr
  have gate := M.acb_cmp Specie.Extracted.AcbBind.ogc5 (by simp) r hr
  simp only [Specie.Extracted.AcbBind.ogc5] at gate ⊢
  have C := canon M; have B := bools M; have D := dranges M
  refine mul_liftable_gated C.prime (bounded_liftable _ (by
      rcases C.pp01 r 8 (by decide) with e | e <;> simp only [e] <;> omega))
    (fun hne => bounded_liftable _ ?_) gate
  have h8 : t.pp r 8 = 1 := by
    rcases C.pp01 r 8 (by decide) with e | e
    · exact absurd e hne
    · exact e
  have c5978 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc0 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc0] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5979 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc1 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc1] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_1) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_1) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5980 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc2 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc2] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_2) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_2) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5981 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc3 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc3] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_3) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_3) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5982 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc4 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc4] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_4) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_4) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5983 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc5 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc5] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_5) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_5) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5984 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc6 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc6] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_6) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_6) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5985 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc7 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc7] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_7) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_7) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5986 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc8 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc8] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_8) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_8) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5987 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc9 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc9] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_9) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_9) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5988 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc10 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc10] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_10) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_10) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  have c5989 := b01_range (Specie.Machines.LemmasCore.bool_of (by
    have g := M.carry_bools Specie.Extracted.CoinbaseCarry.ogc11 (by simp) r hr
    simp only [Specie.Extracted.CoinbaseCarry.ogc11] at g
    have hl := Specie.Lift.lift_gated_bool (t.pp r 8) (t.main r c_CBK2_11) (C.pp01 r 8 (by decide))
      (C.main r c_CBK2_11) g
    simp only [h8, Int.one_mul] at hl; exact hl))
  obtain ⟨a0, a1⟩ := D.rg 532 0 131070 (by decide) r hr
  obtain ⟨u0, u1⟩ := D.pubr 25 0 1517 (by decide)
  have active : r < segs*h := by
    by_contra hp
    have := M.layout.sfin_off r (by omega)
    omega
  obtain ⟨rl, rh⟩ := ReleaseFeeRanges.hi_range C B M.layout M.release_fee_range_gates hsegs r hr active
  obtain ⟨sl, sh⟩ := hsec r hr
  have hs : 0 ≤ t.main r c_STXEW * t.main r c_SEC_HI ∧ t.main r c_STXEW * t.main r c_SEC_HI ≤ 65535 := by
    rcases D.b01 2963 (by decide) r hr with e | e
    · simp only [e, zero_mul]; omega
    · obtain ⟨g1, g2⟩ := D.gr 5865 2963 0 65535 (by decide) r hr (by simp only [e]; omega)
      simp only [e, one_mul]; omega
  omega

/-- The coinbase-sum accumulator gates hold over the integers. -/
theorem acb_of_M (M : ModPremises t segs h E P)
    (hsl : ∀ r, r < t.T → 0 ≤ t.main r c_ASEC ∧ t.main r c_ASEC ≤ 65535 * (segs : Int))
    (hsh : ∀ r, r < t.T → 0 ≤ t.main r c_ASEC_1 ∧ t.main r c_ASEC_1 ≤ 65535 * (segs : Int))
    (hsegs : (segs : Int) ≤ 13797) : SatAll t Composition.acbBindGates := by
  intro g hg
  simp only [Composition.acbBindGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact acb_step_lo_lift M
    | exact acb_step_hi_lift M
    | exact acb_bind_lo_lift M hsl hsegs
    | exact acb_bind_hi_lift M hsh hsegs
    | exact sat_acb_bind M _ (by simp [Specie.Gen.LiftAcbBind.gates, Specie.Gen.LiftAcbBind.gates0])

/-- The non-terminal height tie holds over the integers, given the bounded height combination. -/
theorem emission_ogc2_lift (M : ModPremises t segs h E P)
    (hh : t.pub_ 118 + 65536 * t.pub_ 119 < 2130706433) :
    Sat t Specie.Extracted.Emission.ogc2 := by
  intro r hr
  have h := M.emission_cmp Specie.Extracted.Emission.ogc2 (by simp) r hr
  simp only [Specie.Extracted.Emission.ogc2] at h ⊢
  have C := canon M
  have u118 := C.pub 118; have u119 := C.pub 119
  have hterm := b01_range ((bools M).b 5793 (by decide) r hr)
  have b5766 := b01_range ((bools M).b 5766 (by decide) r hr)
  have b5767 := b01_range ((bools M).b 5767 (by decide) r hr)
  have b5768 := b01_range ((bools M).b 5768 (by decide) r hr)
  have b5769 := b01_range ((bools M).b 5769 (by decide) r hr)
  have b5770 := b01_range ((bools M).b 5770 (by decide) r hr)
  have b5771 := b01_range ((bools M).b 5771 (by decide) r hr)
  have b5772 := b01_range ((bools M).b 5772 (by decide) r hr)
  have b5773 := b01_range ((bools M).b 5773 (by decide) r hr)
  have b5774 := b01_range ((bools M).b 5774 (by decide) r hr)
  have b5775 := b01_range ((bools M).b 5775 (by decide) r hr)
  have b5776 := b01_range ((bools M).b 5776 (by decide) r hr)
  have b5777 := b01_range ((bools M).b 5777 (by decide) r hr)
  have b5778 := b01_range ((bools M).b 5778 (by decide) r hr)
  have b5779 := b01_range ((bools M).b 5779 (by decide) r hr)
  have b5780 := b01_range ((bools M).b 5780 (by decide) r hr)
  have b5781 := b01_range ((bools M).b 5781 (by decide) r hr)
  have b5782 := b01_range ((bools M).b 5782 (by decide) r hr)
  have b5783 := b01_range ((bools M).b 5783 (by decide) r hr)
  have b5784 := b01_range ((bools M).b 5784 (by decide) r hr)
  have b5785 := b01_range ((bools M).b 5785 (by decide) r hr)
  have b5786 := b01_range ((bools M).b 5786 (by decide) r hr)
  have b5787 := b01_range ((bools M).b 5787 (by decide) r hr)
  have b5788 := b01_range ((bools M).b 5788 (by decide) r hr)
  have b5789 := b01_range ((bools M).b 5789 (by decide) r hr)
  have b5790 := b01_range ((bools M).b 5790 (by decide) r hr)
  have b5791 := b01_range ((bools M).b 5791 (by decide) r hr)
  have b5792 := b01_range ((bools M).b 5792 (by decide) r hr)
  have b5793 := b01_range ((bools M).b 5793 (by decide) r hr)
  have b5794 := b01_range ((bools M).b 5794 (by decide) r hr)
  have b5795 := b01_range ((bools M).b 5795 (by decide) r hr)
  have b5796 := b01_range ((bools M).b 5796 (by decide) r hr)
  have b5797 := b01_range ((bools M).b 5797 (by decide) r hr)
  have b5798 := b01_range ((bools M).b 5798 (by decide) r hr)
  have b5799 := b01_range ((bools M).b 5799 (by decide) r hr)
  have b5800 := b01_range ((bools M).b 5800 (by decide) r hr)
  have b5801 := b01_range ((bools M).b 5801 (by decide) r hr)
  have b5802 := b01_range ((bools M).b 5802 (by decide) r hr)
  have b5803 := b01_range ((bools M).b 5803 (by decide) r hr)
  have b5804 := b01_range ((bools M).b 5804 (by decide) r hr)
  have b5805 := b01_range ((bools M).b 5805 (by decide) r hr)
  have b5806 := b01_range ((bools M).b 5806 (by decide) r hr)
  have b5807 := b01_range ((bools M).b 5807 (by decide) r hr)
  have b5808 := b01_range ((bools M).b 5808 (by decide) r hr)
  have b5809 := b01_range ((bools M).b 5809 (by decide) r hr)
  have b5810 := b01_range ((bools M).b 5810 (by decide) r hr)
  have b5811 := b01_range ((bools M).b 5811 (by decide) r hr)
  exact mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ (by omega)) h

/-- The terminal compare's low-limb gate holds over the integers. -/
theorem emission_ogc33_lift (M : ModPremises t segs h E P) (hlo : t.pub_ 118 < 65536) :
    Sat t Specie.Extracted.Emission.ogc33 := by
  intro r hr
  have h := M.emission_cmp Specie.Extracted.Emission.ogc33 (by simp) r hr
  simp only [Specie.Extracted.Emission.ogc33] at h ⊢
  have C := canon M
  have u118 := C.pub 118
  have hterm := b01_range ((bools M).b 5793 (by decide) r hr)
  have b5830 := b01_range ((bools M).b 5830 (by decide) r hr)
  have b5831 := b01_range ((bools M).b 5831 (by decide) r hr)
  have b5832 := b01_range ((bools M).b 5832 (by decide) r hr)
  have b5833 := b01_range ((bools M).b 5833 (by decide) r hr)
  have b5834 := b01_range ((bools M).b 5834 (by decide) r hr)
  have b5835 := b01_range ((bools M).b 5835 (by decide) r hr)
  have b5836 := b01_range ((bools M).b 5836 (by decide) r hr)
  have b5837 := b01_range ((bools M).b 5837 (by decide) r hr)
  have b5838 := b01_range ((bools M).b 5838 (by decide) r hr)
  have b5839 := b01_range ((bools M).b 5839 (by decide) r hr)
  have b5840 := b01_range ((bools M).b 5840 (by decide) r hr)
  have b5841 := b01_range ((bools M).b 5841 (by decide) r hr)
  have b5842 := b01_range ((bools M).b 5842 (by decide) r hr)
  have b5843 := b01_range ((bools M).b 5843 (by decide) r hr)
  have b5844 := b01_range ((bools M).b 5844 (by decide) r hr)
  have b5845 := b01_range ((bools M).b 5845 (by decide) r hr)
  have b5862 := b01_range ((bools M).b 5862 (by decide) r hr)
  have b5863 := b01_range ((bools M).b 5863 (by decide) r hr)
  exact mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ (by omega)) h

/-- The terminal compare's high-limb gate holds over the integers. -/
theorem emission_ogc32_lift (M : ModPremises t segs h E P) (hhi : t.pub_ 119 < 32768) :
    Sat t Specie.Extracted.Emission.ogc32 := by
  intro r hr
  have h := M.emission_cmp Specie.Extracted.Emission.ogc32 (by simp) r hr
  simp only [Specie.Extracted.Emission.ogc32] at h ⊢
  have C := canon M
  have u119 := C.pub 119
  have hterm := b01_range ((bools M).b 5793 (by decide) r hr)
  have b5846 := b01_range ((bools M).b 5846 (by decide) r hr)
  have b5847 := b01_range ((bools M).b 5847 (by decide) r hr)
  have b5848 := b01_range ((bools M).b 5848 (by decide) r hr)
  have b5849 := b01_range ((bools M).b 5849 (by decide) r hr)
  have b5850 := b01_range ((bools M).b 5850 (by decide) r hr)
  have b5851 := b01_range ((bools M).b 5851 (by decide) r hr)
  have b5852 := b01_range ((bools M).b 5852 (by decide) r hr)
  have b5853 := b01_range ((bools M).b 5853 (by decide) r hr)
  have b5854 := b01_range ((bools M).b 5854 (by decide) r hr)
  have b5855 := b01_range ((bools M).b 5855 (by decide) r hr)
  have b5856 := b01_range ((bools M).b 5856 (by decide) r hr)
  have b5857 := b01_range ((bools M).b 5857 (by decide) r hr)
  have b5858 := b01_range ((bools M).b 5858 (by decide) r hr)
  have b5859 := b01_range ((bools M).b 5859 (by decide) r hr)
  have b5860 := b01_range ((bools M).b 5860 (by decide) r hr)
  have b5861 := b01_range ((bools M).b 5861 (by decide) r hr)
  have b5862 := b01_range ((bools M).b 5862 (by decide) r hr)
  have b5863 := b01_range ((bools M).b 5863 (by decide) r hr)
  exact mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable _ (by omega)) h

/-- The security-fee rate division gate, low limb, holds over the integers. -/
theorem emission_ogc3_lift (M : ModPremises t segs h E P)
    (hiamt : ∀ r, r < t.T → t.main r c_STXEW ≠ 0 →
      0 ≤ t.main r c_IAMT ∧ t.main r c_IAMT ≤ 2097120) :
    Sat t Specie.Extracted.Emission.ogc3 := by
  intro r hr
  have h := M.emission_cmp Specie.Extracted.Emission.ogc3 (by simp) r hr
  simp only [Specie.Extracted.Emission.ogc3] at h ⊢
  have C := canon M
  refine mul_liftable_gated C.prime (bounded_liftable _ (by
      rcases (dranges M).b01 2963 (by decide) r hr with e | e <;> simp only [e] <;> omega))
    (fun hne => bounded_liftable _ ?_) h
  have e5766 := b01_range ((bools M).b 5766 (by decide) r hr)
  have e5767 := b01_range ((bools M).b 5767 (by decide) r hr)
  have e5768 := b01_range ((bools M).b 5768 (by decide) r hr)
  have e5769 := b01_range ((bools M).b 5769 (by decide) r hr)
  have e5770 := b01_range ((bools M).b 5770 (by decide) r hr)
  have e5771 := b01_range ((bools M).b 5771 (by decide) r hr)
  have e5772 := b01_range ((bools M).b 5772 (by decide) r hr)
  have e5773 := b01_range ((bools M).b 5773 (by decide) r hr)
  have e5774 := b01_range ((bools M).b 5774 (by decide) r hr)
  have e5775 := b01_range ((bools M).b 5775 (by decide) r hr)
  have e5776 := b01_range ((bools M).b 5776 (by decide) r hr)
  have e5777 := b01_range ((bools M).b 5777 (by decide) r hr)
  have e5778 := b01_range ((bools M).b 5778 (by decide) r hr)
  have e5779 := b01_range ((bools M).b 5779 (by decide) r hr)
  have e5780 := b01_range ((bools M).b 5780 (by decide) r hr)
  have e5781 := b01_range ((bools M).b 5781 (by decide) r hr)
  have e5782 := b01_range ((bools M).b 5782 (by decide) r hr)
  have e5783 := b01_range ((bools M).b 5783 (by decide) r hr)
  have e5784 := b01_range ((bools M).b 5784 (by decide) r hr)
  have e5785 := b01_range ((bools M).b 5785 (by decide) r hr)
  have e5786 := b01_range ((bools M).b 5786 (by decide) r hr)
  have e5787 := b01_range ((bools M).b 5787 (by decide) r hr)
  have e5788 := b01_range ((bools M).b 5788 (by decide) r hr)
  have e5789 := b01_range ((bools M).b 5789 (by decide) r hr)
  have e5790 := b01_range ((bools M).b 5790 (by decide) r hr)
  have e5791 := b01_range ((bools M).b 5791 (by decide) r hr)
  have e5792 := b01_range ((bools M).b 5792 (by decide) r hr)
  have e5793 := b01_range ((bools M).b 5793 (by decide) r hr)
  have hone := (sat_emission M Specie.Extracted.Emission.ogc0
    (by simp [Specie.Gen.LiftEmission.gates, Specie.Gen.LiftEmission.gates0, Specie.Gen.LiftEmission.gates1,
              Specie.Gen.LiftEmission.gates2, Specie.Gen.LiftEmission.gates3, Specie.Gen.LiftEmission.gates4,
              Specie.Gen.LiftEmission.gates5])).row r hr
  simp only [Specie.Extracted.Emission.ogc0] at hone
  have k5898 := b01_range ((bools M).b 5898 (by decide) r hr)
  have k5899 := b01_range ((bools M).b 5899 (by decide) r hr)
  have k5900 := b01_range ((bools M).b 5900 (by decide) r hr)
  have k5901 := b01_range ((bools M).b 5901 (by decide) r hr)
  have k5902 := b01_range ((bools M).b 5902 (by decide) r hr)
  have k5903 := b01_range ((bools M).b 5903 (by decide) r hr)
  have k5904 := b01_range ((bools M).b 5904 (by decide) r hr)
  have k5905 := b01_range ((bools M).b 5905 (by decide) r hr)
  have k5906 := b01_range ((bools M).b 5906 (by decide) r hr)
  have k5907 := b01_range ((bools M).b 5907 (by decide) r hr)
  have k5908 := b01_range ((bools M).b 5908 (by decide) r hr)
  have k5909 := b01_range ((bools M).b 5909 (by decide) r hr)
  have k5910 := b01_range ((bools M).b 5910 (by decide) r hr)
  have k5911 := b01_range ((bools M).b 5911 (by decide) r hr)
  have k5926 := b01_range ((bools M).b 5926 (by decide) r hr)
  have k5927 := b01_range ((bools M).b 5927 (by decide) r hr)
  have k5928 := b01_range ((bools M).b 5928 (by decide) r hr)
  have k5929 := b01_range ((bools M).b 5929 (by decide) r hr)
  have k5930 := b01_range ((bools M).b 5930 (by decide) r hr)
  have k5931 := b01_range ((bools M).b 5931 (by decide) r hr)
  have k5932 := b01_range ((bools M).b 5932 (by decide) r hr)
  have k5933 := b01_range ((bools M).b 5933 (by decide) r hr)
  have k5934 := b01_range ((bools M).b 5934 (by decide) r hr)
  have k5935 := b01_range ((bools M).b 5935 (by decide) r hr)
  have k5936 := b01_range ((bools M).b 5936 (by decide) r hr)
  have k5937 := b01_range ((bools M).b 5937 (by decide) r hr)
  have k5938 := b01_range ((bools M).b 5938 (by decide) r hr)
  have k5939 := b01_range ((bools M).b 5939 (by decide) r hr)
  have k5940 := b01_range ((bools M).b 5940 (by decide) r hr)
  obtain ⟨sl, sh⟩ := (dranges M).gr 5864 2963 0 65535 (by decide) r hr hne
  obtain ⟨il, ih⟩ := hiamt r hr hne
  have hrlo : 0 ≤ 0 + t.main r c_SECBASE * 4 + t.main r c_SECBASE_1 * 4 + t.main r c_SECBASE_2 * 4 + t.main r c_SECBASE_3 * 4 + t.main r c_SECBASE_4 * 4 + t.main r c_SECBASE_5 * 4 + t.main r c_SECBASE_6 * 4 + t.main r c_SECBASE_7 * 12 + t.main r c_SECBASE_8 * 16 + t.main r c_SECBASE_9 * 18 + t.main r c_SECBASE_10 * 19 + t.main r c_SECBASE_11 * 20 + t.main r c_SECBASE_12 * 20 + t.main r c_SECBASE_13 * 20 + t.main r c_SECBASE_14 * 20 + t.main r c_SECBASE_15 * 20 + t.main r c_SECBASE_16 * 20 + t.main r c_SECBASE_17 * 20 + t.main r c_SECBASE_18 * 20 + t.main r c_SECBASE_19 * 20 + t.main r c_SECBASE_20 * 20 + t.main r c_SECBASE_21 * 20 + t.main r c_SECBASE_22 * 20 + t.main r c_SECBASE_23 * 20 + t.main r c_SECBASE_24 * 20 + t.main r c_SECBASE_25 * 20 + t.main r c_SECBASE_26 * 20 + t.main r c_SECBASE_27 * 20 := by omega
  have hrhi : 0 + t.main r c_SECBASE * 4 + t.main r c_SECBASE_1 * 4 + t.main r c_SECBASE_2 * 4 + t.main r c_SECBASE_3 * 4 + t.main r c_SECBASE_4 * 4 + t.main r c_SECBASE_5 * 4 + t.main r c_SECBASE_6 * 4 + t.main r c_SECBASE_7 * 12 + t.main r c_SECBASE_8 * 16 + t.main r c_SECBASE_9 * 18 + t.main r c_SECBASE_10 * 19 + t.main r c_SECBASE_11 * 20 + t.main r c_SECBASE_12 * 20 + t.main r c_SECBASE_13 * 20 + t.main r c_SECBASE_14 * 20 + t.main r c_SECBASE_15 * 20 + t.main r c_SECBASE_16 * 20 + t.main r c_SECBASE_17 * 20 + t.main r c_SECBASE_18 * 20 + t.main r c_SECBASE_19 * 20 + t.main r c_SECBASE_20 * 20 + t.main r c_SECBASE_21 * 20 + t.main r c_SECBASE_22 * 20 + t.main r c_SECBASE_23 * 20 + t.main r c_SECBASE_24 * 20 + t.main r c_SECBASE_25 * 20 + t.main r c_SECBASE_26 * 20 + t.main r c_SECBASE_27 * 20 ≤ 20 := by omega
  have hp0 : 0 ≤ (0 + t.main r c_SECBASE * 4 + t.main r c_SECBASE_1 * 4 + t.main r c_SECBASE_2 * 4 + t.main r c_SECBASE_3 * 4 + t.main r c_SECBASE_4 * 4 + t.main r c_SECBASE_5 * 4 + t.main r c_SECBASE_6 * 4 + t.main r c_SECBASE_7 * 12 + t.main r c_SECBASE_8 * 16 + t.main r c_SECBASE_9 * 18 + t.main r c_SECBASE_10 * 19 + t.main r c_SECBASE_11 * 20 + t.main r c_SECBASE_12 * 20 + t.main r c_SECBASE_13 * 20 + t.main r c_SECBASE_14 * 20 + t.main r c_SECBASE_15 * 20 + t.main r c_SECBASE_16 * 20 + t.main r c_SECBASE_17 * 20 + t.main r c_SECBASE_18 * 20 + t.main r c_SECBASE_19 * 20 + t.main r c_SECBASE_20 * 20 + t.main r c_SECBASE_21 * 20 + t.main r c_SECBASE_22 * 20 + t.main r c_SECBASE_23 * 20 + t.main r c_SECBASE_24 * 20 + t.main r c_SECBASE_25 * 20 + t.main r c_SECBASE_26 * 20 + t.main r c_SECBASE_27 * 20) * t.main r c_IAMT := mul_nonneg hrlo il
  have hp1 : (0 + t.main r c_SECBASE * 4 + t.main r c_SECBASE_1 * 4 + t.main r c_SECBASE_2 * 4 + t.main r c_SECBASE_3 * 4 + t.main r c_SECBASE_4 * 4 + t.main r c_SECBASE_5 * 4 + t.main r c_SECBASE_6 * 4 + t.main r c_SECBASE_7 * 12 + t.main r c_SECBASE_8 * 16 + t.main r c_SECBASE_9 * 18 + t.main r c_SECBASE_10 * 19 + t.main r c_SECBASE_11 * 20 + t.main r c_SECBASE_12 * 20 + t.main r c_SECBASE_13 * 20 + t.main r c_SECBASE_14 * 20 + t.main r c_SECBASE_15 * 20 + t.main r c_SECBASE_16 * 20 + t.main r c_SECBASE_17 * 20 + t.main r c_SECBASE_18 * 20 + t.main r c_SECBASE_19 * 20 + t.main r c_SECBASE_20 * 20 + t.main r c_SECBASE_21 * 20 + t.main r c_SECBASE_22 * 20 + t.main r c_SECBASE_23 * 20 + t.main r c_SECBASE_24 * 20 + t.main r c_SECBASE_25 * 20 + t.main r c_SECBASE_26 * 20 + t.main r c_SECBASE_27 * 20) * t.main r c_IAMT ≤ 20 * 2097120 :=
    mul_le_mul hrhi ih il (by omega)
  omega

/-- The security-fee rate division gate, high limb, holds over the integers. -/
theorem emission_ogc4_lift (M : ModPremises t segs h E P)
    (hiamt : ∀ r, r < t.T → t.main r c_STXEW ≠ 0 →
      0 ≤ t.main r c_IAMT_1 ∧ t.main r c_IAMT_1 ≤ 2097120) :
    Sat t Specie.Extracted.Emission.ogc4 := by
  intro r hr
  have h := M.emission_cmp Specie.Extracted.Emission.ogc4 (by simp) r hr
  simp only [Specie.Extracted.Emission.ogc4] at h ⊢
  have C := canon M
  refine mul_liftable_gated C.prime (bounded_liftable _ (by
      rcases (dranges M).b01 2963 (by decide) r hr with e | e <;> simp only [e] <;> omega))
    (fun hne => bounded_liftable _ ?_) h
  have e5766 := b01_range ((bools M).b 5766 (by decide) r hr)
  have e5767 := b01_range ((bools M).b 5767 (by decide) r hr)
  have e5768 := b01_range ((bools M).b 5768 (by decide) r hr)
  have e5769 := b01_range ((bools M).b 5769 (by decide) r hr)
  have e5770 := b01_range ((bools M).b 5770 (by decide) r hr)
  have e5771 := b01_range ((bools M).b 5771 (by decide) r hr)
  have e5772 := b01_range ((bools M).b 5772 (by decide) r hr)
  have e5773 := b01_range ((bools M).b 5773 (by decide) r hr)
  have e5774 := b01_range ((bools M).b 5774 (by decide) r hr)
  have e5775 := b01_range ((bools M).b 5775 (by decide) r hr)
  have e5776 := b01_range ((bools M).b 5776 (by decide) r hr)
  have e5777 := b01_range ((bools M).b 5777 (by decide) r hr)
  have e5778 := b01_range ((bools M).b 5778 (by decide) r hr)
  have e5779 := b01_range ((bools M).b 5779 (by decide) r hr)
  have e5780 := b01_range ((bools M).b 5780 (by decide) r hr)
  have e5781 := b01_range ((bools M).b 5781 (by decide) r hr)
  have e5782 := b01_range ((bools M).b 5782 (by decide) r hr)
  have e5783 := b01_range ((bools M).b 5783 (by decide) r hr)
  have e5784 := b01_range ((bools M).b 5784 (by decide) r hr)
  have e5785 := b01_range ((bools M).b 5785 (by decide) r hr)
  have e5786 := b01_range ((bools M).b 5786 (by decide) r hr)
  have e5787 := b01_range ((bools M).b 5787 (by decide) r hr)
  have e5788 := b01_range ((bools M).b 5788 (by decide) r hr)
  have e5789 := b01_range ((bools M).b 5789 (by decide) r hr)
  have e5790 := b01_range ((bools M).b 5790 (by decide) r hr)
  have e5791 := b01_range ((bools M).b 5791 (by decide) r hr)
  have e5792 := b01_range ((bools M).b 5792 (by decide) r hr)
  have e5793 := b01_range ((bools M).b 5793 (by decide) r hr)
  have hone := (sat_emission M Specie.Extracted.Emission.ogc0
    (by simp [Specie.Gen.LiftEmission.gates, Specie.Gen.LiftEmission.gates0, Specie.Gen.LiftEmission.gates1,
              Specie.Gen.LiftEmission.gates2, Specie.Gen.LiftEmission.gates3, Specie.Gen.LiftEmission.gates4,
              Specie.Gen.LiftEmission.gates5])).row r hr
  simp only [Specie.Extracted.Emission.ogc0] at hone
  have k5926 := b01_range ((bools M).b 5926 (by decide) r hr)
  have k5927 := b01_range ((bools M).b 5927 (by decide) r hr)
  have k5928 := b01_range ((bools M).b 5928 (by decide) r hr)
  have k5929 := b01_range ((bools M).b 5929 (by decide) r hr)
  have k5930 := b01_range ((bools M).b 5930 (by decide) r hr)
  have k5931 := b01_range ((bools M).b 5931 (by decide) r hr)
  have k5932 := b01_range ((bools M).b 5932 (by decide) r hr)
  have k5933 := b01_range ((bools M).b 5933 (by decide) r hr)
  have k5934 := b01_range ((bools M).b 5934 (by decide) r hr)
  have k5935 := b01_range ((bools M).b 5935 (by decide) r hr)
  have k5936 := b01_range ((bools M).b 5936 (by decide) r hr)
  have k5937 := b01_range ((bools M).b 5937 (by decide) r hr)
  have k5938 := b01_range ((bools M).b 5938 (by decide) r hr)
  have k5939 := b01_range ((bools M).b 5939 (by decide) r hr)
  have k5940 := b01_range ((bools M).b 5940 (by decide) r hr)
  obtain ⟨sl, sh⟩ := (dranges M).gr 5865 2963 0 65535 (by decide) r hr hne
  obtain ⟨il, ih⟩ := hiamt r hr hne
  have hrlo : 0 ≤ 0 + t.main r c_SECBASE * 4 + t.main r c_SECBASE_1 * 4 + t.main r c_SECBASE_2 * 4 + t.main r c_SECBASE_3 * 4 + t.main r c_SECBASE_4 * 4 + t.main r c_SECBASE_5 * 4 + t.main r c_SECBASE_6 * 4 + t.main r c_SECBASE_7 * 12 + t.main r c_SECBASE_8 * 16 + t.main r c_SECBASE_9 * 18 + t.main r c_SECBASE_10 * 19 + t.main r c_SECBASE_11 * 20 + t.main r c_SECBASE_12 * 20 + t.main r c_SECBASE_13 * 20 + t.main r c_SECBASE_14 * 20 + t.main r c_SECBASE_15 * 20 + t.main r c_SECBASE_16 * 20 + t.main r c_SECBASE_17 * 20 + t.main r c_SECBASE_18 * 20 + t.main r c_SECBASE_19 * 20 + t.main r c_SECBASE_20 * 20 + t.main r c_SECBASE_21 * 20 + t.main r c_SECBASE_22 * 20 + t.main r c_SECBASE_23 * 20 + t.main r c_SECBASE_24 * 20 + t.main r c_SECBASE_25 * 20 + t.main r c_SECBASE_26 * 20 + t.main r c_SECBASE_27 * 20 := by omega
  have hrhi : 0 + t.main r c_SECBASE * 4 + t.main r c_SECBASE_1 * 4 + t.main r c_SECBASE_2 * 4 + t.main r c_SECBASE_3 * 4 + t.main r c_SECBASE_4 * 4 + t.main r c_SECBASE_5 * 4 + t.main r c_SECBASE_6 * 4 + t.main r c_SECBASE_7 * 12 + t.main r c_SECBASE_8 * 16 + t.main r c_SECBASE_9 * 18 + t.main r c_SECBASE_10 * 19 + t.main r c_SECBASE_11 * 20 + t.main r c_SECBASE_12 * 20 + t.main r c_SECBASE_13 * 20 + t.main r c_SECBASE_14 * 20 + t.main r c_SECBASE_15 * 20 + t.main r c_SECBASE_16 * 20 + t.main r c_SECBASE_17 * 20 + t.main r c_SECBASE_18 * 20 + t.main r c_SECBASE_19 * 20 + t.main r c_SECBASE_20 * 20 + t.main r c_SECBASE_21 * 20 + t.main r c_SECBASE_22 * 20 + t.main r c_SECBASE_23 * 20 + t.main r c_SECBASE_24 * 20 + t.main r c_SECBASE_25 * 20 + t.main r c_SECBASE_26 * 20 + t.main r c_SECBASE_27 * 20 ≤ 20 := by omega
  have hp0 : 0 ≤ (0 + t.main r c_SECBASE * 4 + t.main r c_SECBASE_1 * 4 + t.main r c_SECBASE_2 * 4 + t.main r c_SECBASE_3 * 4 + t.main r c_SECBASE_4 * 4 + t.main r c_SECBASE_5 * 4 + t.main r c_SECBASE_6 * 4 + t.main r c_SECBASE_7 * 12 + t.main r c_SECBASE_8 * 16 + t.main r c_SECBASE_9 * 18 + t.main r c_SECBASE_10 * 19 + t.main r c_SECBASE_11 * 20 + t.main r c_SECBASE_12 * 20 + t.main r c_SECBASE_13 * 20 + t.main r c_SECBASE_14 * 20 + t.main r c_SECBASE_15 * 20 + t.main r c_SECBASE_16 * 20 + t.main r c_SECBASE_17 * 20 + t.main r c_SECBASE_18 * 20 + t.main r c_SECBASE_19 * 20 + t.main r c_SECBASE_20 * 20 + t.main r c_SECBASE_21 * 20 + t.main r c_SECBASE_22 * 20 + t.main r c_SECBASE_23 * 20 + t.main r c_SECBASE_24 * 20 + t.main r c_SECBASE_25 * 20 + t.main r c_SECBASE_26 * 20 + t.main r c_SECBASE_27 * 20) * t.main r c_IAMT_1 := mul_nonneg hrlo il
  have hp1 : (0 + t.main r c_SECBASE * 4 + t.main r c_SECBASE_1 * 4 + t.main r c_SECBASE_2 * 4 + t.main r c_SECBASE_3 * 4 + t.main r c_SECBASE_4 * 4 + t.main r c_SECBASE_5 * 4 + t.main r c_SECBASE_6 * 4 + t.main r c_SECBASE_7 * 12 + t.main r c_SECBASE_8 * 16 + t.main r c_SECBASE_9 * 18 + t.main r c_SECBASE_10 * 19 + t.main r c_SECBASE_11 * 20 + t.main r c_SECBASE_12 * 20 + t.main r c_SECBASE_13 * 20 + t.main r c_SECBASE_14 * 20 + t.main r c_SECBASE_15 * 20 + t.main r c_SECBASE_16 * 20 + t.main r c_SECBASE_17 * 20 + t.main r c_SECBASE_18 * 20 + t.main r c_SECBASE_19 * 20 + t.main r c_SECBASE_20 * 20 + t.main r c_SECBASE_21 * 20 + t.main r c_SECBASE_22 * 20 + t.main r c_SECBASE_23 * 20 + t.main r c_SECBASE_24 * 20 + t.main r c_SECBASE_25 * 20 + t.main r c_SECBASE_26 * 20 + t.main r c_SECBASE_27 * 20) * t.main r c_IAMT_1 ≤ 20 * 2097120 :=
    mul_le_mul hrhi ih il (by omega)
  omega

/-- The emission gates hold over the integers, deriving the per-tx IAMT bounds from the premises. -/
theorem emission_of_M (M : ModPremises t segs h E P) (hh : t.pub_ 118 + 65536 * t.pub_ 119 < 2130706433)
    (hlo : t.pub_ 118 < 65536) (hhi : t.pub_ 119 < 32768) :
    SatAll t Composition.emissionGates := by
  have hiamt : ∀ r, r < t.T → t.main r c_STXEW ≠ 0 →
      (0 ≤ t.main r c_IAMT ∧ t.main r c_IAMT ≤ 2097120) ∧ (0 ≤ t.main r c_IAMT_1 ∧ t.main r c_IAMT_1 ≤ 2097120) :=
    fun r hr hne => Specie.Machines.DerivedRanges.tsin_at_stxe (canon M) (bools M) M.layout M.deriv M.hpos M.hH M.hT18
      M.h19 r hr hne
  have hiamt_lo : ∀ r, r < t.T → t.main r c_STXEW ≠ 0 → 0 ≤ t.main r c_IAMT ∧ t.main r c_IAMT ≤ 2097120 :=
    fun r hr hne => (hiamt r hr hne).1
  have hiamt_hi : ∀ r, r < t.T → t.main r c_STXEW ≠ 0 → 0 ≤ t.main r c_IAMT_1 ∧ t.main r c_IAMT_1 ≤ 2097120 :=
    fun r hr hne => (hiamt r hr hne).2
  intro g hg
  simp only [Composition.emissionGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact emission_ogc2_lift M hh
    | exact emission_ogc3_lift M hiamt_lo
    | exact emission_ogc4_lift M hiamt_hi
    | exact emission_ogc33_lift M hlo
    | exact emission_ogc32_lift M hhi
    | exact sat_emission M _ (by simp [Specie.Gen.LiftEmission.gates, Specie.Gen.LiftEmission.gates0, Specie.Gen.LiftEmission.gates1, Specie.Gen.LiftEmission.gates2, Specie.Gen.LiftEmission.gates3, Specie.Gen.LiftEmission.gates4, Specie.Gen.LiftEmission.gates5])

end Specie.Machines.EmissionLift
