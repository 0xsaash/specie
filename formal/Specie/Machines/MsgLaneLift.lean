import Specie.Machines.MsgLane
import Specie.Gen.MsgLaneNO
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols
import Specie.Machines.LemmasCore

/-!
Message-lane field lift: from modular to integer gate satisfaction.
From modular satisfaction of every lane gate (what a verified STARK gives: each gate is 0 mod p
on every row) and canonical cells (each element read in [0, p)), derive the integer facts
`MsgLane` consumes, `SatAll t laneGates`, and pass the inverse gadget through as the modular
fact `SatMod t ogc0`. One lemma per gate family; primality of p is the hypothesis `hp`.
  bool: x*(x-1); prodDiff: (a*b)*(x-y); prodVal: (a*b)*c; hold1m: TRANS*((1-a*b)*(x-y));
  trans: TRANS*((a*b)*(x-y)); recon: MLANES[0] = sum of lo bits + 2^16 * sum of hi bits
  (no wrap, since the sum is below p); pin: MWZ*low24 = 0.
`lane_lift` is the combined result, consumed by the lock-authorization premises.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace Specie.Machines.MsgLaneLift

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol Specie.Machines.LemmasCore
open Specie.Trace Specie.Extracted.MsgLane

/-- A 0/1 value is a canonical representative. -/
theorem b01_lt {x : Int} (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x < 2130706433 := by rcases h with rfl | rfl <;> norm_num

/-- Canonical cells plus the booleans that the lane's hold gate multiplies. -/
structure LaneCanon (t : Trace) : Prop where
  main : ∀ r c, 0 ≤ t.main r c ∧ t.main r c < 2130706433
  pp : ∀ r c, c ∈ [0, 33, 34, 35] → t.pp r c = 0 ∨ t.pp r c = 1
  stxsw01 : ∀ r, r < t.T → t.main r c_STXSW = 0 ∨ t.main r c_STXSW = 1
  sc0_01 : ∀ r, r < t.T → t.pp r 0 = 0 ∨ t.pp r 0 = 1

/-- Modular satisfaction of a gate list: each gate is 0 mod p on every row. -/
def SatModAll (t : Trace) (gs : List Gate) : Prop := ∀ g, g ∈ gs → Specie.Machines.MsgLane.SatMod t g
structure LaneMod (t : Trace) : Prop where
  inv : Specie.Machines.MsgLane.SatMod t ogc0
  bool_ : SatModAll t Specie.Machines.MsgLane.boolGates
  prodDiff : SatModAll t Specie.Machines.MsgLane.prodDiffGates
  prodVal : SatModAll t Specie.Machines.MsgLane.prodValGates
  hold1m : SatModAll t Specie.Machines.MsgLane.hold1mGates
  transProdDiff : SatModAll t Specie.Machines.MsgLane.transProdDiffGates
  recon : Specie.Machines.MsgLane.SatMod t ogc96
  pin : Specie.Machines.MsgLane.SatMod t ogc137
  zbool : Specie.Machines.MsgLane.SatMod t ogc138

/-- `LaneMod` without the 12 open load gates ogc84..ogc95 in the prodDiff family. -/
structure LaneModNO (t : Trace) : Prop where
  inv : Specie.Machines.MsgLane.SatMod t ogc0
  bool_ : SatModAll t Specie.Machines.MsgLane.boolGates
  prodDiffNO : SatModAll t Specie.Gen.MsgLaneNO.prodDiffGatesNO
  prodVal : SatModAll t Specie.Machines.MsgLane.prodValGates
  hold1m : SatModAll t Specie.Machines.MsgLane.hold1mGates
  transProdDiff : SatModAll t Specie.Machines.MsgLane.transProdDiffGates
  recon : Specie.Machines.MsgLane.SatMod t ogc96
  pin : Specie.Machines.MsgLane.SatMod t ogc137
  zbool : Specie.Machines.MsgLane.SatMod t ogc138

/-- The full modular facts imply the ones without the open gates. -/
theorem LaneMod.toNO_mem : ∀ g, g ∈ Specie.Gen.MsgLaneNO.prodDiffGatesNO → g ∈ Specie.Machines.MsgLane.prodDiffGates := by
  intro g hg
  simp only [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0, Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hg ⊢
  tauto

def LaneMod.toNO {t : Trace} (M : LaneMod t) : LaneModNO t where
  inv := M.inv
  bool_ := M.bool_
  prodDiffNO := fun g hg => M.prodDiff g (LaneMod.toNO_mem g hg)
  prodVal := M.prodVal
  hold1m := M.hold1m
  transProdDiff := M.transProdDiff
  recon := M.recon
  pin := M.pin
  zbool := M.zbool

theorem bool_of_le {x : Int} (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ 1 := by rcases h with h | h <;> omega
theorem dvd_of_mod {v : Int} (h : v % 2130706433 = 0) : ((2130706433 : ℕ) : Int) ∣ v := by
  push_cast; exact Int.dvd_of_emod_eq_zero h
theorem zero_of_dvd_canon {x : Int} (hx : 0 ≤ x ∧ x < 2130706433) (h : ((2130706433 : ℕ) : Int) ∣ x) : x = 0 :=
  Int.eq_zero_of_dvd_of_nonneg_of_lt hx.1 (by push_cast; omega) h
theorem diff_zero_of_dvd {x y : Int} (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : ((2130706433 : ℕ) : Int) ∣ x - y) : x - y = 0 :=
  Int.eq_zero_of_abs_lt_dvd h (by push_cast; rw [abs_lt]; omega)

theorem lift_bool (hp : Nat.Prime 2130706433) {x : Int} (hx : 0 ≤ x ∧ x < 2130706433)
    (h : (1 * x) * (x - 1) % 2130706433 = 0) : (1 * x) * (x - 1) = 0 := by
  simp only [one_mul] at h ⊢
  rcases Int.Prime.dvd_mul' hp (dvd_of_mod h) with h1 | h1
  · rw [zero_of_dvd_canon hx h1]; ring
  · have : x - 1 = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by push_cast; rw [abs_lt]; omega)
    rw [this]; ring
theorem lift_prod_diff (hp : Nat.Prime 2130706433) {a b x y : Int}
    (ha : 0 ≤ a ∧ a < 2130706433) (hb : 0 ≤ b ∧ b < 2130706433) (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : (a * b) * (x - y) % 2130706433 = 0) : (a * b) * (x - y) = 0 := by
  rcases Int.Prime.dvd_mul' hp (dvd_of_mod h) with h1 | h1
  · rcases Int.Prime.dvd_mul' hp h1 with h2 | h2
    · rw [zero_of_dvd_canon ha h2]; ring
    · rw [zero_of_dvd_canon hb h2]; ring
  · rw [diff_zero_of_dvd hx hy h1]; ring
theorem lift_prod_val (hp : Nat.Prime 2130706433) {a b c : Int}
    (ha : 0 ≤ a ∧ a < 2130706433) (hb : 0 ≤ b ∧ b < 2130706433) (hc : 0 ≤ c ∧ c < 2130706433)
    (h : (a * b) * c % 2130706433 = 0) : (a * b) * c = 0 := by
  rcases Int.Prime.dvd_mul' hp (dvd_of_mod h) with h1 | h1
  · rcases Int.Prime.dvd_mul' hp h1 with h2 | h2
    · rw [zero_of_dvd_canon ha h2]; ring
    · rw [zero_of_dvd_canon hb h2]; ring
  · rw [zero_of_dvd_canon hc h1]; ring
theorem lift_trans_prod_diff (hp : Nat.Prime 2130706433) {T a b x y : Int} (hT : T = 0 ∨ T = 1)
    (ha : 0 ≤ a ∧ a < 2130706433) (hb : 0 ≤ b ∧ b < 2130706433) (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : T * ((a * b) * (x - y)) % 2130706433 = 0) : T * ((a * b) * (x - y)) = 0 := by
  rcases hT with rfl | rfl
  · ring
  · simp only [one_mul] at h ⊢; exact lift_prod_diff hp ha hb hx hy h
theorem lift_hold1m (hp : Nat.Prime 2130706433) {T a b x y : Int} (hT : T = 0 ∨ T = 1) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : T * ((1 - a * b) * (x - y)) % 2130706433 = 0) : T * ((1 - a * b) * (x - y)) = 0 := by
  rcases hT with rfl | rfl
  · ring
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp only [mul_zero, zero_mul, sub_zero, one_mul] at h ⊢; rw [diff_zero_of_dvd hx hy (dvd_of_mod h)]
    · simp only [mul_one, zero_mul, sub_zero, one_mul] at h ⊢; rw [diff_zero_of_dvd hx hy (dvd_of_mod h)]
    · simp only [mul_zero, one_mul, sub_zero] at h ⊢; rw [diff_zero_of_dvd hx hy (dvd_of_mod h)]
    · ring

variable {t : Trace}

/-- Every MWLO/MWHI bit and MWZ is 0 or 1 over the integers. -/
theorem bits01 (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) (r : Nat) (hr : r < t.T) :
    (∀ k, k < 31 → t.main r (3690 + k) = 0 ∨ t.main r (3690 + k) = 1) ∧ (t.main r c_MWZ = 0 ∨ t.main r c_MWZ = 1) := by
  constructor
  · intro k hk
    have : ∀ g, g ∈ Specie.Machines.MsgLane.boolGates → g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r) % 2130706433 = 0 :=
      fun g hg => M.bool_ g hg r hr
    interval_cases k
    · have h := this ogc1 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc1] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO) h; linarith)
    · have h := this ogc2 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc2] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_1) h; linarith)
    · have h := this ogc3 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc3] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_2) h; linarith)
    · have h := this ogc4 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc4] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_3) h; linarith)
    · have h := this ogc5 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc5] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_4) h; linarith)
    · have h := this ogc6 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc6] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_5) h; linarith)
    · have h := this ogc7 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc7] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_6) h; linarith)
    · have h := this ogc8 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc8] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_7) h; linarith)
    · have h := this ogc9 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc9] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_8) h; linarith)
    · have h := this ogc10 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc10] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_9) h; linarith)
    · have h := this ogc11 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc11] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_10) h; linarith)
    · have h := this ogc12 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc12] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_11) h; linarith)
    · have h := this ogc13 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc13] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_12) h; linarith)
    · have h := this ogc14 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc14] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_13) h; linarith)
    · have h := this ogc15 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc15] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_14) h; linarith)
    · have h := this ogc16 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc16] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWLO_15) h; linarith)
    · have h := this ogc17 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc17] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI) h; linarith)
    · have h := this ogc18 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc18] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_1) h; linarith)
    · have h := this ogc19 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc19] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_2) h; linarith)
    · have h := this ogc20 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc20] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_3) h; linarith)
    · have h := this ogc21 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc21] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_4) h; linarith)
    · have h := this ogc22 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc22] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_5) h; linarith)
    · have h := this ogc23 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc23] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_6) h; linarith)
    · have h := this ogc24 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc24] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_7) h; linarith)
    · have h := this ogc25 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc25] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_8) h; linarith)
    · have h := this ogc26 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc26] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_9) h; linarith)
    · have h := this ogc27 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc27] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_10) h; linarith)
    · have h := this ogc28 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc28] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_11) h; linarith)
    · have h := this ogc29 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc29] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_12) h; linarith)
    · have h := this ogc30 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc30] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_13) h; linarith)
    · have h := this ogc31 (by simp [Specie.Machines.MsgLane.boolGates]); simp only [ogc31] at h; exact bool_of (by have := lift_bool hp (C.main r c_MWHI_14) h; linarith)
  · have h := M.zbool r hr; simp only [ogc138] at h
    have := lift_bool hp (C.main r c_MWZ) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h)
    exact bool_of (by linarith)

/-- The reconstruction gate lifts: both sides are below p and canonical, so equality is integral. -/
theorem lift_recon (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) (r : Nat) (hr : r < t.T) :
    ogc96 (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r) = 0 := by
  obtain ⟨hb, hz⟩ := bits01 hp C M r hr
  have hm := M.recon r hr; simp only [ogc96] at hm ⊢
  have b0 : 0 ≤ t.main r c_MWLO ∧ t.main r c_MWLO ≤ 1 := bool_of_le (hb 0 (by norm_num))
  have b1 : 0 ≤ t.main r c_MWLO_1 ∧ t.main r c_MWLO_1 ≤ 1 := bool_of_le (hb 1 (by norm_num))
  have b2 : 0 ≤ t.main r c_MWLO_2 ∧ t.main r c_MWLO_2 ≤ 1 := bool_of_le (hb 2 (by norm_num))
  have b3 : 0 ≤ t.main r c_MWLO_3 ∧ t.main r c_MWLO_3 ≤ 1 := bool_of_le (hb 3 (by norm_num))
  have b4 : 0 ≤ t.main r c_MWLO_4 ∧ t.main r c_MWLO_4 ≤ 1 := bool_of_le (hb 4 (by norm_num))
  have b5 : 0 ≤ t.main r c_MWLO_5 ∧ t.main r c_MWLO_5 ≤ 1 := bool_of_le (hb 5 (by norm_num))
  have b6 : 0 ≤ t.main r c_MWLO_6 ∧ t.main r c_MWLO_6 ≤ 1 := bool_of_le (hb 6 (by norm_num))
  have b7 : 0 ≤ t.main r c_MWLO_7 ∧ t.main r c_MWLO_7 ≤ 1 := bool_of_le (hb 7 (by norm_num))
  have b8 : 0 ≤ t.main r c_MWLO_8 ∧ t.main r c_MWLO_8 ≤ 1 := bool_of_le (hb 8 (by norm_num))
  have b9 : 0 ≤ t.main r c_MWLO_9 ∧ t.main r c_MWLO_9 ≤ 1 := bool_of_le (hb 9 (by norm_num))
  have b10 : 0 ≤ t.main r c_MWLO_10 ∧ t.main r c_MWLO_10 ≤ 1 := bool_of_le (hb 10 (by norm_num))
  have b11 : 0 ≤ t.main r c_MWLO_11 ∧ t.main r c_MWLO_11 ≤ 1 := bool_of_le (hb 11 (by norm_num))
  have b12 : 0 ≤ t.main r c_MWLO_12 ∧ t.main r c_MWLO_12 ≤ 1 := bool_of_le (hb 12 (by norm_num))
  have b13 : 0 ≤ t.main r c_MWLO_13 ∧ t.main r c_MWLO_13 ≤ 1 := bool_of_le (hb 13 (by norm_num))
  have b14 : 0 ≤ t.main r c_MWLO_14 ∧ t.main r c_MWLO_14 ≤ 1 := bool_of_le (hb 14 (by norm_num))
  have b15 : 0 ≤ t.main r c_MWLO_15 ∧ t.main r c_MWLO_15 ≤ 1 := bool_of_le (hb 15 (by norm_num))
  have b16 : 0 ≤ t.main r c_MWHI ∧ t.main r c_MWHI ≤ 1 := bool_of_le (hb 16 (by norm_num))
  have b17 : 0 ≤ t.main r c_MWHI_1 ∧ t.main r c_MWHI_1 ≤ 1 := bool_of_le (hb 17 (by norm_num))
  have b18 : 0 ≤ t.main r c_MWHI_2 ∧ t.main r c_MWHI_2 ≤ 1 := bool_of_le (hb 18 (by norm_num))
  have b19 : 0 ≤ t.main r c_MWHI_3 ∧ t.main r c_MWHI_3 ≤ 1 := bool_of_le (hb 19 (by norm_num))
  have b20 : 0 ≤ t.main r c_MWHI_4 ∧ t.main r c_MWHI_4 ≤ 1 := bool_of_le (hb 20 (by norm_num))
  have b21 : 0 ≤ t.main r c_MWHI_5 ∧ t.main r c_MWHI_5 ≤ 1 := bool_of_le (hb 21 (by norm_num))
  have b22 : 0 ≤ t.main r c_MWHI_6 ∧ t.main r c_MWHI_6 ≤ 1 := bool_of_le (hb 22 (by norm_num))
  have b23 : 0 ≤ t.main r c_MWHI_7 ∧ t.main r c_MWHI_7 ≤ 1 := bool_of_le (hb 23 (by norm_num))
  have b24 : 0 ≤ t.main r c_MWHI_8 ∧ t.main r c_MWHI_8 ≤ 1 := bool_of_le (hb 24 (by norm_num))
  have b25 : 0 ≤ t.main r c_MWHI_9 ∧ t.main r c_MWHI_9 ≤ 1 := bool_of_le (hb 25 (by norm_num))
  have b26 : 0 ≤ t.main r c_MWHI_10 ∧ t.main r c_MWHI_10 ≤ 1 := bool_of_le (hb 26 (by norm_num))
  have b27 : 0 ≤ t.main r c_MWHI_11 ∧ t.main r c_MWHI_11 ≤ 1 := bool_of_le (hb 27 (by norm_num))
  have b28 : 0 ≤ t.main r c_MWHI_12 ∧ t.main r c_MWHI_12 ≤ 1 := bool_of_le (hb 28 (by norm_num))
  have b29 : 0 ≤ t.main r c_MWHI_13 ∧ t.main r c_MWHI_13 ≤ 1 := bool_of_le (hb 29 (by norm_num))
  have b30 : 0 ≤ t.main r c_MWHI_14 ∧ t.main r c_MWHI_14 ≤ 1 := bool_of_le (hb 30 (by norm_num))
  have hlo : 0 ≤ Specie.Machines.MsgLane.lowWord t r ∧ Specie.Machines.MsgLane.lowWord t r < 65536 := by
    simp only [Specie.Machines.MsgLane.lowWord]; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2]
  have hhi : 0 ≤ Specie.Machines.MsgLane.hiWord t r ∧ Specie.Machines.MsgLane.hiWord t r < 32768 := by
    simp only [Specie.Machines.MsgLane.hiWord]; constructor <;> linarith [b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2, b24.1, b24.2, b25.1, b25.2, b26.1, b26.2, b27.1, b27.2, b28.1, b28.2, b29.1, b29.2, b30.1, b30.2]
  have hsum : Specie.Machines.MsgLane.lowWord t r + Specie.Machines.MsgLane.hiWord t r * 65536 < 2130706433 := by
    by_cases hall : t.main r c_MWHI_8 = 1 ∧ t.main r c_MWHI_9 = 1 ∧ t.main r c_MWHI_10 = 1 ∧ t.main r c_MWHI_11 = 1 ∧ t.main r c_MWHI_12 = 1 ∧ t.main r c_MWHI_13 = 1 ∧ t.main r c_MWHI_14 = 1
    · obtain ⟨h14, h15, h16, h17, h18, h19, h20⟩ := hall
      have g0 := M.inv r hr; simp only [ogc0] at g0
      have hz1 : t.main r c_MWZ = 1 := Specie.Machines.MsgLane.inverse_forces_flag g0 hz (by rw [h14, h15, h16, h17, h18, h19, h20]; norm_num)
      have gp := M.pin r hr; simp only [ogc137, hz1, one_mul] at gp
      have hlow24 := Int.eq_zero_of_abs_lt_dvd (dvd_of_mod gp) (by push_cast; rw [abs_lt]; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2])
      simp only [Specie.Machines.MsgLane.lowWord, Specie.Machines.MsgLane.hiWord]; rw [h14, h15, h16, h17, h18, h19, h20]; linarith [hlow24, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2]
    · simp only [not_and_or] at hall
      simp only [Specie.Machines.MsgLane.lowWord, Specie.Machines.MsgLane.hiWord]
      rcases hall with hj | hj | hj | hj | hj | hj | hj
      · have hz0 : t.main r c_MWHI_8 = 0 := by rcases hb 24 (by norm_num) with h | h; exact h; exact absurd h hj
        linarith [hz0, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2, b24.1, b24.2, b25.1, b25.2, b26.1, b26.2, b27.1, b27.2, b28.1, b28.2, b29.1, b29.2, b30.1, b30.2]
      · have hz0 : t.main r c_MWHI_9 = 0 := by rcases hb 25 (by norm_num) with h | h; exact h; exact absurd h hj
        linarith [hz0, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2, b24.1, b24.2, b25.1, b25.2, b26.1, b26.2, b27.1, b27.2, b28.1, b28.2, b29.1, b29.2, b30.1, b30.2]
      · have hz0 : t.main r c_MWHI_10 = 0 := by rcases hb 26 (by norm_num) with h | h; exact h; exact absurd h hj
        linarith [hz0, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2, b24.1, b24.2, b25.1, b25.2, b26.1, b26.2, b27.1, b27.2, b28.1, b28.2, b29.1, b29.2, b30.1, b30.2]
      · have hz0 : t.main r c_MWHI_11 = 0 := by rcases hb 27 (by norm_num) with h | h; exact h; exact absurd h hj
        linarith [hz0, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2, b24.1, b24.2, b25.1, b25.2, b26.1, b26.2, b27.1, b27.2, b28.1, b28.2, b29.1, b29.2, b30.1, b30.2]
      · have hz0 : t.main r c_MWHI_12 = 0 := by rcases hb 28 (by norm_num) with h | h; exact h; exact absurd h hj
        linarith [hz0, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2, b24.1, b24.2, b25.1, b25.2, b26.1, b26.2, b27.1, b27.2, b28.1, b28.2, b29.1, b29.2, b30.1, b30.2]
      · have hz0 : t.main r c_MWHI_13 = 0 := by rcases hb 29 (by norm_num) with h | h; exact h; exact absurd h hj
        linarith [hz0, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2, b24.1, b24.2, b25.1, b25.2, b26.1, b26.2, b27.1, b27.2, b28.1, b28.2, b29.1, b29.2, b30.1, b30.2]
      · have hz0 : t.main r c_MWHI_14 = 0 := by rcases hb 30 (by norm_num) with h | h; exact h; exact absurd h hj
        linarith [hz0, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2, b24.1, b24.2, b25.1, b25.2, b26.1, b26.2, b27.1, b27.2, b28.1, b28.2, b29.1, b29.2, b30.1, b30.2]
  have hM := C.main r c_MLANES
  have hdiff : t.main r c_MLANES - (Specie.Machines.MsgLane.lowWord t r + Specie.Machines.MsgLane.hiWord t r * 65536) = 0 := by
    have hm2 : (t.main r c_MLANES - (Specie.Machines.MsgLane.lowWord t r + Specie.Machines.MsgLane.hiWord t r * 65536)) % 2130706433 = 0 := by
      convert hm using 2 <;> first | rfl | (simp only [Specie.Machines.MsgLane.lowWord, Specie.Machines.MsgLane.hiWord]; ring)
    apply Int.eq_zero_of_abs_lt_dvd (dvd_of_mod hm2)
    push_cast; rw [abs_lt]; constructor <;> linarith [hlo.1, hhi.1]
  simp only [Specie.Machines.MsgLane.lowWord, Specie.Machines.MsgLane.hiWord] at hdiff; linear_combination hdiff

theorem lift_pin (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) (r : Nat) (hr : r < t.T) :
    ogc137 (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r) = 0 := by
  obtain ⟨hb, _⟩ := bits01 hp C M r hr
  have b0 : 0 ≤ t.main r c_MWLO ∧ t.main r c_MWLO ≤ 1 := bool_of_le (hb 0 (by norm_num))
  have b1 : 0 ≤ t.main r c_MWLO_1 ∧ t.main r c_MWLO_1 ≤ 1 := bool_of_le (hb 1 (by norm_num))
  have b2 : 0 ≤ t.main r c_MWLO_2 ∧ t.main r c_MWLO_2 ≤ 1 := bool_of_le (hb 2 (by norm_num))
  have b3 : 0 ≤ t.main r c_MWLO_3 ∧ t.main r c_MWLO_3 ≤ 1 := bool_of_le (hb 3 (by norm_num))
  have b4 : 0 ≤ t.main r c_MWLO_4 ∧ t.main r c_MWLO_4 ≤ 1 := bool_of_le (hb 4 (by norm_num))
  have b5 : 0 ≤ t.main r c_MWLO_5 ∧ t.main r c_MWLO_5 ≤ 1 := bool_of_le (hb 5 (by norm_num))
  have b6 : 0 ≤ t.main r c_MWLO_6 ∧ t.main r c_MWLO_6 ≤ 1 := bool_of_le (hb 6 (by norm_num))
  have b7 : 0 ≤ t.main r c_MWLO_7 ∧ t.main r c_MWLO_7 ≤ 1 := bool_of_le (hb 7 (by norm_num))
  have b8 : 0 ≤ t.main r c_MWLO_8 ∧ t.main r c_MWLO_8 ≤ 1 := bool_of_le (hb 8 (by norm_num))
  have b9 : 0 ≤ t.main r c_MWLO_9 ∧ t.main r c_MWLO_9 ≤ 1 := bool_of_le (hb 9 (by norm_num))
  have b10 : 0 ≤ t.main r c_MWLO_10 ∧ t.main r c_MWLO_10 ≤ 1 := bool_of_le (hb 10 (by norm_num))
  have b11 : 0 ≤ t.main r c_MWLO_11 ∧ t.main r c_MWLO_11 ≤ 1 := bool_of_le (hb 11 (by norm_num))
  have b12 : 0 ≤ t.main r c_MWLO_12 ∧ t.main r c_MWLO_12 ≤ 1 := bool_of_le (hb 12 (by norm_num))
  have b13 : 0 ≤ t.main r c_MWLO_13 ∧ t.main r c_MWLO_13 ≤ 1 := bool_of_le (hb 13 (by norm_num))
  have b14 : 0 ≤ t.main r c_MWLO_14 ∧ t.main r c_MWLO_14 ≤ 1 := bool_of_le (hb 14 (by norm_num))
  have b15 : 0 ≤ t.main r c_MWLO_15 ∧ t.main r c_MWLO_15 ≤ 1 := bool_of_le (hb 15 (by norm_num))
  have b16 : 0 ≤ t.main r c_MWHI ∧ t.main r c_MWHI ≤ 1 := bool_of_le (hb 16 (by norm_num))
  have b17 : 0 ≤ t.main r c_MWHI_1 ∧ t.main r c_MWHI_1 ≤ 1 := bool_of_le (hb 17 (by norm_num))
  have b18 : 0 ≤ t.main r c_MWHI_2 ∧ t.main r c_MWHI_2 ≤ 1 := bool_of_le (hb 18 (by norm_num))
  have b19 : 0 ≤ t.main r c_MWHI_3 ∧ t.main r c_MWHI_3 ≤ 1 := bool_of_le (hb 19 (by norm_num))
  have b20 : 0 ≤ t.main r c_MWHI_4 ∧ t.main r c_MWHI_4 ≤ 1 := bool_of_le (hb 20 (by norm_num))
  have b21 : 0 ≤ t.main r c_MWHI_5 ∧ t.main r c_MWHI_5 ≤ 1 := bool_of_le (hb 21 (by norm_num))
  have b22 : 0 ≤ t.main r c_MWHI_6 ∧ t.main r c_MWHI_6 ≤ 1 := bool_of_le (hb 22 (by norm_num))
  have b23 : 0 ≤ t.main r c_MWHI_7 ∧ t.main r c_MWHI_7 ≤ 1 := bool_of_le (hb 23 (by norm_num))
  have hm := M.pin r hr; simp only [ogc137] at hm ⊢
  rcases Int.Prime.dvd_mul' hp (dvd_of_mod hm) with h1 | h1
  · rw [zero_of_dvd_canon (C.main r c_MWZ) h1]; ring
  · have := Int.eq_zero_of_abs_lt_dvd h1 (by push_cast; rw [abs_lt]; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2, b20.1, b20.2, b21.1, b21.2, b22.1, b22.2, b23.1, b23.2])
    rw [this]; ring

theorem satAll_append {t : Trace} {a b : List Gate} (ha : SatAll t a) (hb : SatAll t b) : SatAll t (a ++ b) := by
  intro g hg; rcases List.mem_append.mp hg with h | h
  · exact ha g h
  · exact hb g h

theorem lift_bool_family (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) : SatAll t Specie.Machines.MsgLane.boolGates := by
  intro g hg
  simp only [Specie.Machines.MsgLane.boolGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro r hr; have h := M.bool_ ogc1 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc1] at h ⊢; exact lift_bool hp (C.main r c_MWLO) h
  · intro r hr; have h := M.bool_ ogc2 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc2] at h ⊢; exact lift_bool hp (C.main r c_MWLO_1) h
  · intro r hr; have h := M.bool_ ogc3 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc3] at h ⊢; exact lift_bool hp (C.main r c_MWLO_2) h
  · intro r hr; have h := M.bool_ ogc4 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc4] at h ⊢; exact lift_bool hp (C.main r c_MWLO_3) h
  · intro r hr; have h := M.bool_ ogc5 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc5] at h ⊢; exact lift_bool hp (C.main r c_MWLO_4) h
  · intro r hr; have h := M.bool_ ogc6 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc6] at h ⊢; exact lift_bool hp (C.main r c_MWLO_5) h
  · intro r hr; have h := M.bool_ ogc7 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc7] at h ⊢; exact lift_bool hp (C.main r c_MWLO_6) h
  · intro r hr; have h := M.bool_ ogc8 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc8] at h ⊢; exact lift_bool hp (C.main r c_MWLO_7) h
  · intro r hr; have h := M.bool_ ogc9 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc9] at h ⊢; exact lift_bool hp (C.main r c_MWLO_8) h
  · intro r hr; have h := M.bool_ ogc10 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc10] at h ⊢; exact lift_bool hp (C.main r c_MWLO_9) h
  · intro r hr; have h := M.bool_ ogc11 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc11] at h ⊢; exact lift_bool hp (C.main r c_MWLO_10) h
  · intro r hr; have h := M.bool_ ogc12 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc12] at h ⊢; exact lift_bool hp (C.main r c_MWLO_11) h
  · intro r hr; have h := M.bool_ ogc13 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc13] at h ⊢; exact lift_bool hp (C.main r c_MWLO_12) h
  · intro r hr; have h := M.bool_ ogc14 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc14] at h ⊢; exact lift_bool hp (C.main r c_MWLO_13) h
  · intro r hr; have h := M.bool_ ogc15 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc15] at h ⊢; exact lift_bool hp (C.main r c_MWLO_14) h
  · intro r hr; have h := M.bool_ ogc16 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc16] at h ⊢; exact lift_bool hp (C.main r c_MWLO_15) h
  · intro r hr; have h := M.bool_ ogc17 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc17] at h ⊢; exact lift_bool hp (C.main r c_MWHI) h
  · intro r hr; have h := M.bool_ ogc18 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc18] at h ⊢; exact lift_bool hp (C.main r c_MWHI_1) h
  · intro r hr; have h := M.bool_ ogc19 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc19] at h ⊢; exact lift_bool hp (C.main r c_MWHI_2) h
  · intro r hr; have h := M.bool_ ogc20 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc20] at h ⊢; exact lift_bool hp (C.main r c_MWHI_3) h
  · intro r hr; have h := M.bool_ ogc21 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc21] at h ⊢; exact lift_bool hp (C.main r c_MWHI_4) h
  · intro r hr; have h := M.bool_ ogc22 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc22] at h ⊢; exact lift_bool hp (C.main r c_MWHI_5) h
  · intro r hr; have h := M.bool_ ogc23 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc23] at h ⊢; exact lift_bool hp (C.main r c_MWHI_6) h
  · intro r hr; have h := M.bool_ ogc24 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc24] at h ⊢; exact lift_bool hp (C.main r c_MWHI_7) h
  · intro r hr; have h := M.bool_ ogc25 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc25] at h ⊢; exact lift_bool hp (C.main r c_MWHI_8) h
  · intro r hr; have h := M.bool_ ogc26 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc26] at h ⊢; exact lift_bool hp (C.main r c_MWHI_9) h
  · intro r hr; have h := M.bool_ ogc27 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc27] at h ⊢; exact lift_bool hp (C.main r c_MWHI_10) h
  · intro r hr; have h := M.bool_ ogc28 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc28] at h ⊢; exact lift_bool hp (C.main r c_MWHI_11) h
  · intro r hr; have h := M.bool_ ogc29 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc29] at h ⊢; exact lift_bool hp (C.main r c_MWHI_12) h
  · intro r hr; have h := M.bool_ ogc30 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc30] at h ⊢; exact lift_bool hp (C.main r c_MWHI_13) h
  · intro r hr; have h := M.bool_ ogc31 (by simp [Specie.Machines.MsgLane.boolGates]) r hr; simp only [ogc31] at h ⊢; exact lift_bool hp (C.main r c_MWHI_14) h

theorem lift_prodDiffA (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) : SatAll t Specie.Machines.MsgLane.prodDiffGatesA := by
  intro g hg
  simp only [Specie.Machines.MsgLane.prodDiffGatesA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro r hr; have h := M.prodDiffNO ogc32 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc32] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG) (C.main r c_TXMSG) h
  · intro r hr; have h := M.prodDiffNO ogc33 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc33] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_1) (C.main r c_TXMSG_1) h
  · intro r hr; have h := M.prodDiffNO ogc34 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc34] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_2) (C.main r c_TXMSG_2) h
  · intro r hr; have h := M.prodDiffNO ogc35 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc35] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_3) (C.main r c_TXMSG_3) h
  · intro r hr; have h := M.prodDiffNO ogc36 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc36] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_4) (C.main r c_TXMSG_4) h
  · intro r hr; have h := M.prodDiffNO ogc37 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc37] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_5) (C.main r c_TXMSG_5) h
  · intro r hr; have h := M.prodDiffNO ogc38 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc38] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_6) (C.main r c_TXMSG_6) h
  · intro r hr; have h := M.prodDiffNO ogc39 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc39] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_7) (C.main r c_TXMSG_7) h
  · intro r hr; have h := M.prodDiffNO ogc40 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc40] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_8) (C.main r c_TXMSG_8) h
  · intro r hr; have h := M.prodDiffNO ogc41 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc41] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_9) (C.main r c_TXMSG_9) h
  · intro r hr; have h := M.prodDiffNO ogc42 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc42] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_10) (C.main r c_TXMSG_10) h
  · intro r hr; have h := M.prodDiffNO ogc43 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc43] at h ⊢; exact lift_prod_diff hp (C.main r c_DCM0) (C.main r c_ISACT) (C.main r c_MSG_11) (C.main r c_TXMSG_11) h
  · intro r hr; have h := M.prodDiffNO ogc44 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc44] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG) (C.main r c_MSG) h
  · intro r hr; have h := M.prodDiffNO ogc45 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc45] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_1) (C.main r c_MSG_1) h
  · intro r hr; have h := M.prodDiffNO ogc46 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc46] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_2) (C.main r c_MSG_2) h
  · intro r hr; have h := M.prodDiffNO ogc47 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc47] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_3) (C.main r c_MSG_3) h
  · intro r hr; have h := M.prodDiffNO ogc48 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc48] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_4) (C.main r c_MSG_4) h
  · intro r hr; have h := M.prodDiffNO ogc49 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc49] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_5) (C.main r c_MSG_5) h
  · intro r hr; have h := M.prodDiffNO ogc50 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc50] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_6) (C.main r c_MSG_6) h
  · intro r hr; have h := M.prodDiffNO ogc51 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc51] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_7) (C.main r c_MSG_7) h
  · intro r hr; have h := M.prodDiffNO ogc52 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc52] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_8) (C.main r c_MSG_8) h
  · intro r hr; have h := M.prodDiffNO ogc53 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc53] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_9) (C.main r c_MSG_9) h
  · intro r hr; have h := M.prodDiffNO ogc54 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc54] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_10) (C.main r c_MSG_10) h
  · intro r hr; have h := M.prodDiffNO ogc55 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc55] at h ⊢; exact lift_prod_diff hp (C.main r c_STXSW) (b01_lt (C.pp r 0 (by decide))) (C.main r c_TXMSG_11) (C.main r c_MSG_11) h
  · intro r hr; have h := M.prodDiffNO ogc56 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc56] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES) (C.main r c_MEXP_191) h
  · intro r hr; have h := M.prodDiffNO ogc57 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Machines.MsgLane.prodDiffGatesA]) r hr; simp only [ogc57] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_1) (C.main r c_MEXP_192) h

theorem lift_prodDiffB0 (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) : SatAll t Specie.Gen.MsgLaneNO.prodDiffGatesB0 := by
  intro g hg
  simp only [Specie.Gen.MsgLaneNO.prodDiffGatesB0, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro r hr; have h := M.prodDiffNO ogc58 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc58] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_2) (C.main r c_MEXP_193) h
  · intro r hr; have h := M.prodDiffNO ogc59 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc59] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_3) (C.main r c_MEXP_194) h
  · intro r hr; have h := M.prodDiffNO ogc60 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc60] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_4) (C.main r c_MEXP_195) h
  · intro r hr; have h := M.prodDiffNO ogc61 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc61] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_5) (C.main r c_MEXP_196) h
  · intro r hr; have h := M.prodDiffNO ogc62 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc62] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_6) (C.main r c_MEXP_197) h
  · intro r hr; have h := M.prodDiffNO ogc63 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc63] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_7) (C.main r c_MEXP_198) h
  · intro r hr; have h := M.prodDiffNO ogc64 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc64] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_8) (C.main r c_MEXP_199) h
  · intro r hr; have h := M.prodDiffNO ogc65 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc65] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_9) (C.main r c_MEXP_200) h
  · intro r hr; have h := M.prodDiffNO ogc66 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc66] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_10) (C.main r c_MEXP_201) h
  · intro r hr; have h := M.prodDiffNO ogc67 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc67] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_11) (C.main r c_MEXP_202) h
  · intro r hr; have h := M.prodDiffNO ogc68 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc68] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_12) (C.main r c_MEXP_203) h
  · intro r hr; have h := M.prodDiffNO ogc69 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc69] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_13) (C.main r c_MEXP_204) h
  · intro r hr; have h := M.prodDiffNO ogc70 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc70] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_14) (C.main r c_MEXP_205) h
  · intro r hr; have h := M.prodDiffNO ogc71 (by simp [Specie.Gen.MsgLaneNO.prodDiffGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesB0]) r hr; simp only [ogc71] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MLANES_15) (C.main r c_MEXP_206) h

theorem lift_prodDiffOpen (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneMod t) : SatAll t [ogc84, ogc85, ogc86, ogc87, ogc88, ogc89, ogc90, ogc91, ogc92, ogc93, ogc94, ogc95] := by
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro r hr; have h := M.prodDiff ogc84 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc84] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC) (C.main r c_TXMSG) h
  · intro r hr; have h := M.prodDiff ogc85 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc85] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_1) (C.main r c_TXMSG_1) h
  · intro r hr; have h := M.prodDiff ogc86 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc86] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_2) (C.main r c_TXMSG_2) h
  · intro r hr; have h := M.prodDiff ogc87 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc87] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_3) (C.main r c_TXMSG_3) h
  · intro r hr; have h := M.prodDiff ogc88 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc88] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_4) (C.main r c_TXMSG_4) h
  · intro r hr; have h := M.prodDiff ogc89 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc89] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_5) (C.main r c_TXMSG_5) h
  · intro r hr; have h := M.prodDiff ogc90 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc90] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_6) (C.main r c_TXMSG_6) h
  · intro r hr; have h := M.prodDiff ogc91 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc91] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_7) (C.main r c_TXMSG_7) h
  · intro r hr; have h := M.prodDiff ogc92 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc92] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_8) (C.main r c_TXMSG_8) h
  · intro r hr; have h := M.prodDiff ogc93 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc93] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_9) (C.main r c_TXMSG_9) h
  · intro r hr; have h := M.prodDiff ogc94 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc94] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_10) (C.main r c_TXMSG_10) h
  · intro r hr; have h := M.prodDiff ogc95 (by simp [Specie.Machines.MsgLane.prodDiffGates, Specie.Machines.MsgLane.prodDiffGatesB]) r hr; simp only [ogc95] at h ⊢; exact lift_prod_diff hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 35 (by decide))) (C.main r c_MACC_11) (C.main r c_TXMSG_11) h

theorem lift_prodDiffB (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneMod t) : SatAll t Specie.Machines.MsgLane.prodDiffGatesB := by
  have h0 := lift_prodDiffB0 hp C (LaneMod.toNO M)
  have h1 := lift_prodDiffOpen hp C M
  exact satAll_append h0 h1

theorem lift_prodVal (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) : SatAll t Specie.Machines.MsgLane.prodValGates := by
  intro g hg
  simp only [Specie.Machines.MsgLane.prodValGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro r hr; have h := M.prodVal ogc72 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc72] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC) h
  · intro r hr; have h := M.prodVal ogc73 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc73] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_1) h
  · intro r hr; have h := M.prodVal ogc74 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc74] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_2) h
  · intro r hr; have h := M.prodVal ogc75 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc75] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_3) h
  · intro r hr; have h := M.prodVal ogc76 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc76] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_4) h
  · intro r hr; have h := M.prodVal ogc77 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc77] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_5) h
  · intro r hr; have h := M.prodVal ogc78 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc78] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_6) h
  · intro r hr; have h := M.prodVal ogc79 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc79] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_7) h
  · intro r hr; have h := M.prodVal ogc80 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc80] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_8) h
  · intro r hr; have h := M.prodVal ogc81 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc81] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_9) h
  · intro r hr; have h := M.prodVal ogc82 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc82] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_10) h
  · intro r hr; have h := M.prodVal ogc83 (by simp [Specie.Machines.MsgLane.prodValGates]) r hr; simp only [ogc83] at h ⊢; exact lift_prod_val hp (C.main r c_SLO_SEG) (b01_lt (C.pp r 33 (by decide))) (C.main r c_MACC_11) h

theorem lift_hold1m_family (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) : SatAll t Specie.Machines.MsgLane.hold1mGates := by
  intro g hg
  simp only [Specie.Machines.MsgLane.hold1mGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro r hr; have h := M.hold1m ogc97 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc97] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG) (C.main r c_TXMSG) h
  · intro r hr; have h := M.hold1m ogc98 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc98] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_1) (C.main r c_TXMSG_1) h
  · intro r hr; have h := M.hold1m ogc99 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc99] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_2) (C.main r c_TXMSG_2) h
  · intro r hr; have h := M.hold1m ogc100 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc100] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_3) (C.main r c_TXMSG_3) h
  · intro r hr; have h := M.hold1m ogc101 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc101] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_4) (C.main r c_TXMSG_4) h
  · intro r hr; have h := M.hold1m ogc102 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc102] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_5) (C.main r c_TXMSG_5) h
  · intro r hr; have h := M.hold1m ogc103 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc103] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_6) (C.main r c_TXMSG_6) h
  · intro r hr; have h := M.hold1m ogc104 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc104] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_7) (C.main r c_TXMSG_7) h
  · intro r hr; have h := M.hold1m ogc105 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc105] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_8) (C.main r c_TXMSG_8) h
  · intro r hr; have h := M.hold1m ogc106 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc106] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_9) (C.main r c_TXMSG_9) h
  · intro r hr; have h := M.hold1m ogc107 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc107] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_10) (C.main r c_TXMSG_10) h
  · intro r hr; have h := M.hold1m ogc108 (by simp [Specie.Machines.MsgLane.hold1mGates]) r hr; simp only [ogc108] at h ⊢; exact lift_hold1m hp (trans_01 t.T r) (C.stxsw01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.sc0_01 _ (by unfold nextRow; exact Nat.mod_lt _ (by omega))) (C.main (nextRow t.T r) c_TXMSG_11) (C.main r c_TXMSG_11) h

theorem lift_trans_family (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) : SatAll t Specie.Machines.MsgLane.transProdDiffGates := by
  intro g hg
  simp only [Specie.Machines.MsgLane.transProdDiffGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · intro r hr; have h := M.transProdDiff ogc124 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc124] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_15) ⟨le_refl 0, by norm_num⟩ h
  · intro r hr; have h := M.transProdDiff ogc109 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc109] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES) (C.main r c_MLANES_1) h
  · intro r hr; have h := M.transProdDiff ogc110 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc110] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_1) (C.main r c_MLANES_2) h
  · intro r hr; have h := M.transProdDiff ogc111 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc111] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_2) (C.main r c_MLANES_3) h
  · intro r hr; have h := M.transProdDiff ogc112 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc112] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_3) (C.main r c_MLANES_4) h
  · intro r hr; have h := M.transProdDiff ogc113 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc113] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_4) (C.main r c_MLANES_5) h
  · intro r hr; have h := M.transProdDiff ogc114 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc114] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_5) (C.main r c_MLANES_6) h
  · intro r hr; have h := M.transProdDiff ogc115 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc115] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_6) (C.main r c_MLANES_7) h
  · intro r hr; have h := M.transProdDiff ogc116 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc116] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_7) (C.main r c_MLANES_8) h
  · intro r hr; have h := M.transProdDiff ogc117 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc117] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_8) (C.main r c_MLANES_9) h
  · intro r hr; have h := M.transProdDiff ogc118 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc118] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_9) (C.main r c_MLANES_10) h
  · intro r hr; have h := M.transProdDiff ogc119 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc119] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_10) (C.main r c_MLANES_11) h
  · intro r hr; have h := M.transProdDiff ogc120 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc120] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_11) (C.main r c_MLANES_12) h
  · intro r hr; have h := M.transProdDiff ogc121 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc121] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_12) (C.main r c_MLANES_13) h
  · intro r hr; have h := M.transProdDiff ogc122 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc122] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_13) (C.main r c_MLANES_14) h
  · intro r hr; have h := M.transProdDiff ogc123 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc123] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MLANES_14) (C.main r c_MLANES_15) h
  · intro r hr; have h := M.transProdDiff ogc125 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc125] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC) (C.main r c_MFOLD_191) h
  · intro r hr; have h := M.transProdDiff ogc126 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc126] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_1) (C.main r c_MFOLD_192) h
  · intro r hr; have h := M.transProdDiff ogc127 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc127] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_2) (C.main r c_MFOLD_193) h
  · intro r hr; have h := M.transProdDiff ogc128 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc128] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_3) (C.main r c_MFOLD_194) h
  · intro r hr; have h := M.transProdDiff ogc129 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc129] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_4) (C.main r c_MFOLD_195) h
  · intro r hr; have h := M.transProdDiff ogc130 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc130] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_5) (C.main r c_MFOLD_196) h
  · intro r hr; have h := M.transProdDiff ogc131 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc131] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_6) (C.main r c_MFOLD_197) h
  · intro r hr; have h := M.transProdDiff ogc132 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc132] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_7) (C.main r c_MFOLD_198) h
  · intro r hr; have h := M.transProdDiff ogc133 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc133] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_8) (C.main r c_MFOLD_199) h
  · intro r hr; have h := M.transProdDiff ogc134 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc134] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_9) (C.main r c_MFOLD_200) h
  · intro r hr; have h := M.transProdDiff ogc135 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc135] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_10) (C.main r c_MFOLD_201) h
  · intro r hr; have h := M.transProdDiff ogc136 (by simp [Specie.Machines.MsgLane.transProdDiffGates]) r hr; simp only [ogc136] at h ⊢; exact lift_trans_prod_diff hp (trans_01 t.T r) (C.main r c_SLO_SEG) (b01_lt (C.pp r 34 (by decide))) (C.main (nextRow t.T r) c_MACC_11) (C.main r c_MFOLD_202) h
theorem lift_tail (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) : SatAll t [ogc96, ogc137, ogc138] := by
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact fun r hr => lift_recon hp C M r hr
  · exact fun r hr => lift_pin hp C M r hr
  · intro r hr; have h := M.zbool r hr; simp only [ogc138] at h ⊢
    have := lift_bool hp (C.main r c_MWZ) (by simpa [Specie.Machines.MsgLane.KOALA_P] using h); simpa using this

theorem lane_liftNO (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneModNO t) :
    SatAll t Specie.Gen.MsgLaneNO.laneGatesNO ∧ Specie.Machines.MsgLane.SatMod t ogc0 := by
  refine ⟨?_, M.inv⟩
  rw [Specie.Gen.MsgLaneNO.laneGatesNO, Specie.Gen.MsgLaneNO.prodDiffGatesNO]
  exact satAll_append (satAll_append (satAll_append (satAll_append (satAll_append (lift_bool_family hp C M)
    (satAll_append (lift_prodDiffA hp C M) (lift_prodDiffB0 hp C M))) (lift_prodVal hp C M)) (lift_hold1m_family hp C M))
    (lift_trans_family hp C M)) (lift_tail hp C M)

/-- Modular satisfaction with canonical cells gives the integer lane gates and modular inverse. -/
theorem lane_lift (hp : Nat.Prime 2130706433) (C : LaneCanon t) (M : LaneMod t) :
    SatAll t Specie.Machines.MsgLane.laneGates ∧ Specie.Machines.MsgLane.SatMod t ogc0 := by
  refine ⟨?_, M.inv⟩
  rw [Specie.Machines.MsgLane.laneGates, Specie.Machines.MsgLane.prodDiffGates]
  exact satAll_append (satAll_append (satAll_append (satAll_append (satAll_append (lift_bool_family hp C M.toNO)
    (satAll_append (lift_prodDiffA hp C M.toNO) (lift_prodDiffB hp C M))) (lift_prodVal hp C M.toNO)) (lift_hold1m_family hp C M.toNO))
    (lift_trans_family hp C M.toNO)) (lift_tail hp C M.toNO)

end Specie.Machines.MsgLaneLift
