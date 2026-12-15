import Specie.Machines.V1Authorization
import Specie.Gen.ExtractedHeadCounts
import Specie.Gen.ExtractedFeeCeilFull
import Specie.Machines.FeeCeilingSumLift
import Specie.Machines.LiftCore
import Specie.Gen.ExtractedExpiryFull
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Connects the signed head fields of a v1 transaction to what the circuit executes and enforces.
The v1 seed is `[DOM, n_in, n_out, fee_max_lo, fee_max_hi, expiry_lo, expiry_hi, 0^5]`, the W0F
head of the reset row. The theorems show:
  - n_in / n_out are the executed input/output counts at the tx end (HCNT carry, NIN, NOUT);
  - fee_max bounds the realized fee plus the security fee at the tx end (FMAX carry, 2-limb borrow);
  - expiry is at or after the block height H (public inputs 118/119), via a 2-limb borrow.
The bound is on FEE + SEC because the circuit compares fee_max to their sum.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Head

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Layout Specie.Machines.TxParse Specie.Machines.LockAuth

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

theorem nonneg_of_bool {x : Int} (h : x * (x - 1) = 0) : 0 ≤ x := by
  rcases mul_eq_zero.mp h with h0 | h1
  · rw [h0]
  · linarith

def hcGates : List Gate := [Specie.Extracted.HeadCounts.ogc0, Specie.Extracted.HeadCounts.ogc1, Specie.Extracted.HeadCounts.ogc4, Specie.Extracted.HeadCounts.ogc5, Specie.Extracted.HeadCounts.ogc2, Specie.Extracted.HeadCounts.ogc3]
def fdbGates : List Gate := [Specie.Extracted.FeeCeilFull.ogc81, Specie.Extracted.FeeCeilFull.ogc82, Specie.Extracted.FeeCeilFull.ogc83, Specie.Extracted.FeeCeilFull.ogc84, Specie.Extracted.FeeCeilFull.ogc85, Specie.Extracted.FeeCeilFull.ogc86, Specie.Extracted.FeeCeilFull.ogc87, Specie.Extracted.FeeCeilFull.ogc88, Specie.Extracted.FeeCeilFull.ogc89, Specie.Extracted.FeeCeilFull.ogc90, Specie.Extracted.FeeCeilFull.ogc91, Specie.Extracted.FeeCeilFull.ogc92, Specie.Extracted.FeeCeilFull.ogc93, Specie.Extracted.FeeCeilFull.ogc94, Specie.Extracted.FeeCeilFull.ogc95, Specie.Extracted.FeeCeilFull.ogc96, Specie.Extracted.FeeCeilFull.ogc97, Specie.Extracted.FeeCeilFull.ogc98, Specie.Extracted.FeeCeilFull.ogc99, Specie.Extracted.FeeCeilFull.ogc100, Specie.Extracted.FeeCeilFull.ogc101, Specie.Extracted.FeeCeilFull.ogc102, Specie.Extracted.FeeCeilFull.ogc103, Specie.Extracted.FeeCeilFull.ogc104, Specie.Extracted.FeeCeilFull.ogc105, Specie.Extracted.FeeCeilFull.ogc106, Specie.Extracted.FeeCeilFull.ogc107, Specie.Extracted.FeeCeilFull.ogc108, Specie.Extracted.FeeCeilFull.ogc109, Specie.Extracted.FeeCeilFull.ogc110, Specie.Extracted.FeeCeilFull.ogc111, Specie.Extracted.FeeCeilFull.ogc112]
/-- The four fee-ceiling gates that carry FMAX from the signed fee_max at the reset row to the tx end. -/
def fcCarryGates : List Gate := [Specie.Extracted.FeeCeilFull.ogc0, Specie.Extracted.FeeCeilFull.ogc1, Specie.Extracted.FeeCeilFull.ogc15, Specie.Extracted.FeeCeilFull.ogc16]
def edbGates : List Gate := [Specie.Extracted.ExpiryFull.ogc71, Specie.Extracted.ExpiryFull.ogc72, Specie.Extracted.ExpiryFull.ogc73, Specie.Extracted.ExpiryFull.ogc74, Specie.Extracted.ExpiryFull.ogc75, Specie.Extracted.ExpiryFull.ogc76, Specie.Extracted.ExpiryFull.ogc77, Specie.Extracted.ExpiryFull.ogc78, Specie.Extracted.ExpiryFull.ogc79, Specie.Extracted.ExpiryFull.ogc80, Specie.Extracted.ExpiryFull.ogc81, Specie.Extracted.ExpiryFull.ogc82, Specie.Extracted.ExpiryFull.ogc83, Specie.Extracted.ExpiryFull.ogc84, Specie.Extracted.ExpiryFull.ogc85, Specie.Extracted.ExpiryFull.ogc86, Specie.Extracted.ExpiryFull.ogc87, Specie.Extracted.ExpiryFull.ogc88, Specie.Extracted.ExpiryFull.ogc89, Specie.Extracted.ExpiryFull.ogc90, Specie.Extracted.ExpiryFull.ogc91, Specie.Extracted.ExpiryFull.ogc92, Specie.Extracted.ExpiryFull.ogc93, Specie.Extracted.ExpiryFull.ogc94, Specie.Extracted.ExpiryFull.ogc95, Specie.Extracted.ExpiryFull.ogc96, Specie.Extracted.ExpiryFull.ogc97, Specie.Extracted.ExpiryFull.ogc98, Specie.Extracted.ExpiryFull.ogc99, Specie.Extracted.ExpiryFull.ogc100, Specie.Extracted.ExpiryFull.ogc101, Specie.Extracted.ExpiryFull.ogc102]
def exGates : List Gate := [Specie.Extracted.ExpiryFull.ogc5, Specie.Extracted.ExpiryFull.ogc4, Specie.Extracted.ExpiryFull.ogc6]

/-- A column held by a reset-gated gate is constant from row a to row e when no reset lies in (a, e]. -/
theorem carry_const (c : Nat) (g : Gate) (hshape : ∀ l n lp np pub_ F L T, g l n lp np pub_ F L T = T * ((1 - n 3444) * (n c - l c)))
    (hs : Sat t g) (a e : Nat) (hae : a ≤ e) (heT : e < t.T) (hnorst : ∀ q, a < q → q ≤ e → t.main q c_SDIGRST = 0) :
    ∀ r, a ≤ r → r ≤ e → t.main r c = t.main a c := by
  intro r har hre
  induction r with
  | zero => have : a = 0 := by omega
            subst this; rfl
  | succ k ih =>
    by_cases hk : a ≤ k
    · have g' := hs.interior k (by omega); rw [hshape] at g'
      have hn := hnorst (k + 1) (by omega) hre
      rw [hn] at g'
      have : t.main (k + 1) c = t.main k c := by linarith
      rw [this]; exact ih hk (by omega)
    · have : a = k + 1 := by omega
      subst this; rfl

/-- The signed head's n_in / n_out equal the executed input / output counts at the tx end. -/
theorem signed_counts (hs : SatAll t hcGates) (a e : Nat) (hae : a ≤ e) (heT : e < t.T)
    (hrst : t.main a c_SDIGRST = 1) (hnorst : ∀ q, a < q → q ≤ e → t.main q c_SDIGRST = 0) (hend : t.main e c_STXEW = 1) :
    t.main e c_FEEG = t.main a c_W0F ∧ t.main e c_NOUT = t.main a c_W0F_1 := by
  have c0 := carry_const 5423 Specie.Extracted.HeadCounts.ogc0 (fun _ _ _ _ _ _ _ _ => rfl) (hs _ (by simp [hcGates])) a e hae heT hnorst e hae le_rfl
  have c1 := carry_const 5424 Specie.Extracted.HeadCounts.ogc1 (fun _ _ _ _ _ _ _ _ => rfl) (hs _ (by simp [hcGates])) a e hae heT hnorst e hae le_rfl
  have r0 := (hs Specie.Extracted.HeadCounts.ogc4 (by simp [hcGates])).row a (by omega); simp only [Specie.Extracted.HeadCounts.ogc4, hrst] at r0
  have r1 := (hs Specie.Extracted.HeadCounts.ogc5 (by simp [hcGates])).row a (by omega); simp only [Specie.Extracted.HeadCounts.ogc5, hrst] at r1
  have w0 := (hs Specie.Extracted.HeadCounts.ogc2 (by simp [hcGates])).row e heT; simp only [Specie.Extracted.HeadCounts.ogc2, hend] at w0
  have w1 := (hs Specie.Extracted.HeadCounts.ogc3 (by simp [hcGates])).row e heT; simp only [Specie.Extracted.HeadCounts.ogc3, hend] at w1
  constructor <;> linarith

/-- The signed fee_max is at least the realized fee plus the security fee at the tx end. -/
theorem signed_fee_ceiling (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t) (D : Specie.Machines.LiftCore.DRanges t)
    (hs : SatAll t fcCarryGates) (hm : Specie.Machines.LiftCore.SatAllModP t Specie.Machines.FeeCeilingSumLift.ceilGates)
    (a e : Nat) (hae : a ≤ e) (heT : e < t.T)
    (hrst : t.main a c_SDIGRST = 1) (hnorst : ∀ q, a < q → q ≤ e → t.main q c_SDIGRST = 0) (hend : t.main e c_STXEW = 1) :
    t.main e c_FMAX = t.main a c_W0F_2 ∧ t.main e c_FMAX_1 = t.main a c_W0F_3 ∧
    (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI)
      ≤ t.main a c_W0F_2 + 65536 * t.main a c_W0F_3 := by
  have c0 := carry_const 3960 Specie.Extracted.FeeCeilFull.ogc0 (fun _ _ _ _ _ _ _ _ => rfl) (hs _ (by simp [fcCarryGates])) a e hae heT hnorst e hae le_rfl
  have c1 := carry_const 3961 Specie.Extracted.FeeCeilFull.ogc1 (fun _ _ _ _ _ _ _ _ => rfl) (hs _ (by simp [fcCarryGates])) a e hae heT hnorst e hae le_rfl
  have r0 := (hs Specie.Extracted.FeeCeilFull.ogc15 (by simp [fcCarryGates])).row a (by omega); simp only [Specie.Extracted.FeeCeilFull.ogc15, hrst] at r0
  have r1 := (hs Specie.Extracted.FeeCeilFull.ogc16 (by simp [fcCarryGates])).row a (by omega); simp only [Specie.Extracted.FeeCeilFull.ogc16, hrst] at r1
  have e0 : t.main e c_FMAX = t.main a c_W0F_2 := by linarith
  have e1 : t.main e c_FMAX_1 = t.main a c_W0F_3 := by linarith
  refine ⟨e0, e1, ?_⟩
  have ceil := Specie.Machines.FeeCeilingSumLift.fee_ceiling_covers_sec C B D
    (hm Specie.Extracted.FeeCeilFull.ogc13 (by simp [Specie.Machines.FeeCeilingSumLift.ceilGates]))
    (hm Specie.Extracted.FeeCeilFull.ogc9 (by simp [Specie.Machines.FeeCeilingSumLift.ceilGates]))
    (hm Specie.Extracted.FeeCeilFull.oid_fsum_lo (by simp [Specie.Machines.FeeCeilingSumLift.ceilGates]))
    (hm Specie.Extracted.FeeCeilFull.oid_fsum_hi (by simp [Specie.Machines.FeeCeilingSumLift.ceilGates]))
    (hm Specie.Extracted.FeeCeilFull.ogc14 (by simp [Specie.Machines.FeeCeilingSumLift.ceilGates]))
    e heT hend
  linarith [ceil, e0, e1]

/-- The signed expiry (two 16-bit limbs) is at or after the block height H (public inputs 118/119). -/
theorem signed_expiry (hs : SatAll t exGates) (hb : SatAll t edbGates) (a : Nat) (hT : a < t.T) (hrst : t.main a c_SDIGRST = 1) :
    t.pub_ 118 + 65536 * t.pub_ 119 ≤ t.main a c_W0F_4 + 65536 * t.main a c_W0F_5 := by
  have glo := (hs Specie.Extracted.ExpiryFull.ogc5 (by simp [exGates])).row a hT; simp only [Specie.Extracted.ExpiryFull.ogc5, hrst] at glo
  have ghi := (hs Specie.Extracted.ExpiryFull.ogc4 (by simp [exGates])).row a hT; simp only [Specie.Extracted.ExpiryFull.ogc4, hrst] at ghi
  have gcb := (hs Specie.Extracted.ExpiryFull.ogc6 (by simp [exGates])).row a hT; simp only [Specie.Extracted.ExpiryFull.ogc6, hrst] at gcb
  set l := t.main a with hl
  set r := a
  have b0 : 0 ≤ l c_EDB := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc71 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc71] at this; linear_combination this)
  have b1 : 0 ≤ l c_EDB_1 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc72 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc72] at this; linear_combination this)
  have b2 : 0 ≤ l c_EDB_2 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc73 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc73] at this; linear_combination this)
  have b3 : 0 ≤ l c_EDB_3 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc74 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc74] at this; linear_combination this)
  have b4 : 0 ≤ l c_EDB_4 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc75 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc75] at this; linear_combination this)
  have b5 : 0 ≤ l c_EDB_5 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc76 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc76] at this; linear_combination this)
  have b6 : 0 ≤ l c_EDB_6 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc77 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc77] at this; linear_combination this)
  have b7 : 0 ≤ l c_EDB_7 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc78 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc78] at this; linear_combination this)
  have b8 : 0 ≤ l c_EDB_8 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc79 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc79] at this; linear_combination this)
  have b9 : 0 ≤ l c_EDB_9 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc80 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc80] at this; linear_combination this)
  have b10 : 0 ≤ l c_EDB_10 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc81 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc81] at this; linear_combination this)
  have b11 : 0 ≤ l c_EDB_11 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc82 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc82] at this; linear_combination this)
  have b12 : 0 ≤ l c_EDB_12 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc83 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc83] at this; linear_combination this)
  have b13 : 0 ≤ l c_EDB_13 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc84 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc84] at this; linear_combination this)
  have b14 : 0 ≤ l c_EDB_14 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc85 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc85] at this; linear_combination this)
  have b15 : 0 ≤ l c_EDB_15 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc86 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc86] at this; linear_combination this)
  have b16 : 0 ≤ l c_EDB_16 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc87 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc87] at this; linear_combination this)
  have b17 : 0 ≤ l c_EDB_17 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc88 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc88] at this; linear_combination this)
  have b18 : 0 ≤ l c_EDB_18 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc89 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc89] at this; linear_combination this)
  have b19 : 0 ≤ l c_EDB_19 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc90 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc90] at this; linear_combination this)
  have b20 : 0 ≤ l c_EDB_20 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc91 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc91] at this; linear_combination this)
  have b21 : 0 ≤ l c_EDB_21 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc92 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc92] at this; linear_combination this)
  have b22 : 0 ≤ l c_EDB_22 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc93 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc93] at this; linear_combination this)
  have b23 : 0 ≤ l c_EDB_23 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc94 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc94] at this; linear_combination this)
  have b24 : 0 ≤ l c_EDB_24 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc95 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc95] at this; linear_combination this)
  have b25 : 0 ≤ l c_EDB_25 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc96 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc96] at this; linear_combination this)
  have b26 : 0 ≤ l c_EDB_26 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc97 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc97] at this; linear_combination this)
  have b27 : 0 ≤ l c_EDB_27 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc98 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc98] at this; linear_combination this)
  have b28 : 0 ≤ l c_EDB_28 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc99 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc99] at this; linear_combination this)
  have b29 : 0 ≤ l c_EDB_29 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc100 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc100] at this; linear_combination this)
  have b30 : 0 ≤ l c_EDB_30 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc101 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc101] at this; linear_combination this)
  have b31 : 0 ≤ l c_EDB_31 := nonneg_of_bool (by have := (hb Specie.Extracted.ExpiryFull.ogc102 (by simp [edbGates])).row r hT; simp only [Specie.Extracted.ExpiryFull.ogc102] at this; linear_combination this)
  linarith [glo, ghi, gcb, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]

/-- For a v1 tx, the signed counts, fee_max and expiry are tied to execution, fee and block height. -/
theorem v1_head_fields (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (V : V1.V1Sat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t) (D : Specie.Machines.LiftCore.DRanges t)
    (hc : SatAll t hcGates) (hf : SatAll t fcCarryGates) (hm : Specie.Machines.LiftCore.SatAllModP t Specie.Machines.FeeCeilingSumLift.ceilGates)
    (hx : SatAll t exGates) (hxb : SatAll t edbGates)
    (hsl : ∀ r, r < t.T → t.main r c_SLF = 0 ∨ t.main r c_SLF = 1)
    (htx : SatAll t [Specie.Extracted.TxVersion.ogc53, Specie.Extracted.TxVersion.ogc72])
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hjeT : (je + 1) * h < t.T) :
    let a := j0 * h + 1; let e := (je + 1) * h - 1
    (t.main e c_FEEG = t.main a c_W0F ∧ t.main e c_NOUT = t.main a c_W0F_1)
    ∧ (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI)
        ≤ t.main a c_W0F_2 + 65536 * t.main a c_W0F_3
    ∧ t.pub_ 118 + 65536 * t.pub_ 119 ≤ t.main a c_W0F_4 + 65536 * t.main a c_W0F_5 := by
  intro a e
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hj0e : j0 * h + h ≤ je * h := by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ je by omega); have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega
  obtain ⟨hrst, _⟩ := V1.v1_reset_row L S hsl Sh hje hT
  have hend := (V1.v1_version L S Pn V htx Sh hje hT hjeT).1
  have hnorst : ∀ q, a < q → q ≤ e → t.main q c_SDIGRST = 0 := fun q h1 h3 =>
    (V1.v1_no_start_in_window L S Sh hje hT q h1 (by omega)).2
  refine ⟨signed_counts hc a e (by omega) (by omega) hrst hnorst hend, (signed_fee_ceiling C B D hf hm a e (by omega) (by omega) hrst hnorst hend).2.2,
    signed_expiry hx hxb a (by omega) hrst⟩

end Specie.Head
