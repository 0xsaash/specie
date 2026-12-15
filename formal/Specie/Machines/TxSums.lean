import Specie.Gen.ExtractedTxSums
import Specie.Gen.ExtractedConservation
import Specie.Machines.ExtractedConservationProof
import Specie.Gen.ExtractedFeeDeriv
import Specie.Machines.ExtractedFeeDerivProof
import Specie.Machines.TraceSemantics
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Tx sums: the per-transaction amount accumulators are sums of the segments' amount limbs.
From the machine-extracted tx_sums gates (first-row seeds and recurrences) this proves that the
input and output accumulators (IAMT, OSUM) are sums over the transaction's rows, and, with the
tx-end conservation gates, per-transaction conservation over the integers:
  sum of delete amounts = sum of output amounts + FEE + lock amount + registration fee.
It also proves the input and output counts, that the fee equals the derived fee rule, and that
the AIN / AOUT public inputs are the whole-block sums.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.TxSums

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Extracted.TxSums

variable {t : Trace}

/-- Row r's input contribution: sc0 * DEL * INO[i]. -/
def inAmt (t : Trace) (i r : Nat) : Int := t.pp r 0 * t.main r c_DEL * t.main r i
/-- Row r's output selector sc0 * (INS - SCB - SCB2 - SREL). -/
def outSel (t : Trace) (r : Nat) : Int := t.pp r 0 * (t.main r c_INS - t.pp r 6 - t.main r c_SCB2 - t.main r c_SRELW)
def outAmt (t : Trace) (i r : Nat) : Int := outSel t r * t.main r i
/-- A transaction reset point: sc0 * STXSW. -/
def reset (t : Trace) (r : Nat) : Int := t.pp r 0 * t.main r c_STXSW

def sumFrom (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => sumFrom f a m + (if a ≤ m then f m else 0)

theorem sumFrom_succ_of_le (f : Nat → Int) (a m : Nat) (h : a ≤ m) : sumFrom f a (m + 1) = sumFrom f a m + f m := by
  simp [sumFrom, h]
theorem sumFrom_le (f : Nat → Int) (a m : Nat) (h : m ≤ a) : sumFrom f a m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumFrom]; rw [ih (by omega)]; simp; omega

theorem iamt_step (hs : SatAll t [ogc8, ogc9]) (r : Nat) (hT : r + 1 < t.T) :
    t.main (r + 1) c_IAMT = t.main r c_IAMT + inAmt t 0 (r + 1) - reset t (r + 1) * t.main r c_IAMT ∧
    t.main (r + 1) c_IAMT_1 = t.main r c_IAMT_1 + inAmt t 1 (r + 1) - reset t (r + 1) * t.main r c_IAMT_1 := by
  have h4 := (hs ogc8 (by simp)).interior r hT; have h5 := (hs ogc9 (by simp)).interior r hT
  simp only [ogc8, ogc9] at h4 h5; simp only [inAmt, reset]; constructor <;> linarith
theorem osum_step (hs : SatAll t [ogc10, ogc11]) (r : Nat) (hT : r + 1 < t.T) :
    t.main (r + 1) c_OSUM = t.main r c_OSUM * (1 - reset t (r + 1)) + outAmt t 0 (r + 1) ∧
    t.main (r + 1) c_OSUM_1 = t.main r c_OSUM_1 * (1 - reset t (r + 1)) + outAmt t 1 (r + 1) := by
  have h6 := (hs ogc10 (by simp)).interior r hT; have h7 := (hs ogc11 (by simp)).interior r hT
  simp only [ogc10, ogc11] at h6 h7; simp only [outAmt, outSel, reset]; constructor <;> linarith
theorem seeds (hs : SatAll t [ogc20, ogc21, ogc22, ogc23]) (hT : 0 < t.T) (hsgen : t.pp 0 7 = 1) (hsc0 : t.pp 0 0 = 1) :
    t.main 0 538 = inAmt t 0 0 ∧ t.main 0 539 = inAmt t 1 0 ∧ t.main 0 540 = outAmt t 0 0 ∧ t.main 0 541 = outAmt t 1 0 := by
  have a := (hs ogc20 (by simp)).row 0 hT; have b := (hs ogc21 (by simp)).row 0 hT
  have c := (hs ogc22 (by simp)).row 0 hT; have d := (hs ogc23 (by simp)).row 0 hT
  simp only [ogc20, ogc21, ogc22, ogc23, hsgen] at a b c d; simp only [inAmt, outAmt, outSel, hsc0]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- IAMT and OSUM are the sums over the transaction's rows from a reset point. -/
theorem sums_from_reset (hs : SatAll t [ogc8, ogc9, ogc10, ogc11, ogc20, ogc21, ogc22, ogc23])
    (hsgen : t.pp 0 7 = 1) (hsc00 : t.pp 0 0 = 1)
    (a : Nat) (ha : reset t a = 1) :
    ∀ e, a ≤ e → e < t.T → (∀ q, a < q → q ≤ e → reset t q = 0) →
      t.main e c_IAMT = sumFrom (inAmt t 0) a (e + 1) ∧ t.main e c_IAMT_1 = sumFrom (inAmt t 1) a (e + 1) ∧
      t.main e c_OSUM = sumFrom (outAmt t 0) a (e + 1) ∧ t.main e c_OSUM_1 = sumFrom (outAmt t 1) a (e + 1) := by
  have sub1 : SatAll t [ogc8, ogc9] := fun g hg => hs g (by simp at hg; rcases hg with h | h <;> simp [h])
  have sub2 : SatAll t [ogc10, ogc11] := fun g hg => hs g (by simp at hg; rcases hg with h | h <;> simp [h])
  have sub3 : SatAll t [ogc20, ogc21, ogc22, ogc23] := fun g hg => hs g (by simp at hg; rcases hg with h | h | h | h <;> simp [h])
  intro e hae heT hnores
  induction e with
  | zero =>
    have : a = 0 := by omega
    subst this
    obtain ⟨s1, s2, s3, s4⟩ := seeds sub3 heT hsgen hsc00
    simp [sumFrom, s1, s2, s3, s4]
  | succ k ih =>
    obtain ⟨i1, i2⟩ := iamt_step sub1 k heT
    obtain ⟨o1, o2⟩ := osum_step sub2 k heT
    by_cases hk : a ≤ k
    · obtain ⟨p1, p2, p3, p4⟩ := ih hk (by omega) (fun q h1 h2 => hnores q h1 (by omega))
      have hz : reset t (k + 1) = 0 := hnores (k + 1) (by omega) le_rfl
      rw [hz] at i1 i2 o1 o2
      rw [sumFrom_succ_of_le _ _ _ (by omega : a ≤ k + 1)]
      rw [sumFrom_succ_of_le _ _ _ (by omega : a ≤ k + 1)]
      rw [sumFrom_succ_of_le _ _ _ (by omega : a ≤ k + 1)]
      rw [sumFrom_succ_of_le _ _ _ (by omega : a ≤ k + 1)]
      refine ⟨by rw [i1, p1]; ring, by rw [i2, p2]; ring, by rw [o1, p3]; ring, by rw [o2, p4]; ring⟩
    · have : a = k + 1 := by omega
      subst this
      rw [ha] at i1 i2 o1 o2
      rw [sumFrom_succ_of_le _ _ _ le_rfl, sumFrom_succ_of_le _ _ _ le_rfl, sumFrom_succ_of_le _ _ _ le_rfl, sumFrom_succ_of_le _ _ _ le_rfl]
      have z0 : ∀ f : Nat → Int, sumFrom f (k + 1) (k + 1) = 0 := fun f => sumFrom_le f _ _ le_rfl
      rw [z0, z0, z0, z0]
      refine ⟨by rw [i1]; ring, by rw [i2]; ring, by rw [o1]; ring, by rw [o2]; ring⟩

theorem tx_end_identity (hlo : Sat t Specie.Extracted.Cons.consBorrowLo) (hhi : Sat t Specie.Extracted.Cons.consBorrowHi)
    (e : Nat) (hT : e < t.T) (hend : t.main e c_STXEW = 1) :
    (t.main e c_IAMT + 65536 * t.main e c_IAMT_1) - (t.main e c_OSUM + 65536 * t.main e c_OSUM_1)
      = (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI) + t.main e c_STXLOCKW * (t.main e c_LKA + 65536 * t.main e c_LKA_1)
        + t.main e c_SRGTX * 210000 := by
  have a := hlo.row e hT; have b := hhi.row e hT
  simp only [Specie.Extracted.Cons.consBorrowLo, Specie.Extracted.Cons.consBorrowHi, Specie.Extracted.Cons.ogc2,
    Specie.Extracted.Cons.ogc3, hend] at a b
  linear_combination a + 65536 * b

/-- Per-transaction conservation over the integers, composed from the sums and the tx-end gates. -/
theorem tx_conservation (hs : SatAll t [ogc8, ogc9, ogc10, ogc11, ogc20, ogc21, ogc22, ogc23])
    (hlo : Sat t Specie.Extracted.Cons.consBorrowLo) (hhi : Sat t Specie.Extracted.Cons.consBorrowHi)
    (hsgen : t.pp 0 7 = 1) (hsc00 : t.pp 0 0 = 1)
    (a e : Nat) (ha : reset t a = 1) (hnores : ∀ q, a < q → q ≤ e → reset t q = 0) (hae : a ≤ e) (heT : e < t.T)
    (hend : t.main e c_STXEW = 1) :
    (sumFrom (inAmt t 0) a (e + 1) + 65536 * sumFrom (inAmt t 1) a (e + 1))
      = (sumFrom (outAmt t 0) a (e + 1) + 65536 * sumFrom (outAmt t 1) a (e + 1))
        + (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI) + t.main e c_STXLOCKW * (t.main e c_LKA + 65536 * t.main e c_LKA_1)
        + t.main e c_SRGTX * 210000 := by
  obtain ⟨p1, p2, p3, p4⟩ := sums_from_reset hs hsgen hsc00 a ha e hae heT hnores
  have h := tx_end_identity hlo hhi e heT hend
  rw [p1, p2, p3, p4] at h; linarith

def inCnt (t : Trace) (r : Nat) : Int := t.pp r 0 * t.main r c_DEL
theorem nin_step (hs : Sat t ogc2) (r : Nat) (hT : r + 1 < t.T) :
    t.main (r + 1) c_FEEG = t.main r c_FEEG + inCnt t (r + 1) - reset t (r + 1) * t.main r c_FEEG := by
  have h := hs.interior r hT; simp only [ogc2] at h; simp only [inCnt, reset]; linarith
theorem nout_step (hs : Sat t ogc3) (r : Nat) (hT : r + 1 < t.T) :
    t.main (r + 1) c_NOUT = t.main r c_NOUT * (1 - reset t (r + 1)) + outSel t (r + 1) := by
  have h := hs.interior r hT; simp only [ogc3] at h; simp only [outSel, reset]; linarith
theorem count_seeds (hs : SatAll t [ogc14, ogc15]) (hT : 0 < t.T) (hsgen : t.pp 0 7 = 1) (hsc0 : t.pp 0 0 = 1) :
    t.main 0 4827 = inCnt t 0 ∧ t.main 0 4828 = outSel t 0 := by
  have a := (hs ogc14 (by simp)).row 0 hT; have b := (hs ogc15 (by simp)).row 0 hT
  simp only [ogc14, ogc15, hsgen] at a b; simp only [inCnt, outSel, hsc0]; constructor <;> linarith

/-- NIN and NOUT are the transaction's delete and output segment counts. -/
theorem counts_from_reset (hs : SatAll t [ogc2, ogc3, ogc14, ogc15]) (hsgen : t.pp 0 7 = 1) (hsc00 : t.pp 0 0 = 1)
    (a : Nat) (ha : reset t a = 1) :
    ∀ e, a ≤ e → e < t.T → (∀ q, a < q → q ≤ e → reset t q = 0) →
      t.main e c_FEEG = sumFrom (inCnt t) a (e + 1) ∧ t.main e c_NOUT = sumFrom (outSel t) a (e + 1) := by
  intro e hae heT hnores
  induction e with
  | zero =>
    have : a = 0 := by omega
    subst this
    obtain ⟨s1, s2⟩ := count_seeds (fun g hg => hs g (by simp at hg; rcases hg with h | h <;> simp [h])) heT hsgen hsc00
    simp [sumFrom, s1, s2]
  | succ k ih =>
    have i1 := nin_step (hs ogc2 (by simp)) k heT
    have o1 := nout_step (hs ogc3 (by simp)) k heT
    by_cases hk : a ≤ k
    · obtain ⟨p1, p2⟩ := ih hk (by omega) (fun q h1 h2 => hnores q h1 (by omega))
      have hz : reset t (k + 1) = 0 := hnores (k + 1) (by omega) le_rfl
      rw [hz] at i1 o1
      rw [sumFrom_succ_of_le _ _ _ (by omega : a ≤ k + 1), sumFrom_succ_of_le _ _ _ (by omega : a ≤ k + 1)]
      exact ⟨by rw [i1, p1]; ring, by rw [o1, p2]; ring⟩
    · have : a = k + 1 := by omega
      subst this
      rw [ha] at i1 o1
      rw [sumFrom_succ_of_le _ _ _ le_rfl, sumFrom_succ_of_le _ _ _ le_rfl]
      have z0 : ∀ f : Nat → Int, sumFrom f (k + 1) (k + 1) = 0 := fun f => sumFrom_le f _ _ le_rfl
      rw [z0, z0]
      exact ⟨by rw [i1]; ring, by rw [o1]; ring⟩

def feeDerivGates : List Gate := [Specie.Extracted.FeeDeriv.ogc0, Specie.Extracted.FeeDeriv.ogc1, Specie.Extracted.FeeDeriv.ogc2, Specie.Extracted.FeeDeriv.ogc3, Specie.Extracted.FeeDeriv.ogc4, Specie.Extracted.FeeDeriv.ogc5, Specie.Extracted.FeeDeriv.ogc6, Specie.Extracted.FeeDeriv.ogc25, Specie.Extracted.FeeDeriv.ogc26, Specie.Extracted.FeeDeriv.ogc27, Specie.Extracted.FeeDeriv.ogc28, Specie.Extracted.FeeDeriv.ogc29, Specie.Extracted.FeeDeriv.ogc30, Specie.Extracted.FeeDeriv.ogc31, Specie.Extracted.FeeDeriv.ogc32, Specie.Extracted.FeeDeriv.ogc33, Specie.Extracted.FeeDeriv.ogc34, Specie.Extracted.FeeDeriv.ogc35, Specie.Extracted.FeeDeriv.ogc36, Specie.Extracted.FeeDeriv.ogc37, Specie.Extracted.FeeDeriv.ogc38, Specie.Extracted.FeeDeriv.ogc39, Specie.Extracted.FeeDeriv.ogc40, Specie.Extracted.FeeDeriv.ogc41, Specie.Extracted.FeeDeriv.ogc42, Specie.Extracted.FeeDeriv.ogc43, Specie.Extracted.FeeDeriv.ogc44, Specie.Extracted.FeeDeriv.ogc45, Specie.Extracted.FeeDeriv.ogc46, Specie.Extracted.FeeDeriv.ogc47, Specie.Extracted.FeeDeriv.ogc48, Specie.Extracted.FeeDeriv.ogc49, Specie.Extracted.FeeDeriv.ogc50]

/-- The tx-end fee cells equal the derived fee floor(baseFee * vsize / 7527) of the counted shape. -/
theorem derived_fee_cells (hf : SatAll t feeDerivGates) (e : Nat) (heT : e < t.T) (hend : t.main e c_STXEW = 1)
    (hnn : 0 ≤ (t.pub_ 90 + 65536 * t.pub_ 91) * ((t.main e c_VW0 + t.main e c_VW0_1 * 2 + t.main e c_VW0_2 * 4 + t.main e c_VW0_3 * 8 + t.main e c_VW0_4 * 16 + t.main e c_VW0_5 * 32 + t.main e c_VW0_6 * 64 + t.main e c_VW0_7 * 128) + 256 * (t.main e c_VW1 + t.main e c_VW1_1 * 2 + t.main e c_VW1_2 * 4 + t.main e c_VW1_3 * 8 + t.main e c_VW1_4 * 16 + t.main e c_VW1_5 * 32 + t.main e c_VW1_6 * 64 + t.main e c_VW1_7 * 128) + 65536 * (t.main e c_VW2 + t.main e c_VW2_1 * 2))) :
    t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI
      = ((t.pub_ 90 + 65536 * t.pub_ 91) * (19 + t.main e c_SLKTX * 156 + t.main e c_SRGTX * 200 + t.main e c_FEEG * 7300 + t.main e c_NOUT * 104)) / 7527 :=
  Specie.Extracted.FeeDeriv.fee_derived_protocol (t.main e) (t.main (nextRow t.T e)) (t.pp e) (t.pp (nextRow t.T e)) t.pub_
    (first e) (last t.T e) (trans t.T e) hend (hf Specie.Extracted.FeeDeriv.ogc1 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc0 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc2 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc3 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc4 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc5 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc6 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc25 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc26 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc27 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc28 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc29 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc30 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc31 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc32 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc33 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc34 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc35 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc36 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc37 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc38 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc39 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc40 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc41 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc42 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc43 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc44 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc45 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc46 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc47 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc48 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc49 (by simp [feeDerivGates]) |>.row e heT) (hf Specie.Extracted.FeeDeriv.ogc50 (by simp [feeDerivGates]) |>.row e heT) hnn

/-- Per-transaction conservation holds against the protocol's fee rule. -/
theorem tx_conservation_derived_fee (hs : SatAll t [ogc8, ogc9, ogc10, ogc11, ogc20, ogc21, ogc22, ogc23])
    (hc : SatAll t [ogc2, ogc3, ogc14, ogc15]) (hf : SatAll t feeDerivGates)
    (hlo : Sat t Specie.Extracted.Cons.consBorrowLo) (hhi : Sat t Specie.Extracted.Cons.consBorrowHi)
    (hsgen : t.pp 0 7 = 1) (hsc00 : t.pp 0 0 = 1)
    (a e : Nat) (ha : reset t a = 1) (hnores : ∀ q, a < q → q ≤ e → reset t q = 0) (hae : a ≤ e) (heT : e < t.T)
    (hend : t.main e c_STXEW = 1)
    (hnn : 0 ≤ (t.pub_ 90 + 65536 * t.pub_ 91) * ((t.main e c_VW0 + t.main e c_VW0_1 * 2 + t.main e c_VW0_2 * 4 + t.main e c_VW0_3 * 8 + t.main e c_VW0_4 * 16 + t.main e c_VW0_5 * 32 + t.main e c_VW0_6 * 64 + t.main e c_VW0_7 * 128) + 256 * (t.main e c_VW1 + t.main e c_VW1_1 * 2 + t.main e c_VW1_2 * 4 + t.main e c_VW1_3 * 8 + t.main e c_VW1_4 * 16 + t.main e c_VW1_5 * 32 + t.main e c_VW1_6 * 64 + t.main e c_VW1_7 * 128) + 65536 * (t.main e c_VW2 + t.main e c_VW2_1 * 2))) :
    (sumFrom (inAmt t 0) a (e + 1) + 65536 * sumFrom (inAmt t 1) a (e + 1))
      = (sumFrom (outAmt t 0) a (e + 1) + 65536 * sumFrom (outAmt t 1) a (e + 1))
        + ((t.pub_ 90 + 65536 * t.pub_ 91) * (19 + t.main e c_SLKTX * 156 + t.main e c_SRGTX * 200
            + sumFrom (inCnt t) a (e + 1) * 7300 + sumFrom (outSel t) a (e + 1) * 104)) / 7527
       + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI)
        + t.main e c_STXLOCKW * (t.main e c_LKA + 65536 * t.main e c_LKA_1) + t.main e c_SRGTX * 210000 := by
  have hcons := tx_conservation hs hlo hhi hsgen hsc00 a e ha hnores hae heT hend
  have hfee := derived_fee_cells hf e heT hend hnn
  obtain ⟨n1, n2⟩ := counts_from_reset hc hsgen hsc00 a ha e hae heT hnores
  rw [← n1, ← n2, ← hfee]; exact hcons

def aoutSel (t : Trace) (r : Nat) : Int := t.pp r 0 * (t.main r c_INS - t.pp r 6 - t.main r c_SCB2 + t.main r c_SLOCKW - t.main r c_SRELW)
def aoutAmt (t : Trace) (i r : Nat) : Int := aoutSel t r * t.main r i

theorem ain_step (hs : SatAll t [ogc4, ogc5]) (r : Nat) (hT : r + 1 < t.T) :
    t.main (r + 1) c_AIN = t.main r c_AIN + inAmt t 0 (r + 1) ∧ t.main (r + 1) c_AIN_1 = t.main r c_AIN_1 + inAmt t 1 (r + 1) := by
  have a := (hs ogc4 (by simp)).interior r hT; have b := (hs ogc5 (by simp)).interior r hT
  simp only [ogc4, ogc5] at a b; simp only [inAmt]; constructor <;> linarith
theorem aout_step (hs : SatAll t [ogc6, ogc7]) (r : Nat) (hT : r + 1 < t.T) :
    t.main (r + 1) c_AOUT = t.main r c_AOUT + aoutAmt t 0 (r + 1) ∧ t.main (r + 1) c_AOUT_1 = t.main r c_AOUT_1 + aoutAmt t 1 (r + 1) := by
  have a := (hs ogc6 (by simp)).interior r hT; have b := (hs ogc7 (by simp)).interior r hT
  simp only [ogc6, ogc7] at a b; simp only [aoutAmt, aoutSel]; constructor <;> linarith
theorem bucket_seeds (hs : SatAll t [ogc16, ogc17, ogc18, ogc19]) (hT : 0 < t.T) (hsgen : t.pp 0 7 = 1) (hsc0 : t.pp 0 0 = 1) :
    t.main 0 527 = inAmt t 0 0 ∧ t.main 0 528 = inAmt t 1 0 ∧ t.main 0 529 = aoutAmt t 0 0 ∧ t.main 0 530 = aoutAmt t 1 0 := by
  have a := (hs ogc16 (by simp)).row 0 hT; have b := (hs ogc17 (by simp)).row 0 hT
  have c := (hs ogc18 (by simp)).row 0 hT; have d := (hs ogc19 (by simp)).row 0 hT
  simp only [ogc16, ogc17, ogc18, ogc19, hsgen] at a b c d; simp only [inAmt, aoutAmt, aoutSel, hsc0]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- AIN and AOUT are the block sums over rows 0..e; these buckets never reset. -/
theorem block_sums (hs : SatAll t [ogc4, ogc5, ogc6, ogc7, ogc16, ogc17, ogc18, ogc19]) (hsgen : t.pp 0 7 = 1) (hsc00 : t.pp 0 0 = 1) :
    ∀ e, e < t.T →
      t.main e c_AIN = sumFrom (inAmt t 0) 0 (e + 1) ∧ t.main e c_AIN_1 = sumFrom (inAmt t 1) 0 (e + 1) ∧
      t.main e c_AOUT = sumFrom (aoutAmt t 0) 0 (e + 1) ∧ t.main e c_AOUT_1 = sumFrom (aoutAmt t 1) 0 (e + 1) := by
  have s1 : SatAll t [ogc4, ogc5] := fun g hg => hs g (by simp at hg; rcases hg with h | h <;> simp [h])
  have s2 : SatAll t [ogc6, ogc7] := fun g hg => hs g (by simp at hg; rcases hg with h | h <;> simp [h])
  have s3 : SatAll t [ogc16, ogc17, ogc18, ogc19] := fun g hg => hs g (by simp at hg; rcases hg with h | h | h | h <;> simp [h])
  intro e heT
  induction e with
  | zero =>
    obtain ⟨a, b, c, d⟩ := bucket_seeds s3 heT hsgen hsc00
    simp [sumFrom, a, b, c, d]
  | succ k ih =>
    obtain ⟨p1, p2, p3, p4⟩ := ih (by omega)
    obtain ⟨i1, i2⟩ := ain_step s1 k heT
    obtain ⟨o1, o2⟩ := aout_step s2 k heT
    rw [sumFrom_succ_of_le _ _ _ (by omega : 0 ≤ k + 1), sumFrom_succ_of_le _ _ _ (by omega : 0 ≤ k + 1),
      sumFrom_succ_of_le _ _ _ (by omega : 0 ≤ k + 1), sumFrom_succ_of_le _ _ _ (by omega : 0 ≤ k + 1)]
    exact ⟨by rw [i1, p1], by rw [i2, p2], by rw [o1, p3], by rw [o2, p4]⟩

/-- The AIN / AOUT public inputs are the block's sums, welded on the last real row. -/
theorem block_sums_are_public (hs : SatAll t [ogc4, ogc5, ogc6, ogc7, ogc16, ogc17, ogc18, ogc19]) (hw : SatAll t [ogc24, ogc25, ogc26, ogc27])
    (hsgen : t.pp 0 7 = 1) (hsc00 : t.pp 0 0 = 1) (e : Nat) (heT : e < t.T) (hfin : t.pp e 8 = 1) :
    t.pub_ 38 + 65536 * t.pub_ 39 = sumFrom (inAmt t 0) 0 (e + 1) + 65536 * sumFrom (inAmt t 1) 0 (e + 1) ∧
    t.pub_ 40 + 65536 * t.pub_ 41 = sumFrom (aoutAmt t 0) 0 (e + 1) + 65536 * sumFrom (aoutAmt t 1) 0 (e + 1) := by
  obtain ⟨p1, p2, p3, p4⟩ := block_sums hs hsgen hsc00 e heT
  have a := (hw ogc24 (by simp)).row e heT; have b := (hw ogc25 (by simp)).row e heT
  have c := (hw ogc26 (by simp)).row e heT; have d := (hw ogc27 (by simp)).row e heT
  simp only [ogc24, ogc25, ogc26, ogc27, hfin] at a b c d
  rw [← p1, ← p2, ← p3, ← p4]; constructor <;> linarith

end Specie.Machines.TxSums
