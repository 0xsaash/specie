import Specie.Gen.ExtractedTxEndCount
import Specie.Machines.AuthorizationModP
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Transaction start and end counter invariants of the block AIR.

The constraint that excludes an unterminated delete run (the ZeroOutputSpend case) is built on
four gates: TXEND is 0 on the first row, holds inside a segment, advances by the segment's STXE
at its last row, and at the last real row TXIDX = TXEND + STXE (starts equal ends).
This file shows TXEND is the running end count and TXIDX the running start count, from the
modular constraints (DerivGates), lifting each gate instance to the integers with its own bound.
The theorems over integer satisfaction (txend_model, a26_weld) are intermediate; cite the _modp
forms and a26_starts_eq_ends. The constraint applies only when economics = true. Which
transaction supplies which end is argued elsewhere; no_end_of_out0_nolock is the per-row piece.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 400000

namespace Specie.A26

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP

variable {t : Trace} {segs h : Nat}

/-- The four extracted gates that define the end counter. -/
def txEndGates : List Gate :=
  [Specie.Extracted.TxEndCount.ogc0, Specie.Extracted.TxEndCount.ogc1,
   Specie.Extracted.TxEndCount.ogc2, Specie.Extracted.TxEndCount.ogc3]

/-- Running sum of STXE over the segment-last rows strictly before row r. -/
def endCount (t : Trace) : Nat → Int
  | 0 => 0
  | r + 1 => endCount t r + t.pp r 3 * t.main r c_STXEW

/-- Under integer satisfaction, TXEND at each row equals the running end count. -/
theorem txend_model (hs : SatAll t txEndGates) (L : Layout segs h t.pp) :
    ∀ r, r < t.T → t.main r c_TXEND = endCount t r := by
  intro r
  induction r with
  | zero =>
    intro hT
    have hg := (hs Specie.Extracted.TxEndCount.ogc0 (by simp [txEndGates])).row 0 hT
    simp only [Specie.Extracted.TxEndCount.ogc0, first_zero] at hg
    simp only [endCount]; linarith
  | succ k ih =>
    intro hT
    have hk : k < t.T := by omega
    have hprev := ih hk
    have hsm : t.pp k 3 = 0 ∨ t.pp k 3 = 1 := by rw [L.smlast]; split <;> simp
    simp only [endCount]
    rcases hsm with hsm | hsm
    ·
      have hg := (hs Specie.Extracted.TxEndCount.ogc1 (by simp [txEndGates])).interior k (by omega)
      simp only [Specie.Extracted.TxEndCount.ogc1, hsm] at hg
      rw [hsm]; simp only [zero_mul, add_zero]; linarith
    ·
      have hg := (hs Specie.Extracted.TxEndCount.ogc2 (by simp [txEndGates])).interior k (by omega)
      simp only [Specie.Extracted.TxEndCount.ogc2, hsm] at hg
      rw [hsm]; simp only [one_mul]; linarith

/-- At the last real row, TXIDX equals the end count plus the final STXE (integer form). -/
theorem a26_weld (hs : SatAll t txEndGates) (L : Layout segs h t.pp)
    (r : Nat) (hrT : r < t.T) (hfin : t.pp r 8 = 1) :
    t.main r c_TXIDX = endCount t r + t.main r c_STXEW := by
  have hg := (hs Specie.Extracted.TxEndCount.ogc3 (by simp [txEndGates])).row r hrT
  simp only [Specie.Extracted.TxEndCount.ogc3, hfin] at hg
  have hm := txend_model hs L r hrT
  rw [hm] at hg; linarith


/-- Running sum of STXS over the segment-last rows before row r; mirror of endCount. -/
def startCount (t : Trace) : Nat → Int
  | 0 => 0
  | r + 1 => startCount t r + t.pp r 3 * t.main (r + 1) c_STXSW

/-- TXEND equals the running end count, derived from the modular constraints. -/
theorem txend_model_modp (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (L : Layout segs h t.pp) (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → t.main r c_TXEND = endCount t r := by
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := Specie.Machines.DerivedRanges.modp_first G.txend0 h0
    simp only [Specie.Machines.DerivedRanges.g_txend0, Specie.Extracted.TxEndCount.ogc0, one_mul] at g1
    have c1 := C.main 0 5024
    have hz := Specie.Machines.LiftCore.lift1 C.prime g1 (by omega)
    simp only [endCount]; omega
  | succ k ih =>
    intro hT
    have hk : k < t.T := by omega
    have hprev := ih hk
    have rk := Specie.Machines.DerivedRanges.txend_range C B L G hTm hT18 h19 k hk
    have rk1 := Specie.Machines.DerivedRanges.txend_range C B L G hTm hT18 h19 (k + 1) hT
    have hb : k / h ≤ 13797 := by
      have := Nat.div_le_div (by omega : k ≤ 262143) h19 (by norm_num : (19:Nat) ≠ 0)
      norm_num at this; exact this
    have hb1 : (k + 1) / h ≤ 13798 := by
      have := Nat.div_le_div (by omega : k + 1 ≤ 262144) h19 (by norm_num : (19:Nat) ≠ 0)
      norm_num at this; omega
    have hs := Specie.Machines.DerivedRanges.stxe_bool C B L G hTm k hk
    have p3 := C.pp01 k 3 (by decide)
    simp only [endCount]
    rcases p3 with e3 | e3
    · have g1 := Specie.Machines.DerivedRanges.modp_interior G.txend_hold k (by omega)
      simp only [Specie.Machines.DerivedRanges.g_txend_hold, Specie.Extracted.TxEndCount.ogc1, e3, sub_zero, one_mul] at g1
      have hz := Specie.Machines.LiftCore.lift1 C.prime g1 (by omega)
      rw [e3]; simp only [zero_mul, add_zero]; omega
    · have g1 := Specie.Machines.DerivedRanges.modp_interior G.txend_step k (by omega)
      simp only [Specie.Machines.DerivedRanges.g_txend_step, Specie.Extracted.TxEndCount.ogc2, e3, one_mul] at g1
      have hz := Specie.Machines.LiftCore.lift1 C.prime g1 (by rcases hs with f | f <;> simp only [f] <;> omega)
      rw [e3]; simp only [one_mul]; omega

/-- At the last real row, TXIDX equals the end count plus the final STXE, from modular gates. -/
theorem a26_balance_modp (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (L : Layout segs h t.pp) (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h)
    (r : Nat) (hrT : r < t.T) (hfin : t.pp r 8 = 1) :
    t.main r c_TXIDX = endCount t r + t.main r c_STXEW := by
  have g1 := G.txend_weld r hrT
  simp only [Specie.Machines.DerivedRanges.g_txend_weld, Specie.Extracted.TxEndCount.ogc3, hfin, one_mul] at g1
  have ri := Specie.Machines.DerivedRanges.txi_range C B L G hT18 h19 r hrT
  have re := Specie.Machines.DerivedRanges.txend_range C B L G hTm hT18 h19 r hrT
  have hs := Specie.Machines.DerivedRanges.stxe_bool C B L G hTm r hrT
  have hb : r / h ≤ 13797 := by
    have := Nat.div_le_div (by omega : r ≤ 262143) h19 (by norm_num : (19:Nat) ≠ 0)
    norm_num at this; exact this
  have hz := Specie.Machines.LiftCore.lift1 C.prime g1 (by rcases hs with f | f <;> simp only [f] <;> omega)
  have hm := txend_model_modp C B L G hTm hT18 h19 r hrT
  rw [hm] at hz; omega

/-- TXIDX equals the running start count, derived from the modular constraints. -/
theorem txi_model_modp (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (L : Layout segs h t.pp) (G : Specie.Machines.DerivedRanges.DerivGates t)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → t.main r c_TXIDX = startCount t r := by
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := Specie.Machines.DerivedRanges.modp_first G.txi0 h0
    simp only [Specie.Machines.DerivedRanges.g_txi0, Specie.Extracted.Grouping.ogc13, one_mul] at g1
    have c1 := C.main 0 4373
    have hz := Specie.Machines.LiftCore.lift1 C.prime g1 (by omega)
    simp only [startCount]; omega
  | succ k ih =>
    intro hT
    have hk : k < t.T := by omega
    have hprev := ih hk
    have rk := Specie.Machines.DerivedRanges.txi_range C B L G hT18 h19 k hk
    have rk1 := Specie.Machines.DerivedRanges.txi_range C B L G hT18 h19 (k + 1) hT
    have hb : k / h ≤ 13797 := by
      have := Nat.div_le_div (by omega : k ≤ 262143) h19 (by norm_num : (19:Nat) ≠ 0)
      norm_num at this; exact this
    have hb1 : (k + 1) / h ≤ 13798 := by
      have := Nat.div_le_div (by omega : k + 1 ≤ 262144) h19 (by norm_num : (19:Nat) ≠ 0)
      norm_num at this; omega
    have hs := (Specie.Machines.DerivedRanges.stxs_eq C B G (k + 1) hT).2
    have p3 := C.pp01 k 3 (by decide)
    simp only [startCount]
    rcases p3 with e3 | e3
    · have g1 := Specie.Machines.DerivedRanges.modp_interior G.txi_hold k (by omega)
      simp only [Specie.Machines.DerivedRanges.g_txi_hold, Specie.Extracted.Grouping.ogc26, e3, sub_zero, one_mul] at g1
      have hz := Specie.Machines.LiftCore.lift1 C.prime g1 (by omega)
      rw [e3]; simp only [zero_mul, add_zero]; omega
    · have g1 := Specie.Machines.DerivedRanges.modp_interior G.txi_step k (by omega)
      simp only [Specie.Machines.DerivedRanges.g_txi_step, Specie.Extracted.TxVersion.ogc76, e3, one_mul] at g1
      have hz := Specie.Machines.LiftCore.lift1 C.prime g1 (by rcases hs with f | f <;> simp only [f] <;> omega)
      rw [e3]; simp only [one_mul]; omega

/-- At the last real row the number of transaction starts equals the number of ends. -/
theorem a26_starts_eq_ends (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (L : Layout segs h t.pp) (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h)
    (r : Nat) (hrT : r < t.T) (hfin : t.pp r 8 = 1) :
    startCount t r = endCount t r + t.main r c_STXEW := by
  rw [← txi_model_modp C B L G hT18 h19 r hrT]
  exact a26_balance_modp C B L G hTm hT18 h19 r hrT hfin


/-- No end fires at a segment-last row with OUT = 0 whose successor is not a lock segment. -/
theorem no_end_of_out0_nolock (hstxe : Sat t Specie.Extracted.TxVersion.ogc75)
    (hmark : Sat t Specie.Extracted.TxVersion.ogc102) (hpin : Sat t Specie.Extracted.TxVersion.ogc68)
    (r : Nat) (hr : r + 1 < t.T) (hsm : t.pp r 3 = 1)
    (hout : t.main r c_OUT = 0) (hnext : t.main (r + 1) c_SLOCKW = 0) :
    t.main r c_STXEW = 0 := by
  have g68 := hpin.interior r hr
  simp only [Specie.Extracted.TxVersion.ogc68, hnext] at g68
  have g102 := hmark.row r (by omega)
  simp only [Specie.Extracted.TxVersion.ogc102] at g102
  have g75 := hstxe.interior r hr
  simp only [Specie.Extracted.TxVersion.ogc75, hsm, hout] at g75
  have hlk : t.main r c_STXLOCKW = 0 := by nlinarith [g68, g102]
  rw [hlk] at g75; nlinarith [g75]

end Specie.A26
