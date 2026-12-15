import Specie.Block.BaseFeeAlg
import Specie.Machines.BaseFeeNextRelation

/-!
The native `base_fee_next` equals the circuit's clamped raw fee.
For a parent fee of at least 2, `baseFeeNext` over the naturals is `min (max E 2) (2^32 - 1)`,
where `E = bfE` is the circuit's integer expression for the next fee. This ties the native rule to
the expression the AIR reconstructs, for the canonical parameters in `PP`.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.BaseFeeRows

open Specie.Block.BaseFeeAlg

/-- Canonical fee parameters: denominator 8, targets 16744448 and 256, floor 2, ceiling 2^32 - 1. -/
def PP : Specie.BaseFeeNext.Params := ⟨8, 16744448, 256, 2, 4294967295⟩

/-- One step of the fee rule agrees with the circuit's columns for any used and target pair. -/
theorem step (b u tau : Nat) (hb : 2 ≤ b) (ht : 0 < tau) (B uI tI den c82 c83 c84 delta c85 : Int)
    (hB : B = b) (hu : uI = u) (htI : tI = tau) (hden : den = 8 * tI)
    (h82 : c82 = if uI ≥ tI then 1 else 0) (h83 : c83 = if uI = tI then 1 else 0) (h84 : c84 = c82 * (1 - c83))
    (hdelta : delta = B * ((2 * c82 - 1) * (uI - tI)) / den) (h85 : c85 = if delta = 0 then 1 else 0) :
    ((min (max (if u = tau then b else if u > tau then b + max (b * (u - tau) / (tau * 8)) 1 else b - max (b * (tau - u) / (tau * 8)) 1) 2) 4294967295 : Nat) : Int)
      = min (max (B + (2 * c84 - 1) * delta + c84 * c85 - (1 - c82) * c85) 2) 4294967295 := by
  have hdp : 0 < den := by omega
  rcases lt_trichotomy u tau with hlt | heq | hgt
  · have e82 : c82 = 0 := by rw [h82, if_neg (by omega)]
    have e83 : c83 = 0 := by rw [h83, if_neg (by omega)]
    have e84 : c84 = 0 := by rw [h84, e82]; ring
    rw [e82] at hdelta
    have hN : ((b * (tau - u) / (tau * 8) : Nat) : Int) = delta := by
      rw [hdelta, hB, hu, hden, htI]
      have h1 : ((tau - u : Nat) : Int) = (tau : Int) - u := by omega
      have : ((2 * 0 - 1) * ((u : Int) - tau)) = ((tau - u : Nat) : Int) := by rw [h1]; ring
      rw [this, show (8 * (tau : Int)) = ((tau * 8 : Nat) : Int) by push_cast; ring, ← Int.natCast_mul, ← Int.natCast_div]
    have hd_lt : delta < B := by
      rw [hdelta]
      have h2 : (B * ((2 * 0 - 1) * (uI - tI))) < B * den := by
        have h3 : (2 * 0 - 1) * (uI - tI) = tI - uI := by ring
        rw [h3]
        have : tI - uI < den := by omega
        exact Int.mul_lt_mul_of_pos_left this (by omega)
      exact Int.ediv_lt_of_lt_mul hdp (by linarith)
    rw [if_neg (by omega), if_neg (by omega), e84, e82]
    generalize b * (tau - u) / (tau * 8) = dn at *
    by_cases h0 : delta = 0
    · rw [h85, if_pos h0]; omega
    · rw [h85, if_neg h0]; omega
  · have e82 : c82 = 1 := by rw [h82, if_pos (by omega)]
    have e83 : c83 = 1 := by rw [h83, if_pos (by omega)]
    have e84 : c84 = 0 := by rw [h84, e82, e83]; ring
    have hd : delta = 0 := by rw [hdelta, e82, hu, htI]; subst heq; simp
    rw [if_pos heq, e84, e82, hd]; omega
  · have e82 : c82 = 1 := by rw [h82, if_pos (by omega)]
    have e83 : c83 = 0 := by rw [h83, if_neg (by omega)]
    have e84 : c84 = 1 := by rw [h84, e82, e83]; ring
    rw [e82] at hdelta
    have hN : ((b * (u - tau) / (tau * 8) : Nat) : Int) = delta := by
      rw [hdelta, hB, hu, hden, htI]
      have h1 : ((u - tau : Nat) : Int) = (u : Int) - tau := by omega
      have : ((2 * 1 - 1) * ((u : Int) - tau)) = ((u - tau : Nat) : Int) := by rw [h1]; ring
      rw [this, show (8 * (tau : Int)) = ((tau * 8 : Nat) : Int) by push_cast; ring, ← Int.natCast_mul, ← Int.natCast_div]
    rw [if_neg (by omega), if_pos hgt, e84, e82]
    generalize b * (u - tau) / (tau * 8) = dn at *
    by_cases h0 : delta = 0
    · rw [h85, if_pos h0]; omega
    · rw [h85, if_neg h0]; omega

theorem native_eq (b pl ld : Nat) (hb : 2 ≤ b) :
    ((Specie.BaseFeeNext.baseFeeNext PP b pl ld : Nat) : Int)
      = min (max (bfE (b : Int) (pl : Int) (ld : Int)) 2) 4294967295 := by
  unfold Specie.BaseFeeNext.baseFeeNext
  simp only [PP]
  by_cases hsel : pl * 256 ≥ ld * 16744448
  · have hsI : (pl : Int) ≥ 65408 * (ld : Int) := by omega
    have e1 : bfS (pl : Int) (ld : Int) = 1 := by unfold bfS; rw [if_pos hsI]
    have eu : bfUsed (pl : Int) (ld : Int) = pl := by unfold bfUsed; rw [e1]; ring
    have et : bfTau (pl : Int) (ld : Int) = ((16744448 : Nat) : Int) := by unfold bfTau; rw [e1]; norm_num
    have ed : bfDen (pl : Int) (ld : Int) = 8 * bfTau (pl : Int) (ld : Int) := by unfold bfDen bfTau; rw [e1]; norm_num
    first | simp only [if_pos hsel] | simp only [hsel, ↓reduceIte] | rw [if_pos hsel]
    exact step b pl 16744448 hb (by norm_num) _ _ _ _ _ _ _ _ _ rfl eu et ed rfl rfl rfl rfl rfl
  · have hsI : ¬ ((pl : Int) ≥ 65408 * (ld : Int)) := by omega
    have e1 : bfS (pl : Int) (ld : Int) = 0 := by unfold bfS; rw [if_neg hsI]
    have eu : bfUsed (pl : Int) (ld : Int) = ld := by unfold bfUsed; rw [e1]; ring
    have et : bfTau (pl : Int) (ld : Int) = ((256 : Nat) : Int) := by unfold bfTau; rw [e1]; norm_num
    have ed : bfDen (pl : Int) (ld : Int) = 8 * bfTau (pl : Int) (ld : Int) := by unfold bfDen bfTau; rw [e1]; norm_num
    first | simp only [if_neg hsel] | simp only [hsel, ↓reduceIte] | rw [if_neg hsel]
    exact step b ld 256 hb (by norm_num) _ _ _ _ _ _ _ _ _ rfl eu et ed rfl rfl rfl rfl rfl

end Specie.Block.BaseFeeRows
