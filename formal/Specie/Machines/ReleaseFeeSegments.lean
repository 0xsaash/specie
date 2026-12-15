import Specie.Machines.ReleaseFeeDivision
import Specie.Machines.ReleaseCount
import Specie.Machines.SecFee

namespace Specie.Machines.ReleaseFeeSegments

open Specie.Trace Specie.AirCol Specie.AuthModP Specie.Layout Specie.Lift
open Specie.Machines.LockAuth Specie.Machines.ReleaseFeeSum Specie.Machines.ReleaseFeeDivision
open Specie.Extracted.ReleaseFeeAccum Specie.Machines.DerivedRanges Specie.Machines.LiftCore

variable {t : Trace} {segs h : Nat} {E : Word → MsgLane.Lanes} {P : Word → Word → Word}

private theorem hold_cell (C : Canon t) (r col : Nat)
    (eq : (t.main (r+1) col - t.main r col) % 2130706433 = 0) : t.main (r+1) col = t.main r col := by
  have b := C.main r col
  have a := C.main (r+1) col
  have := bounded_liftable _ (by omega) eq
  omega

theorem local_fee (M : ModPremises t segs h E P) (G : SatAllModP t pricingGates)
    (em : SatAll t Composition.emissionGates) (j : Nat) (hj : (j+1)*h ≤ segs*h) :
    fee t (j*h+(h-1)) = if t.main (j*h+1) 4375 = 1 then
      SecFee.bpsAtHeight (Specie.CV1.rawHeight t) * 2 * ((gross t (j*h+1)).toNat : Int) / 10000 else 0 := by
  have h19 := M.h19
  have pad := M.hpad
  rw [Nat.succ_mul] at hj
  have active : j*h < t.T := by omega
  have start : t.pp (j*h) 0 = 1 := by rw [M.layout.sc0, if_pos ⟨by omega, Nat.mul_mod_left ..⟩]
  have off (k : Nat) (hk : k+1 < h) : t.pp (j*h+k) 3 = 0 := by
    have modk : (j*h+k)%h = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [M.layout.smlast, if_neg]; intro cond; rw [modk] at cond; omega
  have feeHold (k : Nat) (hk : k < h) : fee t (j*h+k) = fee t (j*h) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hr : j*h+k+1 < t.T := by omega
      have lo := modp_interior (M.release_fee_range_gates ogc22 (by simp [ReleaseFeeRanges.rangeGates])) (j*h+k) hr
      have hi := modp_interior (M.release_fee_range_gates ogc23 (by simp [ReleaseFeeRanges.rangeGates])) (j*h+k) hr
      simp only [ogc22, ogc23, off k hk, sub_zero, one_mul] at lo hi
      have l := hold_cell (canon M) (j*h+k) c_RELF_LO lo
      have u := hold_cell (canon M) (j*h+k) c_RELF_HI hi
      rw [← ih (by omega)]
      unfold fee
      rw [show j*h+(k+1) = j*h+k+1 by omega, l, u]
  rw [feeHold (h-1) (by omega)]
  have selector := ReleaseCount.srel_seg M M.layout j (by rwa [Nat.succ_mul]) 1 (by omega)
  rw [selector]
  split_ifs with yes
  · have hrate := SecFee.rate_eq_height M em (j*h) active
    have choices := SecFee.rate_cases (Specie.CV1.rawHeight t)
    rw [fee_eq_div_mod t _ active (canon M) (bools M) start yes (by rw [hrate]; omega) G M.release_fee_range_gates, hrate]
    have lo := modp_interior (G ogc20 (by simp [pricingGates])) (j*h) (by omega)
    have hi := modp_interior (G ogc21 (by simp [pricingGates])) (j*h) (by omega)
    have off0 : t.pp (j*h) 3 = 0 := off 0 (by omega)
    simp only [ogc20, ogc21, off0, sub_zero, one_mul] at lo hi
    have l := hold_cell (canon M) (j*h) c_RELG_LO lo
    have u := hold_cell (canon M) (j*h) c_RELG_HI hi
    have p := (canon M).main (j*h) c_RELG_LO
    have q := (canon M).main (j*h) c_RELG_HI
    unfold gross
    rw [l, u, Int.toNat_of_nonneg (by omega)]
  · have bit := (bools M).b 4375 (by decide) (j*h) active
    have no : t.main (j*h) c_SRELW = 0 := by omega
    have lo := G ogc7 (by simp [pricingGates]) (j*h) active
    have hi := G ogc8 (by simp [pricingGates]) (j*h) active
    simp only [ogc7, ogc8, no, sub_zero, one_mul] at lo hi
    have l := (canon M).main (j*h) c_RELF_LO
    have u := (canon M).main (j*h) c_RELF_HI
    unfold fee
    rw [bounded_liftable _ (by omega) lo, bounded_liftable _ (by omega) hi]
    rfl

end Specie.Machines.ReleaseFeeSegments
