import Specie.Machines.WorkScan
import Specie.Machines.WorkSpec
import Mathlib.Tactic

/-!
The work public input of the work24 AIR equals floor(2^256 / (target + 1)).
The gate equations hold over the integers while the work specification lives in the naturals.
This file crosses that boundary: non-negativity of the work, remainder and target values is
proved from the bit bounds, so the cast cannot clamp a negative witness to 0. Target positivity
is derived, since a zero target would give 2^256 = work + r with r <= 0 while work is below
2^256.
Open and external: the lift from field-level satisfaction to these integer equations, and the
proof system's cryptographic soundness. That the AIR's target equals the header's target is the
fold's weld.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Specie.Machines.WorkUnique

open Specie.Trace
open Specie.Extracted.WorkIndex
open Specie.Machines.WorkGates
open Specie.Machines.WorkNth
open Specie.Machines.WorkLift
open Specie.Machines.WorkScan


/-- Each work byte limb lies in [0, 255]. -/
theorem wbyte_range {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ i, i < 32 → 0 ≤ wbyteG (t.main r) i ∧ wbyteG (t.main r) i ≤ 255 :=
  fun i hi => wbyte_bounds (fun b hb => col_bits h hr (8 * i + b) (by omega))

/-- Each remainder byte limb lies in [0, 255]. -/
theorem rbyte_range {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ i, i < 32 → 0 ≤ rbyteG (t.main r) i ∧ rbyteG (t.main r) i ≤ 255 :=
  fun i hi => rbyte_bounds (fun b hb => col_bits h hr (256 + 8 * i + b) (by omega))

/-- Each target byte public input lies in [0, 255]. -/
theorem tbyte_range {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ j, j < 32 → 0 ≤ tbyteG t.pub_ j ∧ tbyteG t.pub_ j ≤ 255 :=
  fun j hj => tbyte_bounds (fun b hb => by
    simpa only [tbitG] using tbit_bits h hr (8 * (31 - j) + b) (by omega))


/-- The recomposed work value is non-negative. -/
theorem wInt_nonneg {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ wInt (t.main r) :=
  limbVal_nonneg _ 32 (fun i hi => (wbyte_range h hr i hi).1)

/-- The recomposed remainder value is non-negative. -/
theorem rInt_nonneg {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ rInt (t.main r) :=
  limbVal_nonneg _ 32 (fun i hi => (rbyte_range h hr i hi).1)

/-- The recomposed target value is non-negative. -/
theorem tInt_nonneg {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ tInt t.pub_ :=
  limbVal_nonneg _ 32 (fun j hj => (tbyte_range h hr j hj).1)

/-- The recomposed work value is below 2^256. -/
theorem wInt_lt {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    wInt (t.main r) < 256 ^ 32 :=
  limbVal_lt _ 32 (fun i hi => wbyte_range h hr i hi)

/-- The recomposed target value is below 2^256. -/
theorem tInt_lt {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    tInt t.pub_ < 256 ^ 32 :=
  limbVal_lt _ 32 (fun j hj => tbyte_range h hr j hj)

/-- The target is strictly positive, derived from the product equation. -/
theorem target_pos {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) : 0 < tInt t.pub_ := by
  rcases lt_or_eq_of_le (tInt_nonneg h hr) with hlt | heq
  · exact hlt
  · exfalso
    have hz : tInt t.pub_ = 0 := heq.symm
    have hp := product_equation h hr
    rw [hz] at hp
    have hrle : rInt (t.main r) ≤ 0 := by
      have := rInt_le_tInt h hr; rw [hz] at this; exact this
    have hwlt := wInt_lt h hr
    have hpow : (256:Int) ^ 32 = (2:Int) ^ 256 := by norm_num
    rw [hpow] at hwlt
    linarith


/-- Work is floor(2^256/(target+1)) and the remainder is 2^256 mod (target+1). -/
theorem work_is_quotient {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    (wInt (t.main r)).toNat = Specie.Machines.WorkSpec.workFromTarget (tInt t.pub_).toNat
      ∧ (rInt (t.main r)).toNat = 2 ^ 256 % ((tInt t.pub_).toNat + 1) := by
  have hw0 := wInt_nonneg h hr
  have ht0 := tInt_nonneg h hr
  have hr0 := rInt_nonneg h hr
  refine Specie.Machines.WorkSpec.work_unique ?_ ?_
  · have hp := product_equation h hr
    rw [← Int.toNat_of_nonneg hw0, ← Int.toNat_of_nonneg ht0, ← Int.toNat_of_nonneg hr0] at hp
    exact_mod_cast hp
  ·
    have hle := rInt_le_tInt h hr
    omega


def groupVal (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => groupVal f n + f n * 65536 ^ n

def workPiInt (pub_ : Specie.Extracted.Work.Row) : Int := groupVal (fun g => pub_ (256 + g)) 16

/-- The work public input recomposes to the work value in the trace. -/
theorem workPi_recomposes {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    workPiInt t.pub_ = wInt (t.main r) := by
  have e : ∀ g, g < 16 → Sat t (workPiGate g) := by
    intro g hg
    interval_cases g <;> exact sat_workPiGate h (by norm_num) (by rfl)
  simp only [workPiInt, groupVal, wInt, limbVal, wbyteG]
  rw [workPi_eq_bits (e 0 (by norm_num)) hr, workPi_eq_bits (e 1 (by norm_num)) hr,
    workPi_eq_bits (e 2 (by norm_num)) hr, workPi_eq_bits (e 3 (by norm_num)) hr,
    workPi_eq_bits (e 4 (by norm_num)) hr, workPi_eq_bits (e 5 (by norm_num)) hr,
    workPi_eq_bits (e 6 (by norm_num)) hr, workPi_eq_bits (e 7 (by norm_num)) hr,
    workPi_eq_bits (e 8 (by norm_num)) hr, workPi_eq_bits (e 9 (by norm_num)) hr,
    workPi_eq_bits (e 10 (by norm_num)) hr, workPi_eq_bits (e 11 (by norm_num)) hr,
    workPi_eq_bits (e 12 (by norm_num)) hr, workPi_eq_bits (e 13 (by norm_num)) hr,
    workPi_eq_bits (e 14 (by norm_num)) hr, workPi_eq_bits (e 15 (by norm_num)) hr]
  norm_num
  ring

/-- The work public input is the work of the target, and the target is positive. -/
theorem workPi_is_workFromTarget {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 < tInt t.pub_
      ∧ (workPiInt t.pub_).toNat = Specie.Machines.WorkSpec.workFromTarget (tInt t.pub_).toNat := by
  refine ⟨target_pos h hr, ?_⟩
  rw [workPi_recomposes h hr]
  exact (work_is_quotient h hr).1


theorem workPi_is_workFromTarget_of_nonempty {t : Trace} (h : WorkSatZ t) (hT : 0 < t.T) :
    0 < tInt t.pub_
      ∧ (workPiInt t.pub_).toNat = Specie.Machines.WorkSpec.workFromTarget (tInt t.pub_).toNat :=
  workPi_is_workFromTarget h hT


end Specie.Machines.WorkUnique
