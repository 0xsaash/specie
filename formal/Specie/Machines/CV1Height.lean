import Specie.Machines.LiftCore
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Canonical block height and the emission schedule, proved over the canonical height.

The block's height public inputs are two limbs, read as one integer (`rawHeight`). The circuit
pins the header height only as a congruence mod p (p = 2130706433) to that sum, so the sum itself
may exceed p. This module proves what that does support: an inequality `hgt <= rawHeight`, and
that a canonical representative congruent to the raw sum is unique.
It then rebuilds the emission schedule around the canonical height `era * 210000 + rem`.
From the era one-hot and remainder-borrow gates it derives the era and remainder ranges, the
emission amount public inputs, and the coinbase sum, using the height congruence as the only
height premise.
-/

set_option autoImplicit false

namespace Specie.CV1

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LiftCore

/-- The block height public inputs (low and high limb) read as one integer. -/
def rawHeight (t : Trace) : Int := t.pub_ 118 + 65536 * t.pub_ 119

/-- The raw height reconstruction is non-negative when all public cells are canonical. -/
theorem rawHeight_nonneg {t : Trace} (K : CanonCells t) : 0 ≤ rawHeight t := by
  have h118 := (K.pub 118).1
  have h119 := (K.pub 119).1
  simp only [rawHeight]
  omega

/-- A canonical height congruent to the raw limb sum mod p is at most that sum. -/
theorem height_le_rawHeight {t : Trace} (K : CanonCells t) {hgt : Int}
    (h0 : 0 ≤ hgt) (hp : hgt < 2130706433)
    (hcong : (2130706433 : Int) ∣ (rawHeight t - hgt)) :
    hgt ≤ rawHeight t := by
  obtain ⟨k, hk⟩ := hcong
  have h118 := (K.pub 118).1
  have h119 := (K.pub 119).1
  simp only [rawHeight] at hk ⊢
  omega

/-- An exact integer equality of height and raw sum is the special case of the inequality. -/
theorem height_le_of_weld {t : Trace} {hgt : Int} (hweld : hgt = rawHeight t) : hgt ≤ rawHeight t := by
  omega

/-- A raw sum of p + 1 satisfies the congruence to height 1, so the raw sum is not bounded by p. -/
theorem alias_satisfies_congruence_but_not_the_raw_bound
    (t : Trace) (h118 : t.pub_ 118 = 2) (h119 : t.pub_ 119 = 32512) :
    (2130706433 : Int) ∣ (rawHeight t - 1) ∧ ¬ (rawHeight t < 2130706433) := by
  have hr : rawHeight t = 2130706434 := by simp only [rawHeight, h118, h119]; norm_num
  refine ⟨⟨1, by omega⟩, by omega⟩





/-- Blocks per emission era. -/
def HALVING_INTERVAL : Int := 210000

/-- The initial subsidy that the schedule halves each era. -/
def EMISSION_INITIAL : Int := 50000000

/-- The canonical height pinned by an era and a remainder within the era. -/
def cH (era rem : Int) : Int := era * HALVING_INTERVAL + rem


/-- For era in [0, 27] and rem in [0, 209999], cH lies in [0, p). -/
theorem cH_canonical {era rem : Int} (he : 0 ≤ era ∧ era ≤ 27) (hr : 0 ≤ rem ∧ rem ≤ HALVING_INTERVAL - 1) :
    0 ≤ cH era rem ∧ cH era rem < 2130706433 := by
  obtain ⟨he0, he5⟩ := he
  obtain ⟨hr0, hr1⟩ := hr
  simp only [cH, HALVING_INTERVAL] at *
  omega

theorem cH_le_schedule_domain {era rem : Int} (he : 0 ≤ era ∧ era ≤ 27) (hr : 0 ≤ rem ∧ rem ≤ HALVING_INTERVAL - 1) :
    cH era rem ≤ 5879999 := by
  obtain ⟨he0, he5⟩ := he; obtain ⟨hr0, hr1⟩ := hr
  simp only [cH, HALVING_INTERVAL] at *; omega


/-- The height gate's congruence to the raw sum restated for cH. -/
theorem rawHeight_congr_cH {t : Trace} {era rem : Int}
    (hgc44 : (2130706433 : Int) ∣ (rawHeight t - (era * HALVING_INTERVAL + rem))) :
    (2130706433 : Int) ∣ (rawHeight t - cH era rem) := by
  simpa only [cH] using hgc44


/-- The era is recovered from cH by dividing by the halving interval. -/
theorem era_of_cH {era rem : Int} (he : 0 ≤ era ∧ era ≤ 27) (hr : 0 ≤ rem ∧ rem ≤ HALVING_INTERVAL - 1) :
    era = cH era rem / HALVING_INTERVAL := by
  obtain ⟨he0, he5⟩ := he; obtain ⟨hr0, hr1⟩ := hr
  simp only [cH, HALVING_INTERVAL] at *
  omega

/-- The emission subsidy of an era: the initial subsidy halved once per era. -/
def schedule (era : Int) : Int := 50000000 / 2 ^ era.toNat

/-- The schedule at the era derived from cH equals the schedule at the era. -/
theorem emission_at_cH {era rem : Int} (he : 0 ≤ era ∧ era ≤ 27) (hr : 0 ≤ rem ∧ rem ≤ HALVING_INTERVAL - 1) :
    schedule (cH era rem / HALVING_INTERVAL) = schedule era := by
  rw [← era_of_cH he hr]


/-- Two canonical representatives congruent mod p are equal. -/
theorem canonical_unique {x y : Int} (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : (2130706433 : Int) ∣ (x - y)) : x = y := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy
  omega

/-- A canonical height congruent to the raw sum equals cH of the gate's era and remainder. -/
theorem height_eq_cH {t : Trace} {hgt era rem : Int}
    (hcanon : 0 ≤ hgt ∧ hgt < 2130706433)
    (hcongr : (2130706433 : Int) ∣ (rawHeight t - hgt))
    (he : 0 ≤ era ∧ era ≤ 27) (hr : 0 ≤ rem ∧ rem ≤ HALVING_INTERVAL - 1)
    (hgc44 : (2130706433 : Int) ∣ (rawHeight t - (era * HALVING_INTERVAL + rem))) :
    hgt = cH era rem := by
  refine canonical_unique hcanon (cH_canonical he hr) ?_
  have h2 := rawHeight_congr_cH (t := t) hgc44
  obtain ⟨a, ha⟩ := hcongr
  obtain ⟨b, hb⟩ := h2
  exact ⟨b - a, by omega⟩

/-- The emission schedule at the canonical height follows from the height congruence. -/
theorem emission_at_height {t : Trace} {hgt era rem : Int}
    (hcanon : 0 ≤ hgt ∧ hgt < 2130706433)
    (hcongr : (2130706433 : Int) ∣ (rawHeight t - hgt))
    (he : 0 ≤ era ∧ era ≤ 27) (hr : 0 ≤ rem ∧ rem ≤ HALVING_INTERVAL - 1)
    (hgc44 : (2130706433 : Int) ∣ (rawHeight t - (era * HALVING_INTERVAL + rem))) :
    hgt = cH era rem ∧ era = hgt / HALVING_INTERVAL ∧ schedule (hgt / HALVING_INTERVAL) = schedule era := by
  have hq := height_eq_cH hcanon hcongr he hr hgc44
  refine ⟨hq, ?_, ?_⟩
  · rw [hq]; exact era_of_cH he hr
  · rw [hq]; exact emission_at_cH he hr




/-- The era selected by the 28-way one-hot columns. -/
def eraOf (fin : Nat → Int) : Int :=
  fin c_SECBASE_1 * 1 + fin c_SECBASE_2 * 2 + fin c_SECBASE_3 * 3 + fin c_SECBASE_4 * 4 + fin c_SECBASE_5 * 5 + fin c_SECBASE_6 * 6 + fin c_SECBASE_7 * 7 + fin c_SECBASE_8 * 8 + fin c_SECBASE_9 * 9 + fin c_SECBASE_10 * 10 + fin c_SECBASE_11 * 11 + fin c_SECBASE_12 * 12 + fin c_SECBASE_13 * 13 + fin c_SECBASE_14 * 14 + fin c_SECBASE_15 * 15 + fin c_SECBASE_16 * 16 + fin c_SECBASE_17 * 17 + fin c_SECBASE_18 * 18 + fin c_SECBASE_19 * 19 + fin c_SECBASE_20 * 20 + fin c_SECBASE_21 * 21 + fin c_SECBASE_22 * 22 + fin c_SECBASE_23 * 23 + fin c_SECBASE_24 * 24 + fin c_SECBASE_25 * 25 + fin c_SECBASE_26 * 26 + fin c_SECBASE_27 * 27

/-- The sum of the era one-hot columns, constrained to 1. -/
def eraSum (fin : Nat → Int) : Int :=
  fin c_SECBASE + fin c_SECBASE_1 + fin c_SECBASE_2 + fin c_SECBASE_3 + fin c_SECBASE_4 + fin c_SECBASE_5 + fin c_SECBASE_6 + fin c_SECBASE_7 + fin c_SECBASE_8 + fin c_SECBASE_9 + fin c_SECBASE_10 + fin c_SECBASE_11 + fin c_SECBASE_12 + fin c_SECBASE_13 + fin c_SECBASE_14 + fin c_SECBASE_15 + fin c_SECBASE_16 + fin c_SECBASE_17 + fin c_SECBASE_18 + fin c_SECBASE_19 + fin c_SECBASE_20 + fin c_SECBASE_21 + fin c_SECBASE_22 + fin c_SECBASE_23 + fin c_SECBASE_24 + fin c_SECBASE_25 + fin c_SECBASE_26 + fin c_SECBASE_27

/-- The 28 era one-hot selector columns, indexed: `eraSel fin i` reads column `5766 + i`. -/
def eraSel (fin : Nat → Int) (i : Nat) : Int := fin (5766 + i)

/-- The indexed form of the one-hot sum: exactly `eraSum`'s 28 columns. -/
def eraSelSum (fin : Nat → Int) : Int := ∑ i ∈ Finset.range 28, eraSel fin i

/-- The indexed one-hot sum is the AIR-shaped `eraSum`. -/
theorem eraSelSum_eq (fin : Nat → Int) : eraSelSum fin = eraSum fin := by
  simp only [eraSelSum, eraSel, eraSum, Finset.sum_range_succ]
  norm_num1
  ring

/-- The era value is the weighted indexed sum; the base selector carries weight 0. -/
theorem eraOf_eq (fin : Nat → Int) :
    eraOf fin = ∑ i ∈ Finset.range 28, (i : Int) * eraSel fin i := by
  simp only [eraOf, eraSel, Finset.sum_range_succ]
  norm_num1
  ring

/-- The era's height contribution, 210000 per era, as the height gate weights it. -/
def eraH (fin : Nat → Int) : Int :=
  fin c_SECBASE_1 * 210000 + fin c_SECBASE_2 * 420000 + fin c_SECBASE_3 * 630000 + fin c_SECBASE_4 * 840000 + fin c_SECBASE_5 * 1050000 + fin c_SECBASE_6 * 1260000 + fin c_SECBASE_7 * 1470000 + fin c_SECBASE_8 * 1680000 + fin c_SECBASE_9 * 1890000 + fin c_SECBASE_10 * 2100000 + fin c_SECBASE_11 * 2310000 + fin c_SECBASE_12 * 2520000 + fin c_SECBASE_13 * 2730000 + fin c_SECBASE_14 * 2940000 + fin c_SECBASE_15 * 3150000 + fin c_SECBASE_16 * 3360000 + fin c_SECBASE_17 * 3570000 + fin c_SECBASE_18 * 3780000 + fin c_SECBASE_19 * 3990000 + fin c_SECBASE_20 * 4200000 + fin c_SECBASE_21 * 4410000 + fin c_SECBASE_22 * 4620000 + fin c_SECBASE_23 * 4830000 + fin c_SECBASE_24 * 5040000 + fin c_SECBASE_25 * 5250000 + fin c_SECBASE_26 * 5460000

/-- The 18-bit remainder within the era. -/
def remOf (fin : Nat → Int) : Int :=
  fin c_ERA2REM * 1 + fin c_ERA2REM_1 * 2 + fin c_ERA2REM_2 * 4 + fin c_ERA2REM_3 * 8 + fin c_ERA2REM_4 * 16 + fin c_ERA2REM_5 * 32
  + fin c_ERA2REM_6 * 64 + fin c_ERA2REM_7 * 128 + fin c_ERA2REM_8 * 256 + fin c_ERA2REM_9 * 512 + fin c_ERA2REM_10 * 1024 + fin c_ERA2REM_11 * 2048
  + fin c_ERA2REM_12 * 4096 + fin c_ERA2REM_13 * 8192 + fin c_ERA2REM_14 * 16384 + fin c_ERA2REM_15 * 32768 + fin c_ERA2REM_16 * 65536 + fin c_ERA2REM_17 * 131072

/-- The 18-bit complement of the remainder, so remainder plus complement is 209999. -/
def borrowOf (fin : Nat → Int) : Int :=
  fin c_ERA2REMD * 1 + fin c_ERA2REMD_1 * 2 + fin c_ERA2REMD_2 * 4 + fin c_ERA2REMD_3 * 8 + fin c_ERA2REMD_4 * 16 + fin c_ERA2REMD_5 * 32
  + fin c_ERA2REMD_6 * 64 + fin c_ERA2REMD_7 * 128 + fin c_ERA2REMD_8 * 256 + fin c_ERA2REMD_9 * 512 + fin c_ERA2REMD_10 * 1024 + fin c_ERA2REMD_11 * 2048
  + fin c_ERA2REMD_12 * 4096 + fin c_ERA2REMD_13 * 8192 + fin c_ERA2REMD_14 * 16384 + fin c_ERA2REMD_15 * 32768 + fin c_ERA2REMD_16 * 65536 + fin c_ERA2REMD_17 * 131072

/-- The era selector columns are boolean. -/
def EraBools (fin : Nat → Int) : Prop := ∀ c, 5766 ≤ c → c ≤ 5793 → fin c = 0 ∨ fin c = 1

/-- The remainder and complement bit columns are non-negative. -/
def BitsNonneg (fin : Nat → Int) : Prop := ∀ c, 5794 ≤ c → c ≤ 5829 → 0 ≤ fin c


/-- Indexed one-hot: boolean selectors summing to one put the weighted era in [0, 27]. Proved
from the indexed sum with two `Finset.sum` bounds; the per-column enumeration the AIR-shaped
statement needed is gone. -/
theorem era_range_indexed {fin : Nat → Int} (hb : EraBools fin) (h : eraSelSum fin = 1) :
    0 ≤ eraOf fin ∧ eraOf fin ≤ 27 := by
  have hb' : ∀ i ∈ Finset.range 28, eraSel fin i = 0 ∨ eraSel fin i = 1 := by
    intro i hi
    have hlt : i < 28 := Finset.mem_range.mp hi
    exact hb (5766 + i) (by omega) (by omega)
  have nn : ∀ i ∈ Finset.range 28, 0 ≤ eraSel fin i := by
    intro i hi
    rcases hb' i hi with e | e <;> omega
  have nnp : ∀ i ∈ Finset.range 28, 0 ≤ (i : Int) * eraSel fin i := fun i hi =>
    mul_nonneg (by exact_mod_cast Nat.zero_le i) (nn i hi)
  have le : ∀ i ∈ Finset.range 28, (i : Int) * eraSel fin i ≤ 27 * eraSel fin i := by
    intro i hi
    have hi27 : i ≤ 27 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rcases hb' i hi with e | e
    · simp [e]
    · rw [e]
      omega
  rw [eraOf_eq]
  refine ⟨Finset.sum_nonneg nnp, ?_⟩
  calc ∑ i ∈ Finset.range 28, (i : Int) * eraSel fin i
      ≤ ∑ i ∈ Finset.range 28, 27 * eraSel fin i := Finset.sum_le_sum le
    _ = 27 * eraSelSum fin := (Finset.mul_sum ..).symm
    _ = 27 := by simp [h]

/-- Boolean selectors summing to one give an era in [0, 27]. -/
theorem era_range {fin : Nat → Int} (hb : EraBools fin) (h43 : eraSum fin = 1) :
    0 ≤ eraOf fin ∧ eraOf fin ≤ 27 :=
  era_range_indexed hb (by rwa [eraSelSum_eq])

/-- On the non-terminal branch the era height weighting is 210000 times the era. -/
theorem eraH_eq {fin : Nat → Int} (hterm : fin c_SECBASE_27 = 0) : eraH fin = 210000 * eraOf fin := by
  simp only [eraH, eraOf, hterm]; ring


/-- Non-negative bits with remainder plus borrow equal 209999 give a remainder in [0, 209999]. -/
theorem rem_range {fin : Nat → Int} (hn : BitsNonneg fin) (h42 : remOf fin + borrowOf fin = 209999) :
    0 ≤ remOf fin ∧ remOf fin ≤ 209999 := by
  have hr : 0 ≤ remOf fin := by
    simp only [remOf]
    have := fun c (h1 : 5794 ≤ c) (h2 : c ≤ 5829) => hn c h1 h2
    have a0 := this 5794 (by omega) (by omega)
    have a1 := this 5795 (by omega) (by omega)
    have a2 := this 5796 (by omega) (by omega)
    have a3 := this 5797 (by omega) (by omega)
    have a4 := this 5798 (by omega) (by omega)
    have a5 := this 5799 (by omega) (by omega)
    have a6 := this 5800 (by omega) (by omega)
    have a7 := this 5801 (by omega) (by omega)
    have a8 := this 5802 (by omega) (by omega)
    have a9 := this 5803 (by omega) (by omega)
    have a10 := this 5804 (by omega) (by omega)
    have a11 := this 5805 (by omega) (by omega)
    have a12 := this 5806 (by omega) (by omega)
    have a13 := this 5807 (by omega) (by omega)
    have a14 := this 5808 (by omega) (by omega)
    have a15 := this 5809 (by omega) (by omega)
    have a16 := this 5810 (by omega) (by omega)
    have a17 := this 5811 (by omega) (by omega)
    omega
  have hb : 0 ≤ borrowOf fin := by
    simp only [borrowOf]
    have := fun c (h1 : 5794 ≤ c) (h2 : c ≤ 5829) => hn c h1 h2
    have b0 := this 5812 (by omega) (by omega)
    have b1 := this 5813 (by omega) (by omega)
    have b2 := this 5814 (by omega) (by omega)
    have b3 := this 5815 (by omega) (by omega)
    have b4 := this 5816 (by omega) (by omega)
    have b5 := this 5817 (by omega) (by omega)
    have b6 := this 5818 (by omega) (by omega)
    have b7 := this 5819 (by omega) (by omega)
    have b8 := this 5820 (by omega) (by omega)
    have b9 := this 5821 (by omega) (by omega)
    have b10 := this 5822 (by omega) (by omega)
    have b11 := this 5823 (by omega) (by omega)
    have b12 := this 5824 (by omega) (by omega)
    have b13 := this 5825 (by omega) (by omega)
    have b14 := this 5826 (by omega) (by omega)
    have b15 := this 5827 (by omega) (by omega)
    have b16 := this 5828 (by omega) (by omega)
    have b17 := this 5829 (by omega) (by omega)
    omega
  omega


/-- The emission public-input limb pair read as one integer. -/
def emissionPI (pub_ : Nat → Int) : Int := pub_ 24 + pub_ 25 * 65536

/-- The low emission limb implied by the selected era. -/
def emLo (fin : Nat → Int) : Int :=
  fin c_SECBASE * 61568 + fin c_SECBASE_1 * 30784 + fin c_SECBASE_2 * 48160 + fin c_SECBASE_3 * 24080
  + fin c_SECBASE_4 * 44808 + fin c_SECBASE_5 * 55172 + fin c_SECBASE_6 * 60354 + fin c_SECBASE_7 * 62945
  + fin c_SECBASE_8 * 64240 + fin c_SECBASE_9 * 32120 + fin c_SECBASE_10 * 48828 + fin c_SECBASE_11 * 24414
  + fin c_SECBASE_12 * 12207 + fin c_SECBASE_13 * 6103 + fin c_SECBASE_14 * 3051 + fin c_SECBASE_15 * 1525
  + fin c_SECBASE_16 * 762 + fin c_SECBASE_17 * 381 + fin c_SECBASE_18 * 190 + fin c_SECBASE_19 * 95
  + fin c_SECBASE_20 * 47 + fin c_SECBASE_21 * 23 + fin c_SECBASE_22 * 11 + fin c_SECBASE_23 * 5
  + fin c_SECBASE_24 * 2 + fin c_SECBASE_25 * 1

/-- The high emission limb implied by the selected era. -/
def emHi (fin : Nat → Int) : Int :=
  fin c_SECBASE * 762 + fin c_SECBASE_1 * 381 + fin c_SECBASE_2 * 190 + fin c_SECBASE_3 * 95
  + fin c_SECBASE_4 * 47 + fin c_SECBASE_5 * 23 + fin c_SECBASE_6 * 11 + fin c_SECBASE_7 * 5
  + fin c_SECBASE_8 * 2 + fin c_SECBASE_9 * 1

/-- The two emission limb pins recombine to the subsidy of the selected era. -/
theorem emission_amount {fin pub_ : Nat → Int}
    (h45 : pub_ 24 = emLo fin) (h46 : pub_ 25 = emHi fin) :
    emissionPI pub_ = fin c_SECBASE * 50000000 + fin c_SECBASE_1 * 25000000 + fin c_SECBASE_2 * 12500000 + fin c_SECBASE_3 * 6250000 + fin c_SECBASE_4 * 3125000 + fin c_SECBASE_5 * 1562500 + fin c_SECBASE_6 * 781250 + fin c_SECBASE_7 * 390625 + fin c_SECBASE_8 * 195312 + fin c_SECBASE_9 * 97656 + fin c_SECBASE_10 * 48828 + fin c_SECBASE_11 * 24414 + fin c_SECBASE_12 * 12207 + fin c_SECBASE_13 * 6103 + fin c_SECBASE_14 * 3051 + fin c_SECBASE_15 * 1525 + fin c_SECBASE_16 * 762 + fin c_SECBASE_17 * 381 + fin c_SECBASE_18 * 190 + fin c_SECBASE_19 * 95 + fin c_SECBASE_20 * 47 + fin c_SECBASE_21 * 23 + fin c_SECBASE_22 * 11 + fin c_SECBASE_23 * 5 + fin c_SECBASE_24 * 2 + fin c_SECBASE_25 * 1 := by
  simp only [emissionPI, emLo, emHi, h45, h46]; ring


/-- From the gate satisfactions, the canonical height, its era and the emission amount. -/
theorem emission_at_canonical_height {t : Trace} {fin : Nat → Int} {hgt : Int}
    (hb : EraBools fin) (hn : BitsNonneg fin) (hterm : fin c_SECBASE_27 = 0)
    (h43 : eraSum fin = 1) (h42 : remOf fin + borrowOf fin = 209999)
    (h45 : t.pub_ 24 = emLo fin) (h46 : t.pub_ 25 = emHi fin)
    (h44 : (2130706433 : Int) ∣ (rawHeight t - (eraH fin + remOf fin)))
    (hcanon : 0 ≤ hgt ∧ hgt < 2130706433)
    (hcongr : (2130706433 : Int) ∣ (rawHeight t - hgt)) :
    hgt = cH (eraOf fin) (remOf fin)
    ∧ eraOf fin = hgt / HALVING_INTERVAL
    ∧ emissionPI t.pub_ = fin c_SECBASE * 50000000 + fin c_SECBASE_1 * 25000000 + fin c_SECBASE_2 * 12500000 + fin c_SECBASE_3 * 6250000 + fin c_SECBASE_4 * 3125000 + fin c_SECBASE_5 * 1562500 + fin c_SECBASE_6 * 781250 + fin c_SECBASE_7 * 390625 + fin c_SECBASE_8 * 195312 + fin c_SECBASE_9 * 97656 + fin c_SECBASE_10 * 48828 + fin c_SECBASE_11 * 24414 + fin c_SECBASE_12 * 12207 + fin c_SECBASE_13 * 6103 + fin c_SECBASE_14 * 3051 + fin c_SECBASE_15 * 1525 + fin c_SECBASE_16 * 762 + fin c_SECBASE_17 * 381 + fin c_SECBASE_18 * 190 + fin c_SECBASE_19 * 95 + fin c_SECBASE_20 * 47 + fin c_SECBASE_21 * 23 + fin c_SECBASE_22 * 11 + fin c_SECBASE_23 * 5 + fin c_SECBASE_24 * 2 + fin c_SECBASE_25 * 1 := by
  have he := era_range hb h43
  have hr := rem_range hn h42
  have h44' : (2130706433 : Int) ∣ (rawHeight t - (eraOf fin * HALVING_INTERVAL + remOf fin)) := by
    have hre : eraOf fin * HALVING_INTERVAL + remOf fin = eraH fin + remOf fin := by
      simp only [HALVING_INTERVAL, eraH_eq hterm]; ring
    rw [hre]; exact h44
  obtain ⟨hq, hera, _⟩ := emission_at_height hcanon hcongr he hr h44'
  exact ⟨hq, hera, emission_amount h45 h46⟩

/-- The same conclusion with the coinbase sum in place of the emission public input. -/
theorem coinbase_at_canonical_height {t : Trace} {fin : Nat → Int} {hgt cbSum : Int}
    (hb : EraBools fin) (hn : BitsNonneg fin) (hterm : fin c_SECBASE_27 = 0)
    (h43 : eraSum fin = 1) (h42 : remOf fin + borrowOf fin = 209999)
    (h45 : t.pub_ 24 = emLo fin) (h46 : t.pub_ 25 = emHi fin)
    (h44 : (2130706433 : Int) ∣ (rawHeight t - (eraH fin + remOf fin)))
    (hacb : cbSum = emissionPI t.pub_)
    (hcanon : 0 ≤ hgt ∧ hgt < 2130706433)
    (hcongr : (2130706433 : Int) ∣ (rawHeight t - hgt)) :
    hgt = cH (eraOf fin) (remOf fin)
    ∧ eraOf fin = hgt / HALVING_INTERVAL
    ∧ cbSum = fin c_SECBASE * 50000000 + fin c_SECBASE_1 * 25000000 + fin c_SECBASE_2 * 12500000 + fin c_SECBASE_3 * 6250000 + fin c_SECBASE_4 * 3125000 + fin c_SECBASE_5 * 1562500 + fin c_SECBASE_6 * 781250 + fin c_SECBASE_7 * 390625 + fin c_SECBASE_8 * 195312 + fin c_SECBASE_9 * 97656 + fin c_SECBASE_10 * 48828 + fin c_SECBASE_11 * 24414 + fin c_SECBASE_12 * 12207 + fin c_SECBASE_13 * 6103 + fin c_SECBASE_14 * 3051 + fin c_SECBASE_15 * 1525 + fin c_SECBASE_16 * 762 + fin c_SECBASE_17 * 381 + fin c_SECBASE_18 * 190 + fin c_SECBASE_19 * 95 + fin c_SECBASE_20 * 47 + fin c_SECBASE_21 * 23 + fin c_SECBASE_22 * 11 + fin c_SECBASE_23 * 5 + fin c_SECBASE_24 * 2 + fin c_SECBASE_25 * 1 := by
  obtain ⟨hq, hera, hamt⟩ :=
    emission_at_canonical_height hb hn hterm h43 h42 h45 h46 h44 hcanon hcongr
  exact ⟨hq, hera, by rw [hacb]; exact hamt⟩

end Specie.CV1
