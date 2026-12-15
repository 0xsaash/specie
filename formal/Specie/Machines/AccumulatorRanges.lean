import Specie.Machines.LiftCore
import Specie.Machines.CanonicalLayout
import Specie.Machines.DerivedRanges
import Specie.Gen.ExtractedSecAccum
import Specie.Gen.ExtractedOpStructure
import Specie.Gen.ExtractedSloSeg
import Specie.Gen.ExtractedOccupancy
import Mathlib.Tactic

/-!
Integer bounds for the occupancy accumulators, proved from the AIR's own gates.
The tx counters are bounded elsewhere; this module bounds VSACC, SEGACC, NINACC and RELACC
(and the ASEC fee-sum limbs) so their modular recurrences lift to integers without wrapping.
`Layout.smlast` fires only for `r < segs * h`, so there are exactly `segs` increment rows
however long the padded trace is; the bounds are therefore stated in `segs`.
VSACC needs `segs <= 8191` (baked segment height 32): with per-increment cap 237303 the
total is about 1.94e9, below the field prime p. The segment-height condition is explicit.
Also proved: `has2` is 0/1 and the payload-length weld holds as an integer equation. That
equation is not shown to equal the byte count of the decoded body.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.AccumulatorRanges
open Specie.Trace Specie.Machines.LiftCore Specie.Layout Specie.Machines.DerivedRanges

variable {t : Trace}

-- Each `-- GOLDEN:` line is a gate of the **source/export-matched** AIR: `ci/lean/check_derived_gates.py`

-- IDENTITY: block_tx24_occupancy ogc0
def g_vsacc0 : Gate := Specie.Extracted.Occupancy.ogc0
-- IDENTITY: block_tx24_occupancy ogc1
def g_segacc0 : Gate := Specie.Extracted.Occupancy.ogc1
-- IDENTITY: block_tx24_occupancy ogc2
def g_ninacc0 : Gate := Specie.Extracted.Occupancy.ogc2
-- IDENTITY: block_tx24_occupancy ogc3
def g_relacc0 : Gate := Specie.Extracted.Occupancy.ogc3
-- IDENTITY: block_tx24_occupancy ogc8
def g_vsacc_hold : Gate := Specie.Extracted.Occupancy.ogc8
-- IDENTITY: block_tx24_occupancy ogc9
def g_segacc_hold : Gate := Specie.Extracted.Occupancy.ogc9
-- IDENTITY: block_tx24_occupancy ogc10
def g_ninacc_hold : Gate := Specie.Extracted.Occupancy.ogc10
-- IDENTITY: block_tx24_occupancy ogc11
def g_relacc_hold : Gate := Specie.Extracted.Occupancy.ogc11
-- IDENTITY: block_tx24_slo_seg ogc78
def g_vsacc_step : Gate := Specie.Extracted.SloSeg.ogc78
-- IDENTITY: block_tx24_op_structure ogc421
def g_segacc_step : Gate := Specie.Extracted.OpStructure.ogc421
-- IDENTITY: block_tx24_op_structure ogc422
def g_ninacc_step : Gate := Specie.Extracted.OpStructure.ogc422
-- IDENTITY: block_tx24_op_structure ogc423
def g_relacc_step : Gate := Specie.Extracted.OpStructure.ogc423
-- IDENTITY: block_tx24_slo_seg ogc44
def g_payload_weld : Gate := Specie.Extracted.SloSeg.ogc44
-- IDENTITY: block_tx24_op_structure ogc141
def g_has2_bind : Gate := Specie.Extracted.OpStructure.ogc141

/-- The ASEC fee accumulator's anchor, hold and step gates, as mod-p facts over extracted gates. -/
structure SecAccGates (t : Trace) : Prop where
  /-- The first-row anchor of ASEC; without it ASEC is fixed only up to an additive constant. -/
  asec0_lo : SatModP t Specie.Extracted.SecAccum.ogc0
  asec0_hi : SatModP t Specie.Extracted.SecAccum.ogc1
  /-- The hold gate: ASEC is unchanged on rows that are not segment-last. -/
  hold_lo : SatModP t Specie.Extracted.SecAccum.ogc2
  hold_hi : SatModP t Specie.Extracted.SecAccum.ogc3
  /-- The step gate: ASEC advances by the tx-end-gated fee limb at segment-last rows. -/
  step_lo : SatModP t Specie.Extracted.SecAccum.ogc4
  step_hi : SatModP t Specie.Extracted.SecAccum.ogc5

/-- Assumed bundle of the accumulator gates (anchors, holds, steps, has2 bind, payload weld). -/
structure AccGates (t : Trace) : Prop where
  vsacc0 : SatModP t g_vsacc0
  segacc0 : SatModP t g_segacc0
  ninacc0 : SatModP t g_ninacc0
  relacc0 : SatModP t g_relacc0
  vsacc_hold : SatModP t g_vsacc_hold
  segacc_hold : SatModP t g_segacc_hold
  ninacc_hold : SatModP t g_ninacc_hold
  relacc_hold : SatModP t g_relacc_hold
  vsacc_step : SatModP t g_vsacc_step
  segacc_step : SatModP t g_segacc_step
  ninacc_step : SatModP t g_ninacc_step
  relacc_step : SatModP t g_relacc_step
  has2_bind : SatModP t g_has2_bind
  payload_weld : SatModP t g_payload_weld


/-- `smlast` at row r gives `r < segs * h` and `r % h = h - 1`. -/
theorem smlast_facts {segs h : Nat} (L : Layout segs h t.pp) (r : Nat) (hs : t.pp r 3 = 1) :
    r / h < segs ∧ (r + 1) / h = r / h + 1 := by
  have hsm : r < segs * h ∧ r % h = h - 1 := by
    have h' := hs; rw [L.smlast] at h'
    split at h'
    · rename_i hc; exact hc
    · exact absurd h' (by norm_num)
  have h2 := L.two_le
  have hmod : (r + 1) % h = 0 := by
    rw [Nat.add_mod, hsm.2, Nat.mod_eq_of_lt (by omega : 1 < h), show h - 1 + 1 = h by omega, Nat.mod_self]
  refine ⟨?_, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero hmod)⟩
  have hdm := Nat.div_add_mod r h
  rw [Nat.mul_comm h (r / h)] at hdm
  have : (r / h + 1) * h ≤ segs * h := by
    rw [Nat.succ_mul]
    omega
  exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right this (by omega))


/-- An accumulator advancing by at most W at segment-last rows is bounded by W times min(r/h, segs). -/
theorem acc_core {segs h : Nat} (L : Layout segs h t.pp) (W : Int) (hW : 0 ≤ W)
    (a incr : Nat → Int)
    (hincr : ∀ r, r < t.T → 0 ≤ incr r ∧ incr r ≤ W)
    (h0 : 0 < t.T → a 0 = 0)
    (hstep : ∀ r, r + 1 < t.T → t.pp r 3 = 1 → 0 ≤ a r → a r ≤ W * segs → a (r + 1) = a r + incr r)
    (hhold : ∀ r, r + 1 < t.T → t.pp r 3 ≠ 1 → 0 ≤ a r → a r ≤ W * segs → a (r + 1) = a r) :
    ∀ r, r < t.T → 0 ≤ a r ∧ a r ≤ W * ((r / h : Nat) : Int) ∧ a r ≤ W * (segs : Int) := by
  intro r
  induction r with
  | zero =>
    intro hT
    rw [h0 hT]
    exact ⟨le_refl 0, mul_nonneg hW (Int.ofNat_nonneg _), mul_nonneg hW (Int.ofNat_nonneg _)⟩
  | succ r ih =>
    intro hr
    obtain ⟨hp, hq, hs⟩ := ih (by omega)
    by_cases hsm : t.pp r 3 = 1
    ·
      obtain ⟨hlt, hdiv⟩ := smlast_facts L r hsm
      obtain ⟨hi0, hiW⟩ := hincr r (by omega)
      rw [hstep r hr hsm hp hs]
      have hcast : (((r + 1) / h : Nat) : Int) = ((r / h : Nat) : Int) + 1 := by
        rw [hdiv]; push_cast; ring
      refine ⟨by linarith, ?_, ?_⟩
      · rw [hcast]
        have hexp : W * (((r / h : Nat) : Int) + 1) = W * ((r / h : Nat) : Int) + W := by ring
        rw [hexp]
        linarith
      ·
        have hle : ((r / h : Nat) : Int) + 1 ≤ (segs : Int) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have : W * (((r / h : Nat) : Int) + 1) ≤ W * (segs : Int) := by
          exact mul_le_mul_of_nonneg_left hle hW
        nlinarith [hq, hiW, this]
    ·
      rw [hhold r hr hsm hp hs]
      refine ⟨hp, ?_, hs⟩
      have hmono : ((r / h : Nat) : Int) ≤ (((r + 1) / h : Nat) : Int) :=
        Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.le_succ r))
      have hmul : W * ((r / h : Nat) : Int) ≤ W * (((r + 1) / h : Nat) : Int) :=
        mul_le_mul_of_nonneg_left hmono hW
      exact le_trans hq hmul


/-- NINACC (the delete-segment count) is at most `segs`. -/
theorem ninacc_range {segs h : Nat} (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (A : AccGates t)
    (hsegs : (segs : Int) + 1 < 2130706433) :
    ∀ r, r < t.T → 0 ≤ t.main r 5027 ∧ t.main r 5027 ≤ ((r / h : Nat) : Int) ∧ t.main r 5027 ≤ (segs : Int) := by
  have hb : ∀ r, r < t.T → 0 ≤ t.main r 2954 ∧ t.main r 2954 ≤ 1 := by
    intro r hr; rcases B.b 2954 (by decide) r hr with e | e <;> simp only [e] <;> norm_num
  have key := acc_core (t := t) L 1 (by norm_num) (fun r => t.main r 5027) (fun r => t.main r 2954)
    (by intro r hr; simpa using hb r hr)
    (by
      intro hT
      have g := modp_first A.ninacc0 hT
      simp only [g_ninacc0, Specie.Extracted.Occupancy.ogc2, one_mul] at g
      have c0 := C.main 0 5027
      show t.main 0 5027 = 0
      exact lift1 C.prime g (by omega))
    (by
      intro r hr hsm hp hs
      replace hp : 0 ≤ t.main r 5027 := hp
      replace hs : t.main r 5027 ≤ 1 * (segs : Int) := hs
      show t.main (r + 1) 5027 = t.main r 5027 + t.main r 2954
      have g := modp_interior A.ninacc_step r hr
      simp only [g_ninacc_step, Specie.Extracted.OpStructure.ogc422, hsm, one_mul] at g
      have cn := C.main (r + 1) 5027
      obtain ⟨hi0, hi1⟩ := hb r (by omega)
      have := lift1 C.prime g (by simp only [one_mul] at hs; omega)
      omega)
    (by
      intro r hr hsm hp hs
      replace hp : 0 ≤ t.main r 5027 := hp
      replace hs : t.main r 5027 ≤ 1 * (segs : Int) := hs
      show t.main (r + 1) 5027 = t.main r 5027
      have h30 : t.pp r 3 = 0 := by
        rcases C.pp01 r 3 (by decide) with e | e
        · exact e
        · exact absurd e hsm
      have g := modp_interior A.ninacc_hold r hr
      simp only [g_ninacc_hold, Specie.Extracted.Occupancy.ogc10, h30, sub_zero, one_mul] at g
      have cn := C.main (r + 1) 5027
      have := lift1 C.prime g (by simp only [one_mul] at hs; omega)
      omega)
  intro r hr
  obtain ⟨p1, p2, p3⟩ := key r hr
  exact ⟨p1, by simpa using p2, by simpa using p3⟩

/-- RELACC (the release-segment count) is at most `segs`. -/
theorem relacc_range {segs h : Nat} (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (A : AccGates t)
    (hsegs : (segs : Int) + 1 < 2130706433) :
    ∀ r, r < t.T → 0 ≤ t.main r 5388 ∧ t.main r 5388 ≤ ((r / h : Nat) : Int) ∧ t.main r 5388 ≤ (segs : Int) := by
  have hb : ∀ r, r < t.T → 0 ≤ t.main r 4375 ∧ t.main r 4375 ≤ 1 := by
    intro r hr; rcases B.b 4375 (by decide) r hr with e | e <;> simp only [e] <;> norm_num
  have key := acc_core (t := t) L 1 (by norm_num) (fun r => t.main r 5388) (fun r => t.main r 4375)
    (by intro r hr; simpa using hb r hr)
    (by intro hT
        have g := modp_first A.relacc0 hT
        simp only [g_relacc0, Specie.Extracted.Occupancy.ogc3, one_mul] at g
        have c0 := C.main 0 5388
        show t.main 0 5388 = 0
        exact lift1 C.prime g (by omega))
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5388 := hp
        replace hs : t.main r 5388 ≤ 1 * (segs : Int) := hs
        show t.main (r + 1) 5388 = t.main r 5388 + t.main r 4375
        have g := modp_interior A.relacc_step r hr
        simp only [g_relacc_step, Specie.Extracted.OpStructure.ogc423, hsm, one_mul] at g
        have cn := C.main (r + 1) 5388
        obtain ⟨hi0, hi1⟩ := hb r (by omega)
        have := lift1 C.prime g (by simp only [one_mul] at hs; omega)
        omega)
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5388 := hp
        replace hs : t.main r 5388 ≤ 1 * (segs : Int) := hs
        show t.main (r + 1) 5388 = t.main r 5388
        have h30 : t.pp r 3 = 0 := by
          rcases C.pp01 r 3 (by decide) with e | e
          · exact e
          · exact absurd e hsm
        have g := modp_interior A.relacc_hold r hr
        simp only [g_relacc_hold, Specie.Extracted.Occupancy.ogc11, h30, sub_zero, one_mul] at g
        have cn := C.main (r + 1) 5388
        have := lift1 C.prime g (by simp only [one_mul] at hs; omega)
        omega)
  intro r hr
  obtain ⟨p1, p2, p3⟩ := key r hr
  exact ⟨p1, by simpa using p2, by simpa using p3⟩

/-- RELACC's recurrence over the integers, exported so its value can be identified. -/
theorem relacc_rec {segs h : Nat} (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (A : AccGates t)
    (hsegs : (segs : Int) + 1 < 2130706433) :
    (0 < t.T → t.main 0 5388 = 0)
    ∧ (∀ r, r + 1 < t.T → t.pp r 3 = 1 → t.main (r + 1) 5388 = t.main r 5388 + t.main r 4375)
    ∧ (∀ r, r + 1 < t.T → t.pp r 3 = 0 → t.main (r + 1) 5388 = t.main r 5388) := by
  have hrng := relacc_range C B L A hsegs
  refine ⟨?_, ?_, ?_⟩
  · intro hT
    have g := modp_first A.relacc0 hT
    simp only [g_relacc0, Specie.Extracted.Occupancy.ogc3, one_mul] at g
    have c0 := C.main 0 5388
    exact lift1 C.prime g (by omega)
  · intro r hr hsm
    have g := modp_interior A.relacc_step r hr
    simp only [g_relacc_step, Specie.Extracted.OpStructure.ogc423, hsm, one_mul] at g
    have cn := C.main (r + 1) 5388
    obtain ⟨hp, _, hs⟩ := hrng r (by omega)
    have hi := B.b 4375 (by decide) r (by omega)
    have hib := b01_range hi
    have := lift1 C.prime g (by omega)
    omega
  · intro r hr h30
    have g := modp_interior A.relacc_hold r hr
    simp only [g_relacc_hold, Specie.Extracted.Occupancy.ogc11, h30, sub_zero, one_mul] at g
    have cn := C.main (r + 1) 5388
    obtain ⟨hp, _, hs⟩ := hrng r (by omega)
    have := lift1 C.prime g (by omega)
    omega

/-- ASEC low limb is the sum of tx-end sec-fee low limbs, at most 65535 * segs. -/
theorem secacc_lo_range {segs h : Nat} (C : Canon t) (B : Bools t) (D : DRanges t)
    (L : Layout segs h t.pp) (S : SecAccGates t)
    (hsegs : 65535 * ((segs : Int) + 1) < 2130706433) :
    ∀ r, r < t.T → 0 ≤ t.main r 5941 ∧ t.main r 5941 ≤ 65535 * (segs : Int) := by
  have hb : ∀ r, r < t.T → 0 ≤ t.main r 2963 * t.main r 5864
      ∧ t.main r 2963 * t.main r 5864 ≤ 65535 := by
    intro r hr
    rcases D.b01 2963 (by decide) r hr with e | e
    · simp only [e, zero_mul]; norm_num
    · obtain ⟨glo, ghi⟩ := D.gr 5864 2963 0 65535 (by decide) r hr (by simp only [e]; norm_num)
      simp only [e, one_mul]; omega
  have key := acc_core (t := t) L 65535 (by norm_num) (fun r => t.main r 5941)
    (fun r => t.main r 2963 * t.main r 5864)
    (by intro r hr; exact hb r hr)
    (by intro hT
        have g := modp_first S.asec0_lo hT
        simp only [Specie.Extracted.SecAccum.ogc0, one_mul] at g
        have c0 := C.main 0 5941
        show t.main 0 5941 = 0
        exact lift1 C.prime g (by omega))
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5941 := hp
        replace hs : t.main r 5941 ≤ 65535 * (segs : Int) := hs
        show t.main (r + 1) 5941 = t.main r 5941 + t.main r 2963 * t.main r 5864
        have g := modp_interior S.step_lo r hr
        simp only [Specie.Extracted.SecAccum.ogc4, hsm, one_mul] at g
        have cn := C.main (r + 1) 5941
        obtain ⟨hi0, hi1⟩ := hb r (by omega)
        have := lift1 C.prime g (by omega)
        omega)
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5941 := hp
        replace hs : t.main r 5941 ≤ 65535 * (segs : Int) := hs
        show t.main (r + 1) 5941 = t.main r 5941
        have h30 : t.pp r 3 = 0 := by
          rcases C.pp01 r 3 (by decide) with e | e
          · exact e
          · exact absurd e hsm
        have g := modp_interior S.hold_lo r hr
        simp only [Specie.Extracted.SecAccum.ogc2, h30, sub_zero, one_mul] at g
        have cn := C.main (r + 1) 5941
        have := lift1 C.prime g (by omega)
        omega)
  intro r hr
  obtain ⟨p1, _, p3⟩ := key r hr
  exact ⟨p1, by simpa using p3⟩

/-- ASEC high limb is the sum of tx-end sec-fee high limbs, at most 65535 * segs. -/
theorem secacc_hi_range {segs h : Nat} (C : Canon t) (B : Bools t) (D : DRanges t)
    (L : Layout segs h t.pp) (S : SecAccGates t)
    (hsegs : 65535 * ((segs : Int) + 1) < 2130706433) :
    ∀ r, r < t.T → 0 ≤ t.main r 5942 ∧ t.main r 5942 ≤ 65535 * (segs : Int) := by
  have hb : ∀ r, r < t.T → 0 ≤ t.main r 2963 * t.main r 5865
      ∧ t.main r 2963 * t.main r 5865 ≤ 65535 := by
    intro r hr
    rcases D.b01 2963 (by decide) r hr with e | e
    · simp only [e, zero_mul]; norm_num
    · obtain ⟨glo, ghi⟩ := D.gr 5865 2963 0 65535 (by decide) r hr (by simp only [e]; norm_num)
      simp only [e, one_mul]; omega
  have key := acc_core (t := t) L 65535 (by norm_num) (fun r => t.main r 5942)
    (fun r => t.main r 2963 * t.main r 5865)
    (by intro r hr; exact hb r hr)
    (by intro hT
        have g := modp_first S.asec0_hi hT
        simp only [Specie.Extracted.SecAccum.ogc1, one_mul] at g
        have c0 := C.main 0 5942
        show t.main 0 5942 = 0
        exact lift1 C.prime g (by omega))
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5942 := hp
        replace hs : t.main r 5942 ≤ 65535 * (segs : Int) := hs
        show t.main (r + 1) 5942 = t.main r 5942 + t.main r 2963 * t.main r 5865
        have g := modp_interior S.step_hi r hr
        simp only [Specie.Extracted.SecAccum.ogc5, hsm, one_mul] at g
        have cn := C.main (r + 1) 5942
        obtain ⟨hi0, hi1⟩ := hb r (by omega)
        have := lift1 C.prime g (by omega)
        omega)
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5942 := hp
        replace hs : t.main r 5942 ≤ 65535 * (segs : Int) := hs
        show t.main (r + 1) 5942 = t.main r 5942
        have h30 : t.pp r 3 = 0 := by
          rcases C.pp01 r 3 (by decide) with e | e
          · exact e
          · exact absurd e hsm
        have g := modp_interior S.hold_hi r hr
        simp only [Specie.Extracted.SecAccum.ogc3, h30, sub_zero, one_mul] at g
        have cn := C.main (r + 1) 5942
        have := lift1 C.prime g (by omega)
        omega)
  intro r hr
  obtain ⟨p1, _, p3⟩ := key r hr
  exact ⟨p1, by simpa using p3⟩

/-- The ASEC recurrence over the integers for both limbs. -/
theorem asec_rec {segs h : Nat} (C : Canon t) (B : Bools t) (D : DRanges t)
    (L : Layout segs h t.pp) (S : SecAccGates t)
    (hsegs : 65535 * ((segs : Int) + 1) < 2130706433) :
    (0 < t.T → t.main 0 5941 = 0 ∧ t.main 0 5942 = 0)
    ∧ (∀ r, r + 1 < t.T → t.pp r 3 = 1 →
        t.main (r + 1) 5941 = t.main r 5941 + t.main r 2963 * t.main r 5864
        ∧ t.main (r + 1) 5942 = t.main r 5942 + t.main r 2963 * t.main r 5865)
    ∧ (∀ r, r + 1 < t.T → t.pp r 3 = 0 →
        t.main (r + 1) 5941 = t.main r 5941 ∧ t.main (r + 1) 5942 = t.main r 5942) := by
  have hbl : ∀ r, r < t.T → 0 ≤ t.main r 2963 * t.main r 5864 ∧ t.main r 2963 * t.main r 5864 ≤ 65535 := by
    intro r hr
    rcases D.b01 2963 (by decide) r hr with e | e
    · simp only [e, zero_mul]; norm_num
    · obtain ⟨glo, ghi⟩ := D.gr 5864 2963 0 65535 (by decide) r hr (by simp only [e]; norm_num)
      simp only [e, one_mul]; omega
  have hbh : ∀ r, r < t.T → 0 ≤ t.main r 2963 * t.main r 5865 ∧ t.main r 2963 * t.main r 5865 ≤ 65535 := by
    intro r hr
    rcases D.b01 2963 (by decide) r hr with e | e
    · simp only [e, zero_mul]; norm_num
    · obtain ⟨glo, ghi⟩ := D.gr 5865 2963 0 65535 (by decide) r hr (by simp only [e]; norm_num)
      simp only [e, one_mul]; omega
  have hlo := secacc_lo_range C B D L S hsegs
  have hhi := secacc_hi_range C B D L S hsegs
  refine ⟨?_, ?_, ?_⟩
  · intro hT
    have glo := modp_first S.asec0_lo hT
    have ghi := modp_first S.asec0_hi hT
    simp only [Specie.Extracted.SecAccum.ogc0, one_mul] at glo
    simp only [Specie.Extracted.SecAccum.ogc1, one_mul] at ghi
    have c0l := C.main 0 5941
    have c0h := C.main 0 5942
    exact ⟨lift1 C.prime glo (by omega), lift1 C.prime ghi (by omega)⟩
  · intro r hr hsm
    have glo := modp_interior S.step_lo r hr
    have ghi := modp_interior S.step_hi r hr
    simp only [Specie.Extracted.SecAccum.ogc4, hsm, one_mul] at glo
    simp only [Specie.Extracted.SecAccum.ogc5, hsm, one_mul] at ghi
    have cnl := C.main (r + 1) 5941
    have cnh := C.main (r + 1) 5942
    obtain ⟨pl, hslo⟩ := hlo r (by omega)
    obtain ⟨ph, hshi⟩ := hhi r (by omega)
    obtain ⟨il0, il1⟩ := hbl r (by omega)
    obtain ⟨ih0, ih1⟩ := hbh r (by omega)
    have el := lift1 C.prime glo (by omega)
    have eh := lift1 C.prime ghi (by omega)
    exact ⟨by omega, by omega⟩
  · intro r hr h30
    have glo := modp_interior S.hold_lo r hr
    have ghi := modp_interior S.hold_hi r hr
    simp only [Specie.Extracted.SecAccum.ogc2, h30, sub_zero, one_mul] at glo
    simp only [Specie.Extracted.SecAccum.ogc3, h30, sub_zero, one_mul] at ghi
    have cnl := C.main (r + 1) 5941
    have cnh := C.main (r + 1) 5942
    obtain ⟨pl, hslo⟩ := hlo r (by omega)
    obtain ⟨ph, hshi⟩ := hhi r (by omega)
    have el := lift1 C.prime glo (by omega)
    have eh := lift1 C.prime ghi (by omega)
    exact ⟨by omega, by omega⟩

/-- SEGACC (running segment count) is at most 6 * segs. -/
theorem segacc_range {segs h : Nat} (C : Canon t) (B : Bools t) (D : DRanges t) (L : Layout segs h t.pp)
    (A : AccGates t) (hsegs : 7 * ((segs : Int) + 1) < 2130706433) :
    ∀ r, r < t.T → 0 ≤ t.main r 5026 ∧ t.main r 5026 ≤ 7 * ((r / h : Nat) : Int)
      ∧ t.main r 5026 ≤ 7 * (segs : Int) := by
  set inc : Nat → Int := fun r => t.pp r 6 + t.main r 4608 + t.main r 2954 + t.main r 2959
    + t.main r 4374 + t.main r 4376 + t.main r 4375 with hinc
  have hb : ∀ r, r < t.T → 0 ≤ inc r ∧ inc r ≤ 7 := by
    intro r hr
    have e6 := C.pp01 r 6 (by decide)
    have e1 := B.b 4608 (by decide) r hr
    have e2 := B.b 2954 (by decide) r hr
    have e3 := D.b01 2959 (by decide) r hr
    have e4 := B.b 4374 (by decide) r hr
    have e5 := B.b 4376 (by decide) r hr
    have e7 := B.b 4375 (by decide) r hr
    simp only [hinc]
    rcases e6 with f6 | f6 <;> rcases e1 with f1 | f1 <;> rcases e2 with f2 | f2 <;>
      rcases e3 with f3 | f3 <;> rcases e4 with f4 | f4 <;> rcases e5 with f5 | f5 <;>
      rcases e7 with f7 | f7 <;>
      simp only [f6, f1, f2, f3, f4, f5, f7] <;> norm_num
  have key := acc_core (t := t) L 7 (by norm_num) (fun r => t.main r 5026) inc
    (by intro r hr; exact hb r hr)
    (by intro hT
        have g := modp_first A.segacc0 hT
        simp only [g_segacc0, Specie.Extracted.Occupancy.ogc1, one_mul] at g
        have c0 := C.main 0 5026
        show t.main 0 5026 = 0
        exact lift1 C.prime g (by omega))
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5026 := hp
        replace hs : t.main r 5026 ≤ 7 * (segs : Int) := hs
        show t.main (r + 1) 5026 = t.main r 5026 + inc r
        have g := modp_interior A.segacc_step r hr
        simp only [g_segacc_step, Specie.Extracted.OpStructure.ogc421, hsm, one_mul] at g
        have cn := C.main (r + 1) 5026
        obtain ⟨hi0, hi6⟩ := hb r (by omega)
        simp only [hinc] at hi0 hi6 ⊢
        have := lift1 C.prime g (by omega)
        omega)
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5026 := hp
        replace hs : t.main r 5026 ≤ 7 * (segs : Int) := hs
        show t.main (r + 1) 5026 = t.main r 5026
        have h30 : t.pp r 3 = 0 := by
          rcases C.pp01 r 3 (by decide) with e | e
          · exact e
          · exact absurd e hsm
        have g := modp_interior A.segacc_hold r hr
        simp only [g_segacc_hold, Specie.Extracted.Occupancy.ogc9, h30, sub_zero, one_mul] at g
        have cn := C.main (r + 1) 5026
        have := lift1 C.prime g (by omega)
        omega)
  intro r hr
  exact key r hr

/-- VSACC (sum of per-tx vsize) is at most 237303 * segs, using the NIN/NOUT caps of 32. -/
theorem vsacc_range {segs h : Nat} (C : Canon t) (B : Bools t) (D : DRanges t) (L : Layout segs h t.pp)
    (A : AccGates t) (hsegs : 237303 * ((segs : Int) + 1) < 2130706433) :
    ∀ r, r < t.T → 0 ≤ t.main r 5025 ∧ t.main r 5025 ≤ 237303 * ((r / h : Nat) : Int)
      ∧ t.main r 5025 ≤ 237303 * (segs : Int) := by
  set inc : Nat → Int := fun r => t.main r 2963 * (19 + t.main r 4378 * 156 + t.main r 4380 * 200
    + t.main r 4827 * 7300 + t.main r 4828 * 104) with hinc
  have hb : ∀ r, r < t.T → 0 ≤ inc r ∧ inc r ≤ 237303 := by
    intro r hr
    simp only [hinc]
    rcases D.b01 2963 (by decide) r hr with e0 | e0
    · simp only [e0]; norm_num
    ·
      have hne : t.main r 2963 ≠ 0 := by rw [e0]; norm_num
      obtain ⟨hn0, hn32⟩ := D.gr 4827 2963 0 32 (by decide) r hr hne
      obtain ⟨hm0, hm32⟩ := D.gr 4828 2963 0 32 (by decide) r hr hne
      rcases B.b 4378 (by decide) r hr with f1 | f1 <;> rcases B.b 4380 (by decide) r hr with f2 | f2 <;>
        simp only [e0, f1, f2, one_mul] <;> constructor <;> nlinarith
  have key := acc_core (t := t) L 237303 (by norm_num) (fun r => t.main r 5025) inc
    (by intro r hr; exact hb r hr)
    (by intro hT
        have g := modp_first A.vsacc0 hT
        simp only [g_vsacc0, Specie.Extracted.Occupancy.ogc0, one_mul] at g
        have c0 := C.main 0 5025
        show t.main 0 5025 = 0
        exact lift1 C.prime g (by omega))
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5025 := hp
        replace hs : t.main r 5025 ≤ 237303 * (segs : Int) := hs
        show t.main (r + 1) 5025 = t.main r 5025 + inc r
        have g := modp_interior A.vsacc_step r hr
        simp only [g_vsacc_step, Specie.Extracted.SloSeg.ogc78, hsm, one_mul] at g
        have cn := C.main (r + 1) 5025
        obtain ⟨hi0, hiW⟩ := hb r (by omega)
        simp only [hinc] at hi0 hiW ⊢
        have := lift1 C.prime g (by omega)
        omega)
    (by intro r hr hsm hp hs
        replace hp : 0 ≤ t.main r 5025 := hp
        replace hs : t.main r 5025 ≤ 237303 * (segs : Int) := hs
        show t.main (r + 1) 5025 = t.main r 5025
        have h30 : t.pp r 3 = 0 := by
          rcases C.pp01 r 3 (by decide) with e | e
          · exact e
          · exact absurd e hsm
        have g := modp_interior A.vsacc_hold r hr
        simp only [g_vsacc_hold, Specie.Extracted.Occupancy.ogc8, h30, sub_zero, one_mul] at g
        have cn := C.main (r + 1) 5025
        have := lift1 C.prime g (by omega)
        omega)
  intro r hr
  exact key r hr


/-- `has2` is 0 or 1, derived from the geometry of segment 1. -/
theorem has2_bool {segs h : Nat} (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (A : AccGates t)
    (hsegs2 : 2 ≤ segs) (hTge : segs * h ≤ t.T) :
    t.pub_ 144 = 0 ∨ t.pub_ 144 = 1 := by
  have h2 := L.two_le
  have hmul : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  have hrT : h < t.T := by omega
  have hlt : h < segs * h := by omega
  have hs1 : t.pp h 36 = 1 := by
    rw [L.is_seg1]
    have : h ≤ h ∧ h < 2 * h ∧ h < segs * h := ⟨le_refl h, by omega, hlt⟩
    simp only [if_pos this]
  have hs0 : t.pp h 0 = 1 := by
    rw [L.sc0]
    have : h < segs * h ∧ h % h = 0 := ⟨hlt, Nat.mod_self h⟩
    simp only [if_pos this]
  have g := A.has2_bind h hrT
  simp only [g_has2_bind, Specie.Extracted.OpStructure.ogc141, hs1, hs0, one_mul, mul_one] at g
  have cp := C.pub 144
  have cm := C.main h 4608
  have heq : t.pub_ 144 - t.main h 4608 = 0 := lift1 C.prime g (by omega)
  rcases B.b 4608 (by decide) h hrT with e | e
  · left; omega
  · right; omega


/-- The delete-segment count at the row where the payload-length weld reads the accumulators. -/
theorem delete_segment_count {segs h : Nat} (C : Canon t) (B : Bools t) (L : Layout segs h t.pp)
    (A : AccGates t) (hsegs : (segs : Int) + 1 < 2130706433) (r : Nat) (hr : r < t.T) :
    0 ≤ t.main r 5027 ∧ t.main r 5027 ≤ (segs : Int) :=
  let ⟨h0, _, h2⟩ := ninacc_range C B L A hsegs r hr
  ⟨h0, h2⟩


/-- `segs <= 13797` from the class height bound and `19 <= h`. -/
theorem segs_le_generic {segs h : Nat} (hpad : segs * h < t.T) (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    segs ≤ 13797 := by
  by_contra hc
  have h1 : 13798 * 19 ≤ segs * h := Nat.mul_le_mul (by omega) h19
  omega

/-- `segs <= 8191` when the segment height is at least 32. -/
theorem segs_le_baked {segs h : Nat} (hpad : segs * h < t.T) (hT18 : t.T ≤ 262144) (h32' : 32 ≤ h) :
    segs ≤ 8191 := by
  by_contra hc
  have h1 : 8192 * 32 ≤ segs * h := Nat.mul_le_mul (by omega) h32'
  omega


/-- The premises the accumulator corollaries consume, assembled from `ModPremises` plus three inputs. -/
structure AccPremises (t : Trace) (segs h : Nat) : Prop where
  canon : Canon t
  bools : Bools t
  dranges : DRanges t
  layout : Layout segs h t.pp
  gates : AccGates t
  hpad : segs * h < t.T
  hT18 : t.T ≤ 262144
  h32' : 32 ≤ h
  hsegs2 : 2 ≤ segs

namespace AccPremises
variable {segs h : Nat}

theorem segs_le (M : AccPremises t segs h) : segs ≤ 8191 := segs_le_baked M.hpad M.hT18 M.h32'

/-- `has2` is 0 or 1. -/
theorem has2 (M : AccPremises t segs h) : t.pub_ 144 = 0 ∨ t.pub_ 144 = 1 :=
  has2_bool M.canon M.bools M.layout M.gates M.hsegs2 (le_of_lt M.hpad)

theorem vsacc (M : AccPremises t segs h) (r : Nat) (hr : r < t.T) : 0 ≤ t.main r 5025 ∧ t.main r 5025 ≤ 237303 * (segs : Int) :=
  let ⟨a, _, c⟩ := vsacc_range M.canon M.bools M.dranges M.layout M.gates
    (by have := segs_le M; push_cast; omega) r hr
  ⟨a, c⟩

theorem relacc (M : AccPremises t segs h) (r : Nat) (hr : r < t.T) : 0 ≤ t.main r 5388 ∧ t.main r 5388 ≤ (segs : Int) :=
  let ⟨a, _, c⟩ := relacc_range M.canon M.bools M.layout M.gates
    (by have := segs_le M; push_cast; omega) r hr
  ⟨a, c⟩

theorem ninacc (M : AccPremises t segs h) (r : Nat) (hr : r < t.T) : 0 ≤ t.main r 5027 ∧ t.main r 5027 ≤ (segs : Int) :=
  let ⟨a, _, c⟩ := ninacc_range M.canon M.bools M.layout M.gates
    (by have := segs_le M; push_cast; omega) r hr
  ⟨a, c⟩

theorem segacc (M : AccPremises t segs h) (r : Nat) (hr : r < t.T) : 0 ≤ t.main r 5026 ∧ t.main r 5026 ≤ 7 * (segs : Int) :=
  let ⟨a, _, c⟩ := segacc_range M.canon M.bools M.dranges M.layout M.gates
    (by have := segs_le M; push_cast; omega) r hr
  ⟨a, c⟩

end AccPremises

/-- The payload-length weld as an integer equation below p. -/
theorem payload_len_integer {segs h : Nat} (M : AccPremises t segs h) (hT : 0 < t.T) :
    t.pub_ 158 = t.main (t.T - 1) 5025
        + t.main (t.T - 1) 2963 * (19 + t.main (t.T - 1) 4378 * 156 + t.main (t.T - 1) 4380 * 200
          + t.main (t.T - 1) 4827 * 7300 + t.main (t.T - 1) 4828 * 104)
        + (13 + (1 + t.pub_ 144) * 56)
        + (t.main (t.T - 1) 5388 + t.main (t.T - 1) 4375) * 152
      ∧ 0 ≤ t.pub_ 158 ∧ t.pub_ 158 < 2130706433 := by
  have hr : t.T - 1 < t.T := by omega
  have hlast : (t.T - 1) + 1 = t.T := by omega
  set r := t.T - 1 with hrdef
  obtain ⟨hv0, hv1⟩ := M.vsacc r hr
  obtain ⟨hl0, hl1⟩ := M.relacc r hr
  have hsegs := M.segs_le
  have hsegsI : (segs : Int) ≤ 8191 := by exact_mod_cast hsegs
  have hinc : 0 ≤ t.main r 2963 * (19 + t.main r 4378 * 156 + t.main r 4380 * 200
      + t.main r 4827 * 7300 + t.main r 4828 * 104)
      ∧ t.main r 2963 * (19 + t.main r 4378 * 156 + t.main r 4380 * 200
      + t.main r 4827 * 7300 + t.main r 4828 * 104) ≤ 237303 := by
    rcases M.dranges.b01 2963 (by decide) r hr with e0 | e0
    · simp only [e0]; norm_num
    · have hne : t.main r 2963 ≠ 0 := by rw [e0]; norm_num
      obtain ⟨hn0, hn32⟩ := M.dranges.gr 4827 2963 0 32 (by decide) r hr hne
      obtain ⟨hm0, hm32⟩ := M.dranges.gr 4828 2963 0 32 (by decide) r hr hne
      rcases M.bools.b 4378 (by decide) r hr with f1 | f1 <;>
        rcases M.bools.b 4380 (by decide) r hr with f2 | f2 <;>
        simp only [e0, f1, f2, one_mul] <;> constructor <;> nlinarith
  obtain ⟨hi0, hi1⟩ := hinc
  have hsrel := M.bools.b 4375 (by decide) r hr
  have hhas2 := M.has2
  have cp := M.canon.pub 158
  have g := modp_last M.gates.payload_weld r hlast
  simp only [g_payload_weld, Specie.Extracted.SloSeg.ogc44, one_mul] at g
  have hlift : t.main r 5025
        + t.main r 2963 * (19 + t.main r 4378 * 156 + t.main r 4380 * 200
          + t.main r 4827 * 7300 + t.main r 4828 * 104)
        + (13 + (1 + t.pub_ 144) * 56)
        + (t.main r 5388 + t.main r 4375) * 152 - t.pub_ 158 = 0 := by
    refine lift1 M.canon.prime (by linarith [g]) ?_
    rcases hsrel with e | e <;> rcases hhas2 with f | f <;> simp only [e, f] <;> constructor <;> nlinarith
  refine ⟨by linarith, cp.1, cp.2⟩

end Specie.Machines.AccumulatorRanges
