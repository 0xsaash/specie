import Specie.Gen.WitnessBool
import Specie.Machines.WitnessOf
import Specie.Machines.ConstructProbe
import Specie.Machines.EnvOf
import Specie.Machines.WitnessSel
import Mathlib.Tactic

/-!
The three bridge op selectors are mutually exclusive, so their sum is 0 or 1.
The hold guards multiply the layout flag pp 1 by the sum SLOCKW + SRELW + SREGW (columns 4374,
4375, 4376). Booleanity of each cell alone allows a sum of 2 or 3; the sum is 0/1 only because the
witness sets the three from one op type `ot r` (`opPreds`), so at most one can hold.
The guard lemma over an arbitrary witness cannot prove this, so it is discharged here for a trace
built from a `SelData`. The second threaded guard, ((pp 1 - pp 32) - SCB2C1) * ISACT, is also
shown 0/1, using that SCB2 is off at row 1 when each segment has at least two rows.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.BridgeSelOneHot

open Specie.Trace Specie.Machines.ConstructProbe Specie.Gen.WitnessBool

/-- At most one bridge op per row: the selector sum is 0 or 1. -/
theorem bridge_sel_sum_01 (ot : Nat → Option Nat) (s : SelData) (hop : opPreds ot s) (r : Nat) :
    (witOf s).SLOCKW r + (witOf s).SRELW r + (witOf s).SREGW r = 0
  ∨ (witOf s).SLOCKW r + (witOf s).SRELW r + (witOf s).SREGW r = 1 := by
  obtain ⟨-, -, -, hL, hG, hR, -⟩ := hop
  simp only [witOf, hL, hG, hR]
  cases hv : ot r with
  | none => simp
  | some k =>
      by_cases h3 : k = 3
      · subst h3; simp
      · by_cases h4 : k = 4
        · subst h4; simp
        · by_cases h5 : k = 5
          · subst h5; simp
          · simp [h3, h4, h5]

/-- The trace's selector columns 4374-4376 sum to the witness selectors' sum. -/
theorem trace_sum_eq (T : Nat) (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    (traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired) pp pub).main r 4374
      + (traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired) pp pub).main r 4375
      + (traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired) pp pub).main r 4376
    = (witOf s).SLOCKW r + (witOf s).SRELW r + (witOf s).SREGW r := rfl

/-- The bridge hold guard pp 1 * (selector sum) is 0 or 1 for a trace built from a SelData. -/
theorem holdGuard_bridge_sum (segs h n T : Nat) (ot : Nat → Option Nat) (s : SelData) (hop : opPreds ot s)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    ((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
        (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 1)
      * (((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
            (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4374
        + (traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
            (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4375)
        + (traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
            (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4376) = 0
  ∨ ((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
        (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 1)
      * (((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
            (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4374
        + (traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
            (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4375)
        + (traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
            (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4376) = 1 := by
  have hsum := bridge_sel_sum_01 ot s hop r
  have hpp : (Specie.Machines.LayoutJoint.ppAll segs h n) r 1 = 0
           ∨ (Specie.Machines.LayoutJoint.ppAll segs h n) r 1 = 1 := by
    rw [Specie.Machines.EnvOf.pp_1]
    first | (split_ifs <;> simp) | simp
  show (Specie.Machines.LayoutJoint.ppAll segs h n) r 1 * _ = 0
     ∨ (Specie.Machines.LayoutJoint.ppAll segs h n) r 1 * _ = 1
  rcases hpp with hp | hp <;> rcases hsum with hs | hs <;>
    rw [hp, show ((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4374
        + (traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4375)
        + (traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4376
        = (witOf s).SLOCKW r + (witOf s).SRELW r + (witOf s).SREGW r from rfl, hs] <;> simp



/-- For a block-determined witness SCB2 is zero at row 1. -/
theorem scb2_row1_zero (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld : Nat) (rest : SelData)
    (h2 : 2 ≤ h) :
    (witOf (Specie.Machines.WitnessSel.selDataOfBlock H b h segSpecs pl ld rest)).SCB2 1 = 0 := by
  have : (1 : Nat) / h = 0 := Nat.div_eq_of_lt (by omega)
  simp [witOf, Specie.Machines.WitnessSel.selDataOfBlock, this]

/-- The SCB2 hold guard is 0 or 1 given 2 <= h and SCB2 off at row 1. -/
theorem holdGuard_scb2 (segs h n T : Nat) (s : SelData) (h2 : 2 ≤ h)
    (hscb : (witOf s).SCB2 1 = 0)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    ((((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 1)
      - ((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 32))
      - ((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4824))
      * ((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 2953) = 0
  ∨ ((((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 1)
      - ((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 32))
      - ((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4824))
      * ((traceOfFree T (Specie.Machines.WitnessOf.frOf (witOf s) wired)
          (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 2953) = 1 := by
  show ((Specie.Machines.LayoutJoint.ppAll segs h n r 1 - Specie.Machines.LayoutJoint.ppAll segs h n r 32)
          - Specie.Machines.LayoutJoint.ppAll segs h n r 1 * (witOf s).SCB2 r)
        * (witOf s).ISACT r = 0
     ∨ ((Specie.Machines.LayoutJoint.ppAll segs h n r 1 - Specie.Machines.LayoutJoint.ppAll segs h n r 32)
          - Specie.Machines.LayoutJoint.ppAll segs h n r 1 * (witOf s).SCB2 r)
        * (witOf s).ISACT r = 1
  rw [Specie.Machines.EnvOf.pp_1, Specie.Machines.EnvOf.pp_32]
  by_cases hr : r = 1
  · subst hr
    have h1 : (1 : Nat) % h = 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hlt : (1 : Nat) < segs * h
    · simp only [h1, hlt, hscb, if_pos, and_self, true_and, and_true]
      by_cases ha : (witOf s).ISACT 1 = 0 <;> simp [ha]
    · simp only [hlt, false_and, and_false, if_neg, h1]
      by_cases ha : (witOf s).ISACT 1 = 0 <;> simp [ha]
  · simp only [hr, false_and, if_neg, not_false_eq_true]
    have hs : (witOf s).SCB2 r = 0 ∨ (witOf s).SCB2 r = 1 := by
      unfold witOf; by_cases hp : s.pSCB2 r <;> simp [hp]
    have hi : (witOf s).ISACT r = 0 ∨ (witOf s).ISACT r = 1 := by
      unfold witOf; by_cases hp : s.pISACT r <;> simp [hp]
    split_ifs <;> rcases hs with hs | hs <;> rcases hi with hi | hi <;> simp [hs, hi]

end Specie.Machines.BridgeSelOneHot
