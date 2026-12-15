import Specie.Machines.TxEconomics
import Specie.Machines.CompositionEmission
import Specie.Machines.Merkle
import Specie.Machines.ExtractedSaltProof
import Specie.Machines.MaturationGates
import Mathlib.Tactic

/-!
Coinbase link: the coinbase enters the ring, not the state.

The block AIR welds the coinbase segment's leaf commitment to PI 26..37 (`ccb`) and the optional
second coinbase segment's (SCB2, segment 1) to PI 132..143 (`ccb1`), with `has2` = PI 144 = SCB2
on segment 1. It also sums the coinbase amounts (`AcbBind`, PI 24/25), which the emission gates
pin to the height schedule. The fold folds the ring slot leaf `has2 ? h2(ccb, ccb1) : ccb`
(`ring_w24::leaf_of`) and proves the 128-slot depth-7 ring's slot transition, welding the new
ring root to the header. `RingModel` instantiates the protocol's abstract ring: a slot map of
commitment lists whose root is the Merkle root of the slot leaves. This module holds the
trace-side facts; `Specie.Block.BlockComposition.cb_emission_derived` links them to the wire.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.RingModel
open Specie.Machines.LockAuth

/-- Ring slot leaf of a commitment list: one compression of two lanes, absent lanes `ZERO`. -/
def leafOf (P : Word → Word → Word) : List Word → Word
  | [] => P ZERO ZERO
  | [c0] => P c0 ZERO
  | c0 :: c1 :: _ => P c0 c1

/-- The ring model: slot index to the commitment list stored there. -/
abbrev RingM := Nat → List Word
def ringSlots (d : Nat) : Nat := 2 ^ d
def slotOf (d : Nat) (ht : Int) : Nat := Int.toNat (ht % (ringSlots d : Int))
def ringRootM (d : Nat) (P : Word → Word → Word) (r : RingM) : Word := Specie.Machines.Merkle.merkle P d (fun k => leafOf P (r k))
def ringPopM (d : Nat) (r : RingM) (ht : Int) : List Word := r (slotOf d ht)
def ringStepM (d : Nat) (r : RingM) (ht : Int) (L : List Word) (r' : RingM) : Prop := r' = fun k => if k = slotOf d ht then L else r k

/-- Lane 0 of a slot's commitment list: the first commitment, `ZERO` if the slot is empty. -/
def lane0 : List Word → Word
  | [] => ZERO
  | c0 :: _ => c0

/-- Lane 1: the second commitment, `ZERO` if there is none. -/
def lane1 : List Word → Word
  | [] => ZERO
  | [_] => ZERO
  | _ :: c1 :: _ => c1

/-- Number of lanes in a slot leaf; equals the launch coinbase bound `MAXCB`. -/
def ringLanes : Nat := 2

/-- The empty slot's leaf is `P ZERO ZERO`. -/
theorem leafOf_nil (P : Word → Word → Word) : leafOf P [] = P ZERO ZERO := rfl
theorem leafOf_one (P : Word → Word → Word) (x : Word) : leafOf P [x] = P x ZERO := rfl
theorem leafOf_two (P : Word → Word → Word) (x y : Word) : leafOf P [x, y] = P x y := rfl

/-- Every slot leaf is one compression of its two lanes, for lists of any length. -/
theorem leafOf_lanes (P : Word → Word → Word) (l : List Word) :
    leafOf P l = P (lane0 l) (lane1 l) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- For nonzero commitments within the lane bound, the two lanes determine the list. -/
theorem list_of_lanes {l l' : List Word} (hl : l.length ≤ ringLanes) (hl' : l'.length ≤ ringLanes)
    (hnz : ∀ x ∈ l, x ≠ ZERO) (hnz' : ∀ x ∈ l', x ≠ ZERO)
    (h0 : lane0 l = lane0 l') (h1 : lane1 l = lane1 l') : l = l' := by
  have hb : l.length ≤ 2 := hl
  have hb' : l'.length ≤ 2 := hl'
  clear hl hl'
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    rcases l' with _ | ⟨a', _ | ⟨b', _ | ⟨c', rest'⟩⟩⟩ <;>
    simp only [lane0, lane1, List.length_cons, List.length_nil, List.mem_cons, List.mem_singleton,
               List.not_mem_nil, ne_eq, forall_eq_or_imp, forall_eq, false_implies, implies_true,
               List.cons.injEq, and_true] at hb hb' hnz hnz' h0 h1 ⊢ <;>
    first
      | rfl
      | omega
      | exact (hnz.1 h0)
      | exact (hnz'.1 h0.symm)
      | exact (hnz.2 h1)
      | exact (hnz'.2 h1.symm)
      | exact ⟨h0, h1⟩
      | exact h0
      | simp_all

end Specie.RingModel

namespace Specie.Machines.CoinbaseLink
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Layout Specie.Machines.LiftCore

variable {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}

/-- Coinbase leaf weld: segment 0's commit-row-1 leaf equals PI 26..37. -/
theorem cb_leaf0 (M : ModPremises t segs h E P) : ∀ i, i < 12 → t.main 1 (263 + i) = t.pub_ (26 + i) := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have hpos := M.hpos
  have hsh : 1 * h ≤ segs * h := Nat.mul_le_mul_right h (Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hpos; omega))
  have h6 : t.pp 1 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
  have h1 : t.pp 1 1 = 1 := by rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩]
  intro i hi
  interval_cases i
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc48 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc48] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc49 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc49] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc50 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc50] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc51 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc51] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc52 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc52] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc53 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc53] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc54 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc54] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc55 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc55] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc56 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc56] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc57 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc57] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc58 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc58] at g; rw [h6, h1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc59 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row 1 (by omega)
    simp only [Specie.Extracted.StateRail.ogc59] at g; rw [h6, h1] at g; linarith

/-- SCB2 is constant on segment 1. -/
theorem scb2_hold (M : ModPremises t segs h E P) (hsegs2 : 2 ≤ segs) : t.main (h + 1) 4608 = t.main h 4608 := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  have h3 : t.pp h 3 = 0 := by rw [L.smlast]; rw [if_neg]; intro hc; have := hc.2; rw [Nat.mod_self] at this; omega
  have g := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc314 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).interior h (by omega)
  simp only [Specie.Extracted.OpStructure.ogc314, h3] at g; linarith

/-- SCB2 vanishes outside segment 1. -/
theorem scb2_off (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T) (hout : ¬ (h ≤ r ∧ r < 2 * h ∧ r < segs * h)) :
    t.main r 4608 = 0 := by
  have L := M.layout
  have h36 : t.pp r 36 = 0 := by rw [L.is_seg1]; rw [if_neg hout]
  have g := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc475 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row r hr
  simp only [Specie.Extracted.OpStructure.ogc475, h36] at g; linarith

/-- `has2` (PI 144) equals SCB2 on segment 1's commit-row-0. -/
theorem has2_is_scb2 (M : ModPremises t segs h E P) (hsegs2 : 2 ≤ segs) : t.pub_ 144 = t.main h 4608 := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  have h36 : t.pp h 36 = 1 := by rw [L.is_seg1]; rw [if_pos ⟨le_rfl, by omega, by omega⟩]
  have h0 : t.pp h 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by omega, Nat.mod_self h⟩]
  have g := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc141 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row h (by omega)
  simp only [Specie.Extracted.OpStructure.ogc141, h36, h0] at g; linarith

theorem scb2_bool (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T) : t.main r 4608 = 0 ∨ t.main r 4608 = 1 :=
  (bools M).b 4608 (by decide) r hr

/-- Second coinbase leaf weld: where SCB2 is set, segment 1's leaf equals PI 132..143. -/
theorem cb_leaf1 (M : ModPremises t segs h E P) (hsegs2 : 2 ≤ segs) :
    ∀ i, i < 12 → t.main h 4608 * (t.main (h + 1) (263 + i) - t.pub_ (132 + i)) = 0 := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  have h1 : t.pp (h + 1) 1 = 1 := by rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hc1 : t.main (h + 1) 4824 = t.main h 4608 := by
    have g := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (h + 1) (by omega)
    simp only [Specie.Extracted.OpStructure.ogc477, h1] at g; rw [scb2_hold M hsegs2] at g; linarith
  intro i hi
  interval_cases i
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc168 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc168] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc169 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc169] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc170 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc170] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc171 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc171] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc172 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc172] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc173 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc173] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc174 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc174] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc175 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc175] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc176 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc176] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc177 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc177] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc178 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc178] at g; rw [hc1] at g; linarith
  · have g := ((sat_state_rail M) Specie.Extracted.StateRail.ogc179 (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7])).row (h + 1) (by omega)
    simp only [Specie.Extracted.StateRail.ogc179] at g; rw [hc1] at g; linarith

/-- The bound coinbase sum equals the two coinbase segments' amounts. -/
theorem coinbaseSum_segments (M : ModPremises t segs h E P) (hsegs2 : 2 ≤ segs) :
    Composition.coinbaseSum t (segs * h) = Specie.Machines.TxEconomics.amt t h 0 + t.main h 4608 * Specie.Machines.TxEconomics.amt t h 1 := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  have hc : ∀ i, i < segs * h →
      (Specie.Extracted.AcbBind.contribLo t.main t.pp i = if i = 0 then t.main 0 0 else if i = h then t.main h 4608 * t.main h 0 else 0)
      ∧ (Specie.Extracted.AcbBind.contribHi t.main t.pp i = if i = 0 then t.main 0 1 else if i = h then t.main h 4608 * t.main h 1 else 0) := by
    intro i hi
    simp only [Specie.Extracted.AcbBind.contribLo, Specie.Extracted.AcbBind.contribHi]
    by_cases h0 : i = 0
    · subst h0
      have hp0 : t.pp 0 0 = 1 := L.sc0_zero M.hpos
      have hp6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
      have hs : t.main 0 4608 = 0 := scb2_off M 0 (by omega) (by omega)
      simp [hp0, hp6, hs]
    · by_cases hh : i = h
      · rw [hh]
        have hp0 : t.pp h 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by omega, Nat.mod_self h⟩]
        have hp6 : t.pp h 6 = 0 := by rw [L.scb]; rw [if_neg (by omega)]
        simp [hp0, hp6, show h ≠ 0 by omega]
      · rw [if_neg h0, if_neg hh, if_neg h0, if_neg hh]
        by_cases hm : i % h = 0
        ·
          have hp6 : t.pp i 6 = 0 := by rw [L.scb]; rw [if_neg]; intro hc; have := Nat.mod_eq_of_lt hc; omega
          have hs : t.main i 4608 = 0 := by
            apply scb2_off M i (by omega)
            intro hc; have hi2 : i = h := by
              have hd : i / h = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
              have := Nat.div_add_mod i h
              rw [hd, hm] at this; omega
            exact hh hi2
          simp [hp6, hs]
        · have hp0 : t.pp i 0 = 0 := by rw [L.sc0]; rw [if_neg]; intro hc; exact hm hc.2
          simp [hp0]
  have hsum : ∀ n, n ≤ segs * h →
      Specie.Extracted.AcbBind.sumLo t.main t.pp n = (if 0 < n then t.main 0 0 else 0) + (if h < n then t.main h 4608 * t.main h 0 else 0)
      ∧ Specie.Extracted.AcbBind.sumHi t.main t.pp n = (if 0 < n then t.main 0 1 else 0) + (if h < n then t.main h 4608 * t.main h 1 else 0) := by
    intro n; induction n with
    | zero => intro _; simp [Specie.Extracted.AcbBind.sumLo, Specie.Extracted.AcbBind.sumHi]
    | succ n ih =>
      intro hn
      obtain ⟨il, ih'⟩ := ih (by omega)
      obtain ⟨cl, ch⟩ := hc n (by omega)
      simp only [Specie.Extracted.AcbBind.sumLo, Specie.Extracted.AcbBind.sumHi, il, ih', cl, ch]
      constructor <;> (split_ifs <;> first | ring1 | (exfalso; omega))
  obtain ⟨sl, sh⟩ := hsum (segs * h) le_rfl
  simp only [Composition.coinbaseSum, sl, sh, Specie.Machines.TxEconomics.amt]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [Nat.zero_mul, Nat.one_mul]; ring

section wire
open Specie.Protocol
variable {Sig : Type}

/-- The commitment list the trace's coinbase PIs name: `[ccb]`, or `[ccb, ccb1]` when `has2`. -/
def traceCb (t : Trace) : List Word :=
  if t.pub_ 144 = 1 then [fun i : Fin 12 => t.pub_ (26 + i), fun i : Fin 12 => t.pub_ (132 + i)] else [fun i : Fin 12 => t.pub_ (26 + i)]

theorem leafOf_traceCb (t : Trace) (P : Word → Word → Word) :
    RingModel.leafOf P (traceCb t)
      = P (fun i : Fin 12 => t.pub_ (26 + i))
          (if t.pub_ 144 = 1 then (fun i : Fin 12 => t.pub_ (132 + i)) else ZERO) := by
  unfold traceCb; split_ifs <;> rfl

/-- The leaf the fold pushes: `h2(ccb, has2 ? ccb1 : ZERO)`; the absent lane is masked before hashing. -/
def leafNew (t : Trace) (P : Word → Word → Word) : Word :=
  P (fun i : Fin 12 => t.pub_ (26 + i))
    (if t.pub_ 144 = 1 then (fun i : Fin 12 => t.pub_ (132 + i)) else ZERO)

/-- The leaf the fold pops: `h2(mat, has2_mat ? mcb1 : ZERO)`; an empty slot gives `h2(ZERO, ZERO)`. -/
def leafOld (t : Trace) (P : Word → Word → Word) : Word :=
  P (fun i : Fin 12 => t.pub_ (106 + i))
    (if t.pub_ 157 = 1 then (fun i : Fin 12 => t.pub_ (145 + i)) else ZERO)

/-- The trace's matured list as the ring stores lists: `[mat]` or `[mat, mcb1]`. -/
def traceMat (t : Trace) : List Word :=
  if t.pub_ 157 = 1 then [fun i : Fin 12 => t.pub_ (106 + i), fun i : Fin 12 => t.pub_ (145 + i)] else [fun i : Fin 12 => t.pub_ (106 + i)]

theorem leafOf_traceCb' (t : Trace) (P : Word → Word → Word) : RingModel.leafOf P (traceCb t) = leafNew t P := by
  unfold leafNew; exact leafOf_traceCb t P

theorem leafOf_traceMat (t : Trace) (P : Word → Word → Word) : RingModel.leafOf P (traceMat t) = leafOld t P := by
  unfold traceMat leafOld; split_ifs <;> rfl

/-- A genuine compression collision between the wire coinbase pair and the trace's two leaves. -/
def CbPairCollision (t : Trace) (P : Word → Word → Word) (H : Prim) (b : Body Sig) : Prop :=
  ∃ c0 c1 : Coin, b.coinbase = [c0, c1] ∧ t.pub_ 144 = 1
    ∧ P (commit H c0) (commit H c1) = P (fun i : Fin 12 => t.pub_ (26 + i)) (fun i : Fin 12 => t.pub_ (132 + i))
    ∧ (commit H c0 ≠ (fun i : Fin 12 => t.pub_ (26 + i)) ∨ commit H c1 ≠ (fun i : Fin 12 => t.pub_ (132 + i)))

/-- Equal ring leaves for coinbase lists of different arity, which need no collision by themselves. -/
def CbArityMismatch (t : Trace) (P : Word → Word → Word) (H : Prim) (b : Body Sig) : Prop :=
  (∃ c0 : Coin, b.coinbase = [c0] ∧ t.pub_ 144 = 1
      ∧ P (commit H c0) ZERO = P (fun i : Fin 12 => t.pub_ (26 + i)) (fun i : Fin 12 => t.pub_ (132 + i)))
  ∨ (∃ c0 c1 : Coin, b.coinbase = [c0, c1] ∧ t.pub_ 144 ≠ 1
      ∧ P (commit H c0) (commit H c1) = P (fun i : Fin 12 => t.pub_ (26 + i)) ZERO)

/-- A compression collision between two distinct input pairs. -/
def HashCollision (P : Word → Word → Word) (a b c d : Word) : Prop := (a ≠ c ∨ b ≠ d) ∧ P a b = P c d
/-- A compression output landing on a sparse word (limbs 2..11 all zero). -/
def SparseHit (P : Word → Word → Word) (a b : Word) : Prop := ∀ i : Fin 12, 2 ≤ i.val → P a b i = 0

/-- The height word `[height, 0^11]` that the in-circuit salt derivation hashes. -/
def heightWord (t : Trace) : Word := fun i : Fin 12 => if i.val = 0 then t.pub_ 118 + t.pub_ 119 * 65536 else 0
/-- The index word `[k, 0^11]`. -/
def indexWord (k : Nat) : Word := fun i : Fin 12 => if i.val = 0 then (k : Int) else 0

/-- The concrete hash events that the arity mismatches reduce to, naming words of this block. -/
def CbHashEvent (t : Trace) (P : Word → Word → Word) (H : Prim) (b : Body Sig) : Prop :=
  HashCollision P
    (RingModel.lane0 (b.coinbase.map (commit H))) (RingModel.lane1 (b.coinbase.map (commit H)))
    (RingModel.lane0 (traceCb t)) (RingModel.lane1 (traceCb t))
  ∨ (∃ c ∈ b.coinbase, commit H c = ZERO)
  ∨ (∃ w ∈ traceCb t, w = ZERO)

/-- Premise: the coinbase salt perm computes `h2([height, 0^11], [0^12])` on every row. -/
structure SaltPermFaithful (t : Trace) (P : Word → Word → Word) : Prop where
  salt : ∀ r, r < t.T → word t r 4349 = P (heightWord t) ZERO

/-- The coinbase salt weld gates: `SCB·sc1·(INO salt − SALTPERM out)`. -/
def saltGates : List Gate := [Specie.Extracted.Salt.ogc1, Specie.Extracted.Salt.ogc2, Specie.Extracted.Salt.ogc3, Specie.Extracted.Salt.ogc4,
  Specie.Extracted.Salt.ogc5, Specie.Extracted.Salt.ogc6, Specie.Extracted.Salt.ogc7, Specie.Extracted.Salt.ogc8, Specie.Extracted.Salt.ogc9,
  Specie.Extracted.Salt.ogc10, Specie.Extracted.Salt.ogc11, Specie.Extracted.Salt.ogc12]

/-- Premise: the index-1 coinbase salt perm computes `h2([height, 0^11], [1, 0^11])`. -/
structure SaltPerm1Faithful (t : Trace) (P : Word → Word → Word) : Prop where
  salt : ∀ r, r < t.T → word t r 4800 = P (heightWord t) (indexWord 1)

/-- The second coinbase segment's salt is the index-1 derived salt when it is present. -/
theorem cb_salt1 {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : ModPremises t segs h E P) (SP : SaltPerm1Faithful t P)
    (hsegs2 : 2 ≤ segs) (h1 : t.main h 4608 = 1) : word t (h + 1) 12 = P (heightWord t) (indexWord 1) := by
  have L := M.layout
  have Cn := canon M
  have hT := hT M
  have h19 := M.h19
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  have hsc1 : t.pp (h + 1) 1 = 1 := by rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hc1 : t.main (h + 1) 4824 = 1 := by
    have g := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (h + 1) (by omega)
    simp only [Specie.Extracted.OpStructure.ogc477, hsc1] at g; rw [scb2_hold M hsegs2, h1] at g; linarith
  rw [← SP.salt (h + 1) (by omega)]
  funext i
  simp only [word]
  have g := M.salt1_gates _ (Specie.Machines.MaturationGates.salt1_mem i i.isLt) (h + 1) (by omega)
  simp only [Specie.Machines.MaturationGates.salt1Gate, hc1, one_mul] at g
  have c1 := Cn.main (h + 1) (12 + i); have c2 := Cn.main (h + 1) (4800 + i)
  have hz := lift1 Cn.prime g (by omega)
  linarith

/-- The index-0 salt weld gates hold over the integers. -/
theorem salt_of_M {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : ModPremises t segs h E P) : SatAll t saltGates := by
  intro g hg
  apply sat_salt M
  simp only [saltGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Specie.Gen.LiftSalt.gates, Specie.Gen.LiftSalt.gates0]

/-- The coinbase segment's salt is the derived salt `h2([height, 0^11], 0^12)`. -/
theorem cb_salt0 {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : ModPremises t segs h E P) (hs : SatAll t saltGates) (SP : SaltPermFaithful t P) :
    word t 1 12 = P (heightWord t) ZERO := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have hpos := M.hpos
  have hsh : 1 * h ≤ segs * h := Nat.mul_le_mul_right h (Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hpos; omega))
  have h6 : t.pp 1 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
  have h1 : t.pp 1 1 = 1 := by rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩]
  have hsel : t.pp 1 6 * t.pp 1 1 = 1 := by rw [h6, h1]; norm_num
  have hb := Specie.Extracted.Salt.extracted_salt_bind (t.main 1) (t.main (nextRow t.T 1)) (t.pp 1) (t.pp (nextRow t.T 1)) t.pub_
    (first 1) (last t.T 1) (trans t.T 1) hsel
    ((hs _ (by simp [saltGates])).row 1 (by omega)) ((hs _ (by simp [saltGates])).row 1 (by omega)) ((hs _ (by simp [saltGates])).row 1 (by omega))
    ((hs _ (by simp [saltGates])).row 1 (by omega)) ((hs _ (by simp [saltGates])).row 1 (by omega)) ((hs _ (by simp [saltGates])).row 1 (by omega))
    ((hs _ (by simp [saltGates])).row 1 (by omega)) ((hs _ (by simp [saltGates])).row 1 (by omega)) ((hs _ (by simp [saltGates])).row 1 (by omega))
    ((hs _ (by simp [saltGates])).row 1 (by omega)) ((hs _ (by simp [saltGates])).row 1 (by omega)) ((hs _ (by simp [saltGates])).row 1 (by omega))
  rw [← SP.salt 1 (by omega)]
  funext i; simp only [word]
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hb
  fin_cases i <;> simp <;> assumption

/-- An arity mismatch reduces to a concrete hash event of this block. -/
theorem arity_reduces (H : Prim) (b : Body Sig) :
    CbArityMismatch t P H b → CbHashEvent t P H b := by
  classical
  intro hm
  rcases hm with ⟨c0, hcb, h144, hc⟩ | ⟨c0, c1, hcb, h144, hc⟩
  · have hY : traceCb t = [(fun i : Fin 12 => t.pub_ (26 + i)), (fun i : Fin 12 => t.pub_ (132 + i))] := by
      unfold traceCb; rw [if_pos h144]
    by_cases hp : commit H c0 = (fun i : Fin 12 => t.pub_ (26 + i))
                    ∧ (ZERO : Word) = (fun i : Fin 12 => t.pub_ (132 + i))
    · exact Or.inr (Or.inr ⟨(fun i : Fin 12 => t.pub_ (132 + i)), by rw [hY]; simp, hp.2.symm⟩)
    · refine Or.inl ⟨?_, ?_⟩ <;>
        simp only [hcb, hY, List.map_cons, List.map_nil, RingModel.lane0, RingModel.lane1]
      · by_contra hno; push_neg at hno; exact hp ⟨hno.1, hno.2⟩
      · exact hc
  · have hY : traceCb t = [(fun i : Fin 12 => t.pub_ (26 + i))] := by
      unfold traceCb; rw [if_neg h144]
    by_cases hp : commit H c0 = (fun i : Fin 12 => t.pub_ (26 + i)) ∧ commit H c1 = (ZERO : Word)
    · exact Or.inr (Or.inl ⟨c1, by rw [hcb]; simp, hp.2⟩)
    · refine Or.inl ⟨?_, ?_⟩ <;>
        simp only [hcb, hY, List.map_cons, List.map_nil, RingModel.lane0, RingModel.lane1]
      · by_contra hno; push_neg at hno; exact hp ⟨hno.1, hno.2⟩
      · exact hc

/-- A segment leaf equals a wire coinbase coin's commitment while the preimage differs. -/
def CbCommitCollision (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ j : Nat, ∃ k : Nat, ∃ c : Coin, (j + 1) * h ≤ segs * h ∧ b.coinbase[k]? = some c
    ∧ P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H c
    ∧ (P (word t (j * h) 0) (word t (j * h) 12) ≠ H.P (amountWord c.amount) c.owner
       ∨ word t (j * h) 12 ≠ c.owner ∨ word t (j * h) 0 ≠ amountWord c.amount
       ∨ word t (j * h + 1) 12 ≠ c.salt)

/-- Without a commit collision, the segment's amount word is the wire coin's amount. -/
theorem cb_amount_of_commit (H : Prim) (h segs : Nat) (b : Body Sig) (hnc : ¬ CbCommitCollision t P H h segs b)
    (j k : Nat) (hj : (j + 1) * h ≤ segs * h) (c : Coin) (hc : b.coinbase[k]? = some c)
    (hC : P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H c) :
    word t (j * h) 0 = amountWord c.amount := by
  by_contra hne
  exact hnc ⟨j, k, c, hj, hc, hC, Or.inr (Or.inr (Or.inl hne))⟩

/-- Without a commit collision, the segment's salt word is the wire coin's salt. -/
theorem cb_salt_of_commit (H : Prim) (h segs : Nat) (b : Body Sig) (hnc : ¬ CbCommitCollision t P H h segs b)
    (j k : Nat) (hj : (j + 1) * h ≤ segs * h) (c : Coin) (hc : b.coinbase[k]? = some c)
    (hC : P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H c) :
    word t (j * h + 1) 12 = c.salt := by
  by_contra hne
  exact hnc ⟨j, k, c, hj, hc, hC, Or.inr (Or.inr (Or.inr hne))⟩

/-- A wire coin whose commitment lands on the derived salt: a collision or a sparse-word hit. -/
def SaltHit (t : Trace) (P : Word → Word → Word) (c : Coin) : Prop :=
  HashCollision P (P (amountWord c.amount) c.owner) c.salt (heightWord t) ZERO ∨ SparseHit P (amountWord c.amount) c.owner

/-- The wire coinbase is empty, which the ledger rules already reject. -/
def CbEmptyEvent (t : Trace) (P : Word → Word → Word) (H : Prim) (b : Body Sig) : Prop :=
  b.coinbase = []

/-- The wire coinbase has more than `MAXCB` coins, excluded by the ledger and the AIR. -/
def CbOverflowEvent (t : Trace) (P : Word → Word → Word) (H : Prim) (b : Body Sig) : Prop :=
  RingModel.ringLanes < b.coinbase.length

/-- The trace-local ring-side assumptions of the composition: no collision or arity event. -/
structure RingAssumptions (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop where
  no_cb_pair_collision : ¬ CbPairCollision t P H b
  no_cb_hash_event : ¬ CbHashEvent t P H b
  no_cb_commit_collision : ¬ CbCommitCollision t P H h segs b
  no_cb_empty_event : ¬ CbEmptyEvent t P H b
  no_cb_overflow_event : ¬ CbOverflowEvent t P H b

end wire

end Specie.Machines.CoinbaseLink
