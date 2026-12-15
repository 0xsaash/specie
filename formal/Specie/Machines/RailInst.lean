import Specie.Machines.RailLeafSeg
import Specie.Machines.RailSeg

/-!
The rail induction on the constructed record.

`RailSeg.rail_induct` needs, for every segment, a slot of the live map whose Merkle path the
witness carries, plus the two leaf latches. The latches are determined here: the old one is the
spec's leaf for a delete and empty otherwise; the new one is the spec's leaf for an insert-like
op and empty otherwise; past the last real segment both are empty. The caller supplies only the
semantics (`hold`, `hnext`) and the witness path cells (`hsib`, `hbit`, `hino`).
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.RailInst

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain Specie.Machines.LockAuth Specie.Machines.StateRail Specie.Machines.MerklePath Specie.Machines.Merkle
open Specie.Machines.ColBuilder (col)
open Specie.Gen.PubOfBlock (lb)
open Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.DigestSpend Specie.Machines.WitnessOf Specie.Machines.RailLeafSeg

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The leaf a segment's old latch holds. -/
def leafOld (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (j : Nat) : Word :=
  match (segSpecsOf H b)[j]? with
  | some a => if a.op = 0 then a.leaf else ZERO
  | none => ZERO

/-- The leaf a segment's new latch holds. -/
def leafNew (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (j : Nat) : Word :=
  match (segSpecsOf H b)[j]? with
  | some a => if (a.op = 1 ∧ b.coinbase.length ≤ j) ∨ a.op = 2 ∨ a.op = 4 then a.leaf else ZERO
  | none => ZERO

/-- Past the last real segment nothing is active, so both latches load zero. -/
theorem latches_none (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (ha : (segSpecsOf H b)[j]? = none) :
    (∀ l, l < 12 → col (48 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = 0)
    ∧ (∀ l, l < 12 → col (60 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = 0) := by
  have hh := F.hh
  obtain ⟨p0, p1, p2, p3⟩ := Specie.Machines.RailLeaf.row1_pp segs h n j (by omega) hjs
  have hot : otOf (segSpecsOf H b) h (j * h + 1) = none := by
    simp [otOf, Specie.Machines.SlotBits.seg_div h j 1 (by omega), ha]
  obtain ⟨-, -, -, -, -, -, hA⟩ := F.hp
  have fACT : frOf (witOf s) wired (j * h + 1) 2953 = 0 := by
    rw [Specie.Machines.WitnessOf.at_2953]; show (if s.pISACT (j * h + 1) then (1 : Int) else 0) = _; rw [hA]; simp [hot]
  exact ⟨fun l hl => by rw [Specie.Machines.RailLeaf.base_old _ _ pub _ l hl p0 p1 p2 p3, fACT]; simp,
         fun l hl => by rw [Specie.Machines.RailLeaf.base_new _ _ pub _ l hl p0 p1 p2 p3, fACT]; simp⟩

/-- Both latches of every segment hold the spec's old and new leaves. -/
theorem latches_all (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs) :
    (∀ l, l < 12 → col (48 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (leafOld H b j) l)
    ∧ (∀ l, l < 12 → col (60 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (leafNew H b j) l) := by
  cases ha : (segSpecsOf H b)[j]? with
  | none =>
    obtain ⟨h0, h1⟩ := latches_none F j hjs ha
    simp only [leafOld, leafNew, ha]
    exact ⟨fun l hl => by rw [h0 l hl, lb_zero], fun l hl => by rw [h1 l hl, lb_zero]⟩
  | some a =>
    simp only [leafOld, leafNew, ha]
    exact latches_row1 F j hjs a ha (fun hop hn i hi => row1_out_leaf F j hjs hn a ha hop i hi)

/-- On each segment's last fold row the old perm output is the root and the new is the next root. -/
theorem rail_gates (F : RecFacts H b T segs h n s wired pub rest)
    (hW287 : ∀ r, wired 287 r = wired_287 (fun r' c => col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r')
      (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (st : Nat → Nat → Word) (slotOf : Nat → Nat)
    (hpub : ∀ l, l < 12 → pub l = lb (merkle PZ (h - 2) (st 0)) l)
    (hslot : ∀ j, j < segs → slotOf j < 2 ^ (h - 2))
    (hold : ∀ j, j < segs → st j (slotOf j) = leafOld H b j)
    (hnext : ∀ j, j < segs → st (j + 1) = fun k => if k = slotOf j then leafNew H b j else st j k)
    (hsib : ∀ j, j < segs → ∀ d, d < h - 2 → ∀ l, l < 12 →
      frOf (witOf s) wired (j * h + 2 + d) (502 + l) = lb (sibsOf PZ (st j) (slotOf j) d) l)
    (hbit : ∀ j, j < segs → ∀ d, d < h - 2 → frOf (witOf s) wired (j * h + 2 + d) 514 = bitsOf (slotOf j) d)
    (hino : ∀ j, j < segs → ∀ d, d < h - 2 → ∀ l, l < 2 →
      frOf (witOf s) wired (j * h + 2 + d) l
        = lb (orderL (bitsOf (slotOf j) d) (pathRoot PZ (st j (slotOf j)) (sibsOf PZ (st j) (slotOf j)) (bitsOf (slotOf j)) d)
            (sibsOf PZ (st j) (slotOf j) d)) l) :
    ∀ j, j < segs →
      (∀ l, l < 12 →
        frOf (witOf s) wired (j * h + (h - 1)) (263 + l)
          = col (515 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + (h - 1))
        ∧ frOf (witOf s) wired (j * h + (h - 1)) (478 + l) = lb (merkle PZ (h - 2) (st (j + 1))) l)
      ∧ (∀ d, d < h - 2 → ∀ l, l < 12 →
        col (48 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d)
          = lb (pathRoot PZ (st j (slotOf j)) (sibsOf PZ (st j) (slotOf j)) (bitsOf (slotOf j)) d) l) := by
  have hh : 4 ≤ h := by have := F.hh; omega
  refine Specie.Machines.RailSeg.rail_induct segs h n hh (frOf (witOf s) wired) pub (wired 72) (wired 287)
    (Specie.Machines.WitnessOf.frOf_carries (witOf s) wired 72 (by decide)) (Specie.Machines.WitnessOf.frOf_carries (witOf s) wired 287 (by decide))
    F.hW hW287 st hpub slotOf (leafNew H b) ?_
  intro j hj
  obtain ⟨hl0, hl1⟩ := latches_all F j hj
  exact ⟨hslot j hj, hsib j hj, hbit j hj, hino j hj,
    fun l hl => by rw [hl0 l hl, hold j hj], hl1, hnext j hj⟩

end Specie.Machines.RailInst
