import Specie.Block.RailCarried
import Specie.Machines.RprevRail
import Mathlib.Tactic

/-!
Constructs the pre-state (R_prev) rail and carries it together with the running-map rail.
The soundness direction reads a trace and concludes that its path root equals the committed
pre-state root; this file gives the matching construction. `RpCarries` bounds the sibling conjunct
to the path's levels, because the sibling accessor at row `j*h+2+k` overlaps the next segment's
when unbounded.
The two rails carry different maps: the running map (intra-block dependency) and the committed
pre-state. `selBoth` sets both witness fields at once. The bit column is shared, so `RpCarries`
has no bit conjunct and `rp_root_of_carried` takes the carried bits as a hypothesis.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.RpCarried

open Specie.Trace Specie.Machines.LockAuth Specie.Machines.ConstructProbe
open Specie.Machines.MerklePath Specie.Block.RailCarried

abbrev Row := Specie.Machines.ColBuilder.Row

/-- Segment j's pre-state rail carries the committed map's path at slot i. -/
def RpCarries (t : Trace) (P : Word → Word → Word) (st0 : Nat → Word) (j h i : Nat) : Prop :=
  (∀ k, k < h - 2 → Specie.Machines.RprevRail.rpSibs t j h k = sibsOf P st0 i k)
  ∧ Specie.Machines.RprevRail.rpLeaf t j h = st0 i

/-- A carried pre-state rail folds to the committed pre-state map's root. -/
theorem rp_root_of_carried {t : Trace} {P : Word → Word → Word} {st0 : Nat → Word} {j h i : Nat}
    (hc : RpCarries t P st0 j h i)
    (hb : ∀ k, k < h - 2 → Specie.Machines.StateRail.bits t j h k = bitsOf i k) (hi : i < 2 ^ (h - 2)) :
    Specie.Machines.StateRail.pathRoot P (Specie.Machines.RprevRail.rpLeaf t j h) (Specie.Machines.RprevRail.rpSibs t j h)
        (Specie.Machines.StateRail.bits t j h) (h - 2)
      = Specie.Machines.Merkle.merkle P (h - 2) st0 := by
  rw [Specie.Block.StateRailWitness.pathRoot_congr P (Specie.Machines.RprevRail.rpLeaf t j h) (Specie.Machines.RprevRail.rpSibs t j h)
      (sibsOf P st0 i) (Specie.Machines.StateRail.bits t j h) (bitsOf i) (h - 2) hc.1 hb, hc.2]
  exact pathRoot_root P st0 (h - 2) i hi


/-- Sets the pre-state rail's sibling witness from the committed map. -/
def selRp (P : Word → Word → Word) (st0 : Nat → Word) (h : Nat) (slotOf : Nat → Nat)
    (rest : Specie.Gen.WitnessBool.SelData) : Specie.Gen.WitnessBool.SelData :=
  { rest with
    dRPSIB := fun r i =>
      if hi : i < 12 then sibsOf P st0 (slotOf (r / h)) (r % h - 2) ⟨i, hi⟩ else 0 }

/-- Sets both rails' witness fields from the running and pre-state maps. -/
def selBoth (P : Word → Word → Word) (st st0 : Nat → Word) (h : Nat) (slotOf : Nat → Nat)
    (rest : Specie.Gen.WitnessBool.SelData) : Specie.Gen.WitnessBool.SelData :=
  selRail P st h slotOf (selRp P st0 h slotOf rest)

theorem rpSibs_of_wit (T : Nat) (w : Specie.Machines.WitnessInput.Wit) (wired : Nat → Nat → Poseidon2.St)
    (pp : Nat → Row) (pub : Row) (j h k : Nat) :
    Specie.Machines.RprevRail.rpSibs (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) pp pub) j h k
      = fun i : Fin 12 => w.RPSIB (j * h + 2 + k) i.val := by
  funext i
  fin_cases i <;> rfl

/-- The sibling conjunct holds by computation; only the rp leaf remains a condition. -/
theorem rpCarries_of_selBoth (T : Nat) (P : Word → Word → Word) (st st0 : Nat → Word)
    (h : Nat) (slotOf : Nat → Nat) (rest : Specie.Gen.WitnessBool.SelData)
    (wired : Nat → Nat → Poseidon2.St) (pp : Nat → Row) (pub : Row) (j : Nat)
    (hleaf : Specie.Machines.RprevRail.rpLeaf
        (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf
          (selBoth P st st0 h slotOf rest)) wired) pp pub) j h
      = st0 (slotOf j)) :
    RpCarries
      (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf
        (selBoth P st st0 h slotOf rest)) wired) pp pub)
      P st0 j h (slotOf j) := by
  refine ⟨?_, hleaf⟩
  intro k hk
  have hk2 : k + 2 < h := by omega
  rw [rpSibs_of_wit T (Specie.Gen.WitnessBool.witOf (selBoth P st st0 h slotOf rest)) wired pp pub j h k]
  funext i
  simp only [Specie.Gen.WitnessBool.witOf, selBoth, selRail, selRp, row_div j h k hk2, row_mod j h k hk2,
    dif_pos i.isLt, Fin.eta]

/-- The running-map rail is carried by the same witness, since the fields are disjoint. -/
theorem railCarries_of_selBoth (T : Nat) (P : Word → Word → Word) (st st0 : Nat → Word)
    (h : Nat) (slotOf : Nat → Nat) (rest : Specie.Gen.WitnessBool.SelData)
    (wired : Nat → Nat → Poseidon2.St) (pp : Nat → Row) (pub : Row) (j : Nat)
    (hleaf : Specie.Machines.StateRail.leafOld
        (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf
          (selBoth P st st0 h slotOf rest)) wired) pp pub) j h
      = st (slotOf j)) :
    Specie.Block.StateRailWitness.RailCarries
      (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf
        (selBoth P st st0 h slotOf rest)) wired) pp pub)
      P st j h (slotOf j) :=
  railCarries_of_selRail T P st h slotOf (selRp P st0 h slotOf rest) wired pp pub j hleaf

end Specie.Block.RpCarried
