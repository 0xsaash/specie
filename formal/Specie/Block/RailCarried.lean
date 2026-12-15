
import Specie.Block.StateRailWitness
import Specie.Machines.WitnessOf
import Specie.Gen.WitnessBool
import Specie.Machines.WitnessSel
import Specie.Machines.ConstructProbe
import Mathlib.Tactic

/-!
Constructs the state rails: a trace on which `RailCarries` holds, and shows why the bound is needed.
`RailCarries` ties the sibling and bit columns of a segment to the Merkle path of the running map
at the slot the block names. Its unbounded form, `RailCarriesUnbounded`, quantifies over all levels,
so adjacent segments overlap and force equations between unrelated paths; such a predicate cannot be
satisfied by a multi-segment trace. It is kept as the record of why the level bound is required.
Sibling (502) and bit (514) columns are input columns, so the builder passes them through and the
path conjuncts hold by computation. The old-leaf column (48) is a perm output latched by a `rec`
column, so the leaf conjunct stays a hypothesis on the wiring.
`railCarries_of_block` takes the slot of each segment from the block's own segment list.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.RailCarried

open Specie.Trace Specie.Machines.LockAuth Specie.Machines.ConstructProbe
open Specie.Machines.MerklePath

abbrev Row := Specie.Machines.ColBuilder.Row

/-- Rejected form of `RailCarries` with both path conjuncts over all levels; kept as a counterexample. -/
def RailCarriesUnbounded (t : Trace) (P : Word → Word → Word) (st : Nat → Word) (j h i : Nat) : Prop :=
  (∀ k, Specie.Machines.StateRail.sibs t j h k = sibsOf P st i k)
  ∧ (∀ k, Specie.Machines.StateRail.bits t j h k = bitsOf i k)
  ∧ Specie.Machines.StateRail.leafOld t j h = st i


/-- Sibling cells of adjacent segments overlap at the level boundary. -/
theorem sibs_overlap (t : Trace) (j h : Nat) :
    Specie.Machines.StateRail.sibs t j h h = Specie.Machines.StateRail.sibs t (j + 1) h 0 := by
  unfold Specie.Machines.StateRail.sibs
  congr 1
  ring

theorem bits_overlap (t : Trace) (j h : Nat) :
    Specie.Machines.StateRail.bits t j h h = Specie.Machines.StateRail.bits t (j + 1) h 0 := by
  unfold Specie.Machines.StateRail.bits
  congr 1
  ring

/-- Two adjacent unbounded-carried segments force an equation between two unrelated paths. -/
theorem carried_adjacent_forces (t : Trace) (P : Word → Word → Word) (st st' : Nat → Word)
    (j h i i' : Nat) (hj : RailCarriesUnbounded t P st j h i) (hj1 : RailCarriesUnbounded t P st' (j + 1) h i') :
    sibsOf P st i h = sibsOf P st' i' 0 := by
  rw [← hj.1 h, ← hj1.1 0, sibs_overlap]

theorem carried_adjacent_forces_bits (t : Trace) (P : Word → Word → Word) (st st' : Nat → Word)
    (j h i i' : Nat) (hj : RailCarriesUnbounded t P st j h i) (hj1 : RailCarriesUnbounded t P st' (j + 1) h i') :
    bitsOf i h = bitsOf i' 0 := by
  rw [← hj.2.1 h, ← hj1.2.1 0, bits_overlap]

/-- The forced equation is a real restriction: height 1 with slots 0 and 1 violates it. -/
theorem overlap_is_not_vacuous : ¬ (bitsOf 0 1 = bitsOf 1 0) := by
  unfold bitsOf
  norm_num

theorem bitsOf_high_zero (i h : Nat) (hi : i < 2 ^ (h - 2)) : bitsOf i h = 0 := by
  unfold bitsOf
  have : i >>> h = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega)))
  simp [this]

/-- At production shape every segment after the first would need an even slot. -/
theorem later_slot_even (t : Trace) (P : Word → Word → Word) (st st' : Nat → Word)
    (j h i i' : Nat) (hi : i < 2 ^ (h - 2))
    (hj : RailCarriesUnbounded t P st j h i) (hj1 : RailCarriesUnbounded t P st' (j + 1) h i') :
    bitsOf i' 0 = 0 := by
  rw [← carried_adjacent_forces_bits t P st st' j h i i' hj hj1]
  exact bitsOf_high_zero i h hi

theorem odd_later_slot_impossible (t : Trace) (P : Word → Word → Word) (st st' : Nat → Word)
    (j h i i' : Nat) (hi : i < 2 ^ (h - 2)) (hodd : i' % 2 = 1)
    (hj : RailCarriesUnbounded t P st j h i) (hj1 : RailCarriesUnbounded t P st' (j + 1) h i') : False := by
  have h0 := later_slot_even t P st st' j h i i' hi hj hj1
  unfold bitsOf at h0
  simp [Nat.shiftRight_zero, hodd] at h0

theorem subtree_root_is_a_leaf (t : Trace) (P : Word → Word → Word) (st st' : Nat → Word)
    (j h i i' : Nat) (hj : RailCarriesUnbounded t P st j h i) (hj1 : RailCarriesUnbounded t P st' (j + 1) h i') :
    Specie.Machines.Merkle.sub P st h (sibBase i h) = st' (sibBase i' 0) := by
  have h1 := carried_adjacent_forces t P st st' j h i i' hj hj1
  unfold sibsOf at h1
  exact h1


theorem col_502 (fr pp : Nat → Row) (pub : Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 502 fr pp pub r = fr r 502 := rfl

theorem col_514 (fr pp : Nat → Row) (pub : Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 514 fr pp pub r = fr r 514 := rfl

theorem col_48_is_rec (fr pp : Nat → Row) (pub : Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 48 fr pp pub (r + 1)
      = (pp r 0) * (fr r 263) + (((1) - (pp r 3)) * (pp r 2)) * (fr r 263)
        + (pp r 1) * (((Specie.Machines.ColBuilder.c2957 fr pp pub r) * (fr r 2953)) * (fr r 263))
        + (1 - ((pp r 0) + (((1) - (pp r 3)) * (pp r 2)) + (pp r 1)))
          * Specie.Machines.ColBuilder.col 48 fr pp pub r := rfl

theorem sibs_of_wit (T : Nat) (w : Specie.Machines.WitnessInput.Wit)
    (wired : Nat → Nat → Poseidon2.St) (pp : Nat → Row) (pub : Row) (j h k : Nat) :
    Specie.Machines.StateRail.sibs (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) pp pub) j h k
      = fun i : Fin 12 => w.SIB (j * h + 2 + k) i.val := by
  funext i
  fin_cases i <;> rfl

theorem bits_of_wit (T : Nat) (w : Specie.Machines.WitnessInput.Wit)
    (wired : Nat → Nat → Poseidon2.St) (pp : Nat → Row) (pub : Row) (j h k : Nat) :
    Specie.Machines.StateRail.bits (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) pp pub) j h k
      = w.BIT (j * h + 2 + k) := rfl


def selRail (P : Word → Word → Word) (st : Nat → Word) (h : Nat) (slotOf : Nat → Nat)
    (rest : Specie.Gen.WitnessBool.SelData) : Specie.Gen.WitnessBool.SelData :=
  { rest with
    dSIB := fun r i =>
      if hi : i < 12 then sibsOf P st (slotOf (r / h)) (r % h - 2) ⟨i, hi⟩ else 0
    pBIT := fun r => decide (bitsOf (slotOf (r / h)) (r % h - 2) = 1) }

theorem row_div (j h k : Nat) (hk : k + 2 < h) : (j * h + 2 + k) / h = j := by
  have hh : 0 < h := by omega
  have he : j * h + 2 + k = (2 + k) + h * j := by ring
  rw [he, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt (by omega)]
  omega

theorem row_mod (j h k : Nat) (hk : k + 2 < h) : (j * h + 2 + k) % h - 2 = k := by
  have he : j * h + 2 + k = (2 + k) + h * j := by ring
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The constructed rails satisfy both path conjuncts; only the old leaf remains a hypothesis. -/
theorem railCarries_of_selRail (T : Nat) (P : Word → Word → Word) (st : Nat → Word)
    (h : Nat) (slotOf : Nat → Nat) (rest : Specie.Gen.WitnessBool.SelData)
    (wired : Nat → Nat → Poseidon2.St) (pp : Nat → Row) (pub : Row) (j : Nat)
    (hleaf : Specie.Machines.StateRail.leafOld
        (traceOfFree T (Specie.Machines.WitnessOf.frOf
          (Specie.Gen.WitnessBool.witOf (selRail P st h slotOf rest)) wired) pp pub) j h
      = st (slotOf j)) :
    Specie.Block.StateRailWitness.RailCarries
      (traceOfFree T (Specie.Machines.WitnessOf.frOf
        (Specie.Gen.WitnessBool.witOf (selRail P st h slotOf rest)) wired) pp pub)
      P st j h (slotOf j) := by
  refine ⟨?_, ?_, hleaf⟩
  · intro k hk
    have hk2 : k + 2 < h := by omega
    rw [sibs_of_wit T (Specie.Gen.WitnessBool.witOf (selRail P st h slotOf rest)) wired pp pub j h k]
    funext i
    simp only [Specie.Gen.WitnessBool.witOf, selRail, row_div j h k hk2, row_mod j h k hk2,
      dif_pos i.isLt, Fin.eta]
  · intro k hk
    have hk2 : k + 2 < h := by omega
    rw [bits_of_wit T (Specie.Gen.WitnessBool.witOf (selRail P st h slotOf rest)) wired pp pub j h k]
    simp only [Specie.Gen.WitnessBool.witOf, selRail, row_div j h k hk2, row_mod j h k hk2]
    rcases bitsOf_01 (slotOf j) k with hb | hb <;> simp [hb]



/-- The slot touched by segment j, read from the block's segment list. -/
def slotOfSeg (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (j : Nat) : Nat :=
  ((segSpecs[j]?).map (·.slot)).getD 0

/-- The rails are carried by the block: slots come from its segments, only the old leaf is assumed. -/
theorem railCarries_of_block (T : Nat) (P : Word → Word → Word) (st : Nat → Word) (h : Nat)
    (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (rest : Specie.Gen.WitnessBool.SelData) (wired : Nat → Nat → Poseidon2.St)
    (pp : Nat → Row) (pub : Row) (j : Nat)
    (hleaf : Specie.Machines.StateRail.leafOld
        (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf
          (selRail P st h (slotOfSeg (Specie.Machines.WitnessSel.segSpecsOf H b)) rest)) wired) pp pub) j h
      = st (slotOfSeg (Specie.Machines.WitnessSel.segSpecsOf H b) j)) :
    Specie.Block.StateRailWitness.RailCarries
      (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf
        (selRail P st h (slotOfSeg (Specie.Machines.WitnessSel.segSpecsOf H b)) rest)) wired) pp pub)
      P st j h (slotOfSeg (Specie.Machines.WitnessSel.segSpecsOf H b) j) :=
  railCarries_of_selRail T P st h (slotOfSeg (Specie.Machines.WitnessSel.segSpecsOf H b)) rest wired pp pub j
    hleaf

end Specie.Block.RailCarried
