import Specie.Machines.CompletenessAtBlock
import Specie.Block.LaneAssemble
import Specie.Gen.WiredInst

/-!
Facts about the block's witness record that involve the inverse lane.
Covers MWINV, the SLO_SEG flag and the permutation outputs feeding the lane register: they are
bits or canonical values, SLO_SEG is constant inside a segment, and it fires only on real segments.
The terminal completeness theorem consumes these.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Specie.Block.LaneOff

open Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.WitnessPerm Specie.Machines.CompletenessAtBlock Specie.Machines.BitsAtWitness Specie.Machines.WitnessInput

theorem frOfPerm_cell (W : Nat → Nat → Specie.Poseidon2.St) (wit0 wit1 : Nat → Specie.Machines.ColBuilder.Row) (r j : Nat)
    (h : wit1 r j = wit0 r j) : frOfPerm W wit1 r j = frOfPerm W wit0 r j := by
  simp only [frOfPerm, h]

theorem frB_inv_off (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h pl ld sel : Nat)
    (s : SelData) (f : Nat → Int) (W : Nat → Nat → Specie.Poseidon2.St) (r j : Nat) (hj : j ≠ 5421) :
    frB H b h pl ld sel { s with dMWINV := f } W r j = frB H b h pl ld sel s W r j := by
  show frOfPerm W (frOfWit (witOf (selB H b h pl ld sel { s with dMWINV := f }))) r j
    = frOfPerm W (frOfWit (witOf (selB H b h pl ld sel s))) r j
  apply frOfPerm_cell
  simp only [frOfWit, if_neg hj]
  rfl

/-- SLO_SEG is a bit of the free assignment. -/
theorem slo_bit (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h pl ld sel : Nat)
    (rest : SelData) (W : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frB H b h pl ld sel rest W r 3458 = 0 ∨ frB H b h pl ld sel rest W r 3458 = 1 :=
  Specie.Machines.WitnessCond.free01_of (witOf (selB H b h pl ld sel rest)) W (bits_of _) r 3458 (by simp [Specie.Machines.ColBuilder.freeBitCols])

/-- DEL is a bit of the free assignment. -/
theorem del_bit (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h pl ld sel : Nat)
    (rest : SelData) (W : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frB H b h pl ld sel rest W r 2954 = 0 ∨ frB H b h pl ld sel rest W r 2954 = 1 :=
  Specie.Machines.WitnessCond.free01_of (witOf (selB H b h pl ld sel rest)) W (bits_of _) r 2954 (by simp [Specie.Machines.ColBuilder.freeBitCols])

/-- The permutation outputs feeding the lane register (columns 3650+j) are canonical. -/
theorem perm_canon (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h pl ld sel : Nat)
    (rest : SelData) (W : Nat → Nat → Specie.Poseidon2.St) :
    ∀ r j, j < 16 → Specie.Block.LaneRange.B (frB H b h pl ld sel rest W r (3650 + j)) := by
  intro r j hj
  have := carried_all W (frOfWit (witOf (selB H b h pl ld sel rest))) 3459 (by simp [permBases]) r (191 + j) (by omega)
  have e : (3459 + (191 + j)) = 3650 + j := by omega
  rw [e] at this
  show Specie.Block.LaneRange.B (frOfPerm W (frOfWit (witOf (selB H b h pl ld sel rest))) r (3650 + j))
  rw [this]
  exact Specie.Machines.PermWiring.toInt_canon _


/-- SLO_SEG of the block's record, as the free cell. -/
theorem slo_cell (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h pl ld sel : Nat)
    (rest : SelData) (W : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frB H b h pl ld sel rest W r 3458 = if (selB H b h pl ld sel rest).pSLO_SEG r then 1 else 0 := rfl

/-- SLO_SEG is constant inside a segment. -/
theorem slo_const (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h pl ld sel : Nat)
    (rest : SelData) (W : Nat → Nat → Specie.Poseidon2.St)
    (hpl : Specie.Machines.WitnessSel.PlaceRec (Specie.Machines.WitnessSel.segSpecsOf H b) h (selB H b h pl ld sel rest)) (hh : 0 < h) :
    ∀ r, (r + 1) % h ≠ 0 → frB H b h pl ld sel rest W (r + 1) 3458 = frB H b h pl ld sel rest W r 3458 := by
  intro r hr
  have hdiv : (r + 1) / h = r / h :=
    Nat.succ_div_of_not_dvd (fun hd => hr (Nat.mod_eq_zero_of_dvd hd))
  rw [slo_cell, slo_cell, hpl.slo]
  simp only [Specie.Machines.WitnessSel.sloAt, Specie.Machines.WitnessSel.sloOf, hdiv, Specie.Machines.WitnessSel.hasNextAt, (hpl.verConst (r + 1) r hdiv).1,
    (hpl.verConst (r + 1) r hdiv).2]
  try rfl

/-- SLO_SEG is 1 only on a real segment, at rows below segs*h. -/
theorem slo_live (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h pl ld sel segs : Nat)
    (rest : SelData) (W : Nat → Nat → Specie.Poseidon2.St)
    (hpl : Specie.Machines.WitnessSel.PlaceRec (Specie.Machines.WitnessSel.segSpecsOf H b) h (selB H b h pl ld sel rest)) (hseg : (Specie.Machines.WitnessSel.segSpecsOf H b).length ≤ segs) (hh : 0 < h) :
    ∀ r, frB H b h pl ld sel rest W r 3458 = 1 → r < segs * h := by
  intro r hr
  rw [slo_cell, hpl.slo] at hr
  by_contra hge
  have hlt : (Specie.Machines.WitnessSel.segSpecsOf H b).length ≤ r / h := by
    by_contra hn
    apply hge
    have : r / h < segs := by omega
    calc r < (r / h + 1) * h := by
          have := Nat.lt_mul_div_succ r hh
          simpa [Nat.mul_comm] using this
      _ ≤ segs * h := Nat.mul_le_mul_right h (by omega)
  have hnone : (Specie.Machines.WitnessSel.segSpecsOf H b)[r / h]? = none := List.getElem?_eq_none hlt
  simp [Specie.Machines.WitnessSel.sloAt, Specie.Machines.WitnessSel.sloOf, hnone] at hr

end Specie.Block.LaneOff
