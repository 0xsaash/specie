import Specie.Machines.DerivedRanges
import Specie.Machines.LockAuth
import Specie.Gen.ExtractedOpStructure
import Specie.Gen.ExtractedStateRail
import Specie.Gen.ExtractedMaturationAccum
import Specie.Gen.ExtractedSalt
import Mathlib.Tactic

/-!
Maturation gates of the block AIR.
Hand-written gates, checked against the extracted gate list, for the maturation side of a block:
the sticky carry PREVMAT (a matured segment fired earlier in this block), the MAT2ACC counter
(running count of second fires, MATC1*PREVMAT) whose last-row value binds the boolean public
input has2_mat, the two 12-limb leaf welds (the first matured commit-row-1 leaf equals mcb0, a
later one equals mcb1), and the last-row pin mcb0 = ZERO when no maturation fired.
The gates hold modulo p and are lifted to the integers here over canonical cells.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.MaturationGates
open Specie.Trace Specie.Machines.LiftCore Specie.Layout Specie.Machines.DerivedRanges Specie.Machines.LockAuth

variable {t : Trace}

-- IDENTITY: block_tx24_maturation_accum ogc36
def g_prevmat0 : Gate := Specie.Extracted.MaturationAccum.ogc36
-- IDENTITY: block_tx24_maturation_accum ogc51
def g_prevmat_hold : Gate := Specie.Extracted.MaturationAccum.ogc51
-- IDENTITY: block_tx24_op_structure ogc430
def g_prevmat_set : Gate := Specie.Extracted.OpStructure.ogc430
-- IDENTITY: block_tx24_maturation_accum ogc37
def g_mat2acc0 : Gate := Specie.Extracted.MaturationAccum.ogc37
-- IDENTITY: block_tx24_maturation_accum ogc52
def g_mat2acc_step : Gate := Specie.Extracted.MaturationAccum.ogc52
-- IDENTITY: block_tx24_maturation_accum ogc50
def g_has2mat_last : Gate := Specie.Extracted.MaturationAccum.ogc50
-- IDENTITY: block_tx24_maturation_accum ogc54
def g_has2mat_bool : Gate := Specie.Extracted.MaturationAccum.ogc54
-- IDENTITY: block_tx24_state_rail ogc24
def g_mat_first0 : Gate := Specie.Extracted.StateRail.ogc24
-- IDENTITY: block_tx24_state_rail ogc25
def g_mat_first1 : Gate := Specie.Extracted.StateRail.ogc25
-- IDENTITY: block_tx24_state_rail ogc26
def g_mat_first2 : Gate := Specie.Extracted.StateRail.ogc26
-- IDENTITY: block_tx24_state_rail ogc27
def g_mat_first3 : Gate := Specie.Extracted.StateRail.ogc27
-- IDENTITY: block_tx24_state_rail ogc28
def g_mat_first4 : Gate := Specie.Extracted.StateRail.ogc28
-- IDENTITY: block_tx24_state_rail ogc29
def g_mat_first5 : Gate := Specie.Extracted.StateRail.ogc29
-- IDENTITY: block_tx24_state_rail ogc30
def g_mat_first6 : Gate := Specie.Extracted.StateRail.ogc30
-- IDENTITY: block_tx24_state_rail ogc31
def g_mat_first7 : Gate := Specie.Extracted.StateRail.ogc31
-- IDENTITY: block_tx24_state_rail ogc32
def g_mat_first8 : Gate := Specie.Extracted.StateRail.ogc32
-- IDENTITY: block_tx24_state_rail ogc33
def g_mat_first9 : Gate := Specie.Extracted.StateRail.ogc33
-- IDENTITY: block_tx24_state_rail ogc34
def g_mat_first10 : Gate := Specie.Extracted.StateRail.ogc34
-- IDENTITY: block_tx24_state_rail ogc35
def g_mat_first11 : Gate := Specie.Extracted.StateRail.ogc35
-- IDENTITY: block_tx24_state_rail ogc36
def g_mat_second0 : Gate := Specie.Extracted.StateRail.ogc36
-- IDENTITY: block_tx24_state_rail ogc37
def g_mat_second1 : Gate := Specie.Extracted.StateRail.ogc37
-- IDENTITY: block_tx24_state_rail ogc38
def g_mat_second2 : Gate := Specie.Extracted.StateRail.ogc38
-- IDENTITY: block_tx24_state_rail ogc39
def g_mat_second3 : Gate := Specie.Extracted.StateRail.ogc39
-- IDENTITY: block_tx24_state_rail ogc40
def g_mat_second4 : Gate := Specie.Extracted.StateRail.ogc40
-- IDENTITY: block_tx24_state_rail ogc41
def g_mat_second5 : Gate := Specie.Extracted.StateRail.ogc41
-- IDENTITY: block_tx24_state_rail ogc42
def g_mat_second6 : Gate := Specie.Extracted.StateRail.ogc42
-- IDENTITY: block_tx24_state_rail ogc43
def g_mat_second7 : Gate := Specie.Extracted.StateRail.ogc43
-- IDENTITY: block_tx24_state_rail ogc44
def g_mat_second8 : Gate := Specie.Extracted.StateRail.ogc44
-- IDENTITY: block_tx24_state_rail ogc45
def g_mat_second9 : Gate := Specie.Extracted.StateRail.ogc45
-- IDENTITY: block_tx24_state_rail ogc46
def g_mat_second10 : Gate := Specie.Extracted.StateRail.ogc46
-- IDENTITY: block_tx24_state_rail ogc47
def g_mat_second11 : Gate := Specie.Extracted.StateRail.ogc47
-- IDENTITY: block_tx24_op_structure ogc198
def g_mat_none0 : Gate := Specie.Extracted.OpStructure.ogc198
-- IDENTITY: block_tx24_op_structure ogc199
def g_mat_none1 : Gate := Specie.Extracted.OpStructure.ogc199
-- IDENTITY: block_tx24_op_structure ogc200
def g_mat_none2 : Gate := Specie.Extracted.OpStructure.ogc200
-- IDENTITY: block_tx24_op_structure ogc201
def g_mat_none3 : Gate := Specie.Extracted.OpStructure.ogc201
-- IDENTITY: block_tx24_op_structure ogc202
def g_mat_none4 : Gate := Specie.Extracted.OpStructure.ogc202
-- IDENTITY: block_tx24_op_structure ogc203
def g_mat_none5 : Gate := Specie.Extracted.OpStructure.ogc203
-- IDENTITY: block_tx24_op_structure ogc204
def g_mat_none6 : Gate := Specie.Extracted.OpStructure.ogc204
-- IDENTITY: block_tx24_op_structure ogc205
def g_mat_none7 : Gate := Specie.Extracted.OpStructure.ogc205
-- IDENTITY: block_tx24_op_structure ogc206
def g_mat_none8 : Gate := Specie.Extracted.OpStructure.ogc206
-- IDENTITY: block_tx24_op_structure ogc207
def g_mat_none9 : Gate := Specie.Extracted.OpStructure.ogc207
-- IDENTITY: block_tx24_op_structure ogc208
def g_mat_none10 : Gate := Specie.Extracted.OpStructure.ogc208
-- IDENTITY: block_tx24_op_structure ogc209
def g_mat_none11 : Gate := Specie.Extracted.OpStructure.ogc209

-- IDENTITY: block_tx24_op_structure ogc90
def g_amt_tail2 : Gate := Specie.Extracted.OpStructure.ogc90
-- IDENTITY: block_tx24_op_structure ogc91
def g_amt_tail3 : Gate := Specie.Extracted.OpStructure.ogc91
-- IDENTITY: block_tx24_op_structure ogc92
def g_amt_tail4 : Gate := Specie.Extracted.OpStructure.ogc92
-- IDENTITY: block_tx24_op_structure ogc93
def g_amt_tail5 : Gate := Specie.Extracted.OpStructure.ogc93
-- IDENTITY: block_tx24_op_structure ogc94
def g_amt_tail6 : Gate := Specie.Extracted.OpStructure.ogc94
-- IDENTITY: block_tx24_op_structure ogc95
def g_amt_tail7 : Gate := Specie.Extracted.OpStructure.ogc95
-- IDENTITY: block_tx24_op_structure ogc96
def g_amt_tail8 : Gate := Specie.Extracted.OpStructure.ogc96
-- IDENTITY: block_tx24_op_structure ogc97
def g_amt_tail9 : Gate := Specie.Extracted.OpStructure.ogc97
-- IDENTITY: block_tx24_op_structure ogc88
def g_amt_tail10 : Gate := Specie.Extracted.OpStructure.ogc88
-- IDENTITY: block_tx24_op_structure ogc89
def g_amt_tail11 : Gate := Specie.Extracted.OpStructure.ogc89

def amtTailGates : List Gate := [g_amt_tail2, g_amt_tail3, g_amt_tail4, g_amt_tail5, g_amt_tail6, g_amt_tail7, g_amt_tail8, g_amt_tail9, g_amt_tail10, g_amt_tail11]

-- IDENTITY: block_tx24_coinbase_salt ogc49
def g_salt1_0 : Gate := Specie.Extracted.Salt.ogc49
-- IDENTITY: block_tx24_coinbase_salt ogc50
def g_salt1_1 : Gate := Specie.Extracted.Salt.ogc50
-- IDENTITY: block_tx24_coinbase_salt ogc51
def g_salt1_2 : Gate := Specie.Extracted.Salt.ogc51
-- IDENTITY: block_tx24_coinbase_salt ogc52
def g_salt1_3 : Gate := Specie.Extracted.Salt.ogc52
-- IDENTITY: block_tx24_coinbase_salt ogc53
def g_salt1_4 : Gate := Specie.Extracted.Salt.ogc53
-- IDENTITY: block_tx24_coinbase_salt ogc54
def g_salt1_5 : Gate := Specie.Extracted.Salt.ogc54
-- IDENTITY: block_tx24_coinbase_salt ogc55
def g_salt1_6 : Gate := Specie.Extracted.Salt.ogc55
-- IDENTITY: block_tx24_coinbase_salt ogc56
def g_salt1_7 : Gate := Specie.Extracted.Salt.ogc56
-- IDENTITY: block_tx24_coinbase_salt ogc57
def g_salt1_8 : Gate := Specie.Extracted.Salt.ogc57
-- IDENTITY: block_tx24_coinbase_salt ogc58
def g_salt1_9 : Gate := Specie.Extracted.Salt.ogc58
-- IDENTITY: block_tx24_coinbase_salt ogc59
def g_salt1_10 : Gate := Specie.Extracted.Salt.ogc59
-- IDENTITY: block_tx24_coinbase_salt ogc60
def g_salt1_11 : Gate := Specie.Extracted.Salt.ogc60

def salt1Gates : List Gate := [g_salt1_0, g_salt1_1, g_salt1_2, g_salt1_3, g_salt1_4, g_salt1_5, g_salt1_6, g_salt1_7, g_salt1_8, g_salt1_9, g_salt1_10, g_salt1_11]
def salt1Gate (i : Nat) : Gate := fun l n lp np pub_ FIRST LAST TRANS => ((l 4824) * ((l (12 + i)) - (l (4800 + i))))
theorem salt1Gates_eq : salt1Gates = (List.range 12).map salt1Gate := by rfl
theorem salt1_mem (i : Nat) (hi : i < 12) : salt1Gate i ∈ salt1Gates := by
  rw [salt1Gates_eq]; exact List.mem_map_of_mem (List.mem_range.2 hi)


def firstGates : List Gate := [g_mat_first0, g_mat_first1, g_mat_first2, g_mat_first3, g_mat_first4, g_mat_first5, g_mat_first6, g_mat_first7, g_mat_first8, g_mat_first9, g_mat_first10, g_mat_first11]
def secondGates : List Gate := [g_mat_second0, g_mat_second1, g_mat_second2, g_mat_second3, g_mat_second4, g_mat_second5, g_mat_second6, g_mat_second7, g_mat_second8, g_mat_second9, g_mat_second10, g_mat_second11]
def noneGates : List Gate := [g_mat_none0, g_mat_none1, g_mat_none2, g_mat_none3, g_mat_none4, g_mat_none5, g_mat_none6, g_mat_none7, g_mat_none8, g_mat_none9, g_mat_none10, g_mat_none11]

/-- Premise: each field is one maturation gate of the deployed AIR, holding mod p. -/
structure MatGates (t : Trace) : Prop where
  prevmat0 : SatModP t g_prevmat0
  prevmat_hold : SatModP t g_prevmat_hold
  prevmat_set : SatModP t g_prevmat_set
  mat2acc0 : SatModP t g_mat2acc0
  mat2acc_step : SatModP t g_mat2acc_step
  has2mat_last : SatModP t g_has2mat_last
  has2mat_bool : SatModP t g_has2mat_bool
  first : SatAllModP t firstGates
  second : SatAllModP t secondGates
  none : SatAllModP t noneGates
  amt_tail : SatAllModP t amtTailGates


/-- PREVMAT is boolean on every row. -/
theorem prevmat_bool (C : Canon t) (B : Bools t) (G : MatGates t) : ∀ r, r < t.T → t.main r 4825 = 0 ∨ t.main r 4825 = 1 := by
  intro r
  induction r with
  | zero => intro h0; left; exact first_zero_of C G.prevmat0 rfl h0
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    rcases C.pp01 r 3 (by decide) with h3 | h3
    · rw [hold_step C G.prevmat_hold rfl r hr h3]; exact ih
    · have h := modp_interior G.prevmat_set r hr
      simp only [g_prevmat_set, Specie.Extracted.OpStructure.ogc430, h3] at h
      have c1 := C.main (r + 1) 4825
      rcases B.b 2969 (by decide) r (by omega) with f | f <;> rcases ih with e | e <;>
        simp only [f, e, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] at h <;>
        (have hz := lift1 C.prime h (by omega); omega)

/-- Inside a segment (not a last row) PREVMAT is held. -/
theorem prevmat_hold (C : Canon t) (G : MatGates t) (r : Nat) (hr : r + 1 < t.T) (h3 : t.pp r 3 = 0) :
    t.main (r + 1) 4825 = t.main r 4825 :=
  hold_step C G.prevmat_hold rfl r hr h3

/-- At a segment boundary the next PREVMAT is MAT or PREVMAT. -/
theorem prevmat_set (C : Canon t) (B : Bools t) (G : MatGates t) (r : Nat) (hr : r + 1 < t.T) (h3 : t.pp r 3 = 1) :
    t.main (r + 1) 4825 = t.main r 2969 + t.main r 4825 - t.main r 2969 * t.main r 4825 := by
  have h := modp_interior G.prevmat_set r hr
  simp only [g_prevmat_set, Specie.Extracted.OpStructure.ogc430, h3] at h
  have c1 := C.main (r + 1) 4825
  rcases B.b 2969 (by decide) r (by omega) with f | f <;> rcases prevmat_bool C B G r (by omega) with e | e <;>
    simp only [f, e, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] at h ⊢ <;>
    (have hz := lift1 C.prime h (by omega); omega)

/-- MAT2ACC advances by the second-fire term MATC1*PREVMAT. -/
theorem mat2acc_step (C : Canon t) (B : Bools t) (D : DRanges t) (G : MatGates t) (hH : t.T ≤ 1073741824) (r : Nat) (hr : r + 1 < t.T)
    (hacc : 0 ≤ t.main r 4826 ∧ t.main r 4826 ≤ r) :
    t.main (r + 1) 4826 = t.main r 4826 + t.main r 2970 * t.main r 4825 := by
  have h := modp_interior G.mat2acc_step r hr
  simp only [g_mat2acc_step, Specie.Extracted.MaturationAccum.ogc52] at h
  have c1 := C.main (r + 1) 4826
  rcases D.b01 2970 (by decide) r (by omega) with f | f <;> rcases prevmat_bool C B G r (by omega) with e | e <;>
    simp only [f, e, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] at h ⊢ <;>
    (have hz := lift1 C.prime h (by omega); omega)

/-- MAT2ACC is a count: 0 on the first row and at most r on row r. -/
theorem mat2acc_range (C : Canon t) (B : Bools t) (D : DRanges t) (G : MatGates t) (hH : t.T ≤ 1073741824) :
    ∀ r, r < t.T → 0 ≤ t.main r 4826 ∧ t.main r 4826 ≤ r := by
  intro r
  induction r with
  | zero => intro h0; have := first_zero_of C G.mat2acc0 rfl h0; simp [this]
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    rw [mat2acc_step C B D G hH r hr ih]
    have m := b01_range (D.b01 2970 (by decide) r (by omega)); have p := b01_range (prevmat_bool C B G r (by omega))
    constructor <;> push_cast <;> nlinarith [m.1, m.2, p.1, p.2, ih.1, ih.2]

/-- Public input has2_mat equals the last row's MAT2ACC + MATC1*PREVMAT. -/
theorem has2mat_eq (C : Canon t) (B : Bools t) (D : DRanges t) (G : MatGates t) (hH : t.T ≤ 1073741824) (r : Nat) (hr : r + 1 = t.T) :
    t.pub_ 157 = t.main r 4826 + t.main r 2970 * t.main r 4825 := by
  have h := modp_last G.has2mat_last r hr
  simp only [g_has2mat_last, Specie.Extracted.MaturationAccum.ogc50] at h
  have c := C.pub 157; have a := mat2acc_range C B D G hH r (by omega)
  rcases D.b01 2970 (by decide) r (by omega) with f | f <;> rcases prevmat_bool C B G r (by omega) with e | e <;>
    simp only [f, e, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] at h ⊢ <;>
    (have hz := lift1 C.prime h (by omega); omega)

/-- The public input has2_mat is boolean. -/
theorem has2mat_bool (C : Canon t) (G : MatGates t) (h0 : 0 < t.T) : t.pub_ 157 = 0 ∨ t.pub_ 157 = 1 := by
  have h := G.has2mat_bool 0 h0
  simp only [g_has2mat_bool, Specie.Extracted.MaturationAccum.ogc54] at h
  have c := C.pub 157
  have hz := lift2 C.prime h (by omega) (by omega)
  rcases mul_eq_zero.mp hz with e | e
  · left; exact e
  · right; linarith

/-- The first-leaf weld gate for limb i. -/
def firstGate (i : Nat) : Gate := fun l n lp np pub_ FIRST LAST TRANS => (((l 2970) * ((1) - (l 4825))) * ((l (263 + i)) - (pub_ (106 + i))))
def secondGate (i : Nat) : Gate := fun l n lp np pub_ FIRST LAST TRANS => (((l 2970) * (l 4825)) * ((l (263 + i)) - (pub_ (145 + i))))
def noneGate (i : Nat) : Gate := fun l n lp np pub_ FIRST LAST TRANS => (LAST * (((1) - (((l 4825) + (l 2969)) - ((l 4825) * (l 2969)))) * (pub_ (106 + i))))
def amtTailGate (i : Nat) : Gate := fun l n lp np pub_ FIRST LAST TRANS => (((lp 0) * ((1) - (l 4376))) * (l i))
theorem amtTailGates_eq : amtTailGates = (List.range' 2 10).map amtTailGate := by rfl
theorem amt_tail_mem (i : Nat) (h2 : 2 ≤ i) (hi : i < 12) : amtTailGate i ∈ amtTailGates := by
  rw [amtTailGates_eq]; exact List.mem_map_of_mem (List.mem_range'_1.2 ⟨h2, by omega⟩)
theorem firstGates_eq : firstGates = (List.range 12).map firstGate := by rfl
theorem secondGates_eq : secondGates = (List.range 12).map secondGate := by rfl
theorem noneGates_eq : noneGates = (List.range 12).map noneGate := by rfl
theorem first_mem (i : Nat) (hi : i < 12) : firstGate i ∈ firstGates := by
  rw [firstGates_eq]; exact List.mem_map_of_mem (List.mem_range.2 hi)
theorem second_mem (i : Nat) (hi : i < 12) : secondGate i ∈ secondGates := by
  rw [secondGates_eq]; exact List.mem_map_of_mem (List.mem_range.2 hi)
theorem none_mem (i : Nat) (hi : i < 12) : noneGate i ∈ noneGates := by
  rw [noneGates_eq]; exact List.mem_map_of_mem (List.mem_range.2 hi)

/-- On a matured commit-row-1 with no earlier maturation, the leaf equals mcb0. -/
theorem first_weld (C : Canon t) (G : MatGates t) (r : Nat) (hr : r < t.T) (h1 : t.main r 2970 = 1) (h0 : t.main r 4825 = 0) :
    word t r 263 = fun i : Fin 12 => t.pub_ (106 + i) := by
  funext i
  simp only [word]
  have h := G.first _ (first_mem i i.isLt) r hr
  simp only [firstGate, h1, h0] at h
  have c1 := C.main r (263 + i); have c2 := C.pub (106 + i)
  have hz := lift1 C.prime h (by omega)
  linarith

/-- On a matured commit-row-1 after an earlier maturation, the leaf equals mcb1. -/
theorem second_weld (C : Canon t) (G : MatGates t) (r : Nat) (hr : r < t.T) (h1 : t.main r 2970 = 1) (hp : t.main r 4825 = 1) :
    word t r 263 = fun i : Fin 12 => t.pub_ (145 + i) := by
  funext i
  simp only [word]
  have h := G.second _ (second_mem i i.isLt) r hr
  simp only [secondGate, h1, hp] at h
  have c1 := C.main r (263 + i); have c2 := C.pub (145 + i)
  have hz := lift1 C.prime h (by omega)
  linarith

/-- With no maturation in the block, mcb0 is pinned to zero on the last row. -/
theorem none_pin (C : Canon t) (G : MatGates t) (r : Nat) (hr : r + 1 = t.T) (hp : t.main r 4825 = 0) (hm : t.main r 2969 = 0) :
    (fun i : Fin 12 => t.pub_ (106 + i)) = ZERO := by
  funext i
  simp only [ZERO]
  have h := modp_last (G.none _ (none_mem i i.isLt)) r hr
  simp only [noneGate, hp, hm] at h
  have c2 := C.pub (106 + i)
  have hz := lift1 C.prime h (by omega)
  linarith

/-- On a non-register commit-row-0 the amount word's limbs 2..11 are zero. -/
theorem amt_tail_zero (C : Canon t) (G : MatGates t) (r : Nat) (hr : r < t.T) (h0 : t.pp r 0 = 1) (hreg : t.main r 4376 = 0) :
    ∀ i, 2 ≤ i → i < 12 → t.main r i = 0 := by
  intro i h2 hi
  have h := G.amt_tail _ (amt_tail_mem i h2 hi) r hr
  simp only [amtTailGate, h0, hreg] at h
  have c := C.main r i
  have hz := lift1 C.prime h (by omega)
  linarith

end Specie.Machines.MaturationGates
