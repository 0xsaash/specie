import Specie.Machines.WitnessCond
import Specie.Protocol.ExecLink

/-!
The op-class selectors are forced by the op type.

`OpFacts` asks that `DEL + INS + SLOCKW + SREGW + MAT = ISACT` on every row and that
`SRELW * (1 - INS) = 0`. Both follow from what the selectors mean once the row's op type is named,
using the production numbering: 0 input delete, 1 output insert, 2 coinbase insert (matured),
3 bridge lock reserve, 4 bridge release (sets both `SRELW` and `INS`), 5 bridge register.
A release inserts the released coin into the state, so a release row is an insert row. A padding
row has every selector `0`. The op assignment is derived from a block's execution op sequence.
-/

namespace Specie.Machines.WitnessOps

open Specie.Trace Specie.Lift Specie.Machines.WitnessInput Specie.Machines.WitnessCond

/-- The op type a row carries, `none` on a padding row. -/
abbrev OpAt := Nat → Option Nat

def selDEL    (ot : OpAt) (r : Nat) : Int := if ot r = some 0 then 1 else 0
def selINS    (ot : OpAt) (r : Nat) : Int := if ot r = some 1 ∨ ot r = some 4 then 1 else 0
def selMAT    (ot : OpAt) (r : Nat) : Int := if ot r = some 2 then 1 else 0
def selSLOCKW (ot : OpAt) (r : Nat) : Int := if ot r = some 3 then 1 else 0
def selSRELW  (ot : OpAt) (r : Nat) : Int := if ot r = some 4 then 1 else 0
def selSREGW  (ot : OpAt) (r : Nat) : Int := if ot r = some 5 then 1 else 0

/-- A row is active exactly when it carries one of the six op types. -/
def selISACT (ot : OpAt) (r : Nat) : Int :=
  if ot r = some 0 ∨ ot r = some 1 ∨ ot r = some 2 ∨ ot r = some 3 ∨ ot r = some 4 ∨ ot r = some 5
  then 1 else 0

/-- Each active row contributes exactly one of the five class selectors. -/
theorem partition_of (ot : OpAt) (r : Nat) :
    selDEL ot r + selINS ot r + selSLOCKW ot r + selSREGW ot r + selMAT ot r = selISACT ot r := by
  unfold selDEL selINS selSLOCKW selSREGW selMAT selISACT
  rcases h : ot r with _ | k
  · simp [h]
  · match k with
    | 0 => simp [h]
    | 1 => simp [h]
    | 2 => simp [h]
    | 3 => simp [h]
    | 4 => simp [h]
    | 5 => simp [h]
    | (n+6) => simp [h]

/-- A release row is an insert row, so `SRELW * (1 - INS)` vanishes. -/
theorem rel_ins_of (ot : OpAt) (r : Nat) :
    selSRELW ot r * (1 - selINS ot r) = 0 := by
  unfold selSRELW selINS
  rcases h : ot r with _ | k
  · simp [h]
  · match k with
    | 0 => simp [h]
    | 1 => simp [h]
    | 2 => simp [h]
    | 3 => simp [h]
    | 4 => simp [h]
    | 5 => simp [h]
    | (n+6) => simp [h]

/-- `OpFacts` holds for a witness whose selectors are the ones derived from the op types. -/
theorem opFacts_of (w : Wit) (ot : OpAt)
    (hDEL : w.DEL = selDEL ot) (hINS : w.INS = selINS ot) (hMAT : w.MAT = selMAT ot)
    (hLOCK : w.SLOCKW = selSLOCKW ot) (hREG : w.SREGW = selSREGW ot)
    (hREL : w.SRELW = selSRELW ot) (hACT : w.ISACT = selISACT ot) :
    OpFacts w where
  partition := by intro r; rw [hDEL, hINS, hLOCK, hREG, hMAT, hACT]; exact partition_of ot r
  rel_ins := by intro r; rw [hREL, hINS]; exact rel_ins_of ot r


/-- Row `r` belongs to segment `r / h`; rows past the last segment are padding. -/
def opAtOfSegOps (segOps : List Nat) (h : Nat) : OpAt := fun r => segOps[r / h]?

/-- The execution op types of a block in canonical order. -/
def execSegOps (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) : List Nat :=
  (Specie.Protocol.ExecLink.opSpecs H b).map (·.op)

theorem opFacts_of_segOps (w : Wit) (segOps : List Nat) (h : Nat)
    (hDEL : w.DEL = selDEL (opAtOfSegOps segOps h)) (hINS : w.INS = selINS (opAtOfSegOps segOps h))
    (hMAT : w.MAT = selMAT (opAtOfSegOps segOps h))
    (hLOCK : w.SLOCKW = selSLOCKW (opAtOfSegOps segOps h))
    (hREG : w.SREGW = selSREGW (opAtOfSegOps segOps h))
    (hREL : w.SRELW = selSRELW (opAtOfSegOps segOps h))
    (hACT : w.ISACT = selISACT (opAtOfSegOps segOps h)) :
    OpFacts w :=
  opFacts_of w (opAtOfSegOps segOps h) hDEL hINS hMAT hLOCK hREG hREL hACT

theorem execSegOps_eq (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) :
    execSegOps H b = (Specie.Protocol.ExecLink.opSpecs H b).map (·.op) := rfl

example :
    selSRELW (fun _ => some 4) 0 = 1 ∧ selINS (fun _ => some 4) 0 = 1
    ∧ selSRELW (fun _ => some 4) 0 * (1 - selINS (fun _ => some 4) 0) = 0 :=
  ⟨by simp [selSRELW], by simp [selINS], rel_ins_of _ 0⟩

example :
    selSLOCKW (fun _ => some 3) 0 = 1 ∧ selISACT (fun _ => some 3) 0 = 1
    ∧ selDEL (fun _ => some 3) 0 = 0 :=
  ⟨by simp [selSLOCKW], by simp [selISACT], by simp [selDEL]⟩

example : selISACT (fun _ => none) 0 = 0 := by simp [selISACT]

end Specie.Machines.WitnessOps
