import Specie.Machines.WitnessSel
import Specie.Machines.MerklePath

/-!
Fold rows of a state-op segment: the `SIB`, `RPSIB` and `INO[0..1]` witness columns.

The block builder walks the live tree through the block. For a state op, `SIB` holds the siblings
of its slot in the tree as the earlier ops left it, `RPSIB` those of the tree entering the block,
and fold row `d` (row `2 + d` of the segment) carries `order(oldNode_d, sibling_d, bit_d)` in `INO`,
of which only the first two limbs are witness data. This file computes those columns from the
parent state and the ops before the segment, reusing `MerklePath.sibsOf` and `StateRail.pathRoot`.

Only segments with a block-recorded slot (`hasBlockSlot`) are covered; coinbase and bridge tails
use a witness path the body does not record.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.WitnessFold

open Specie.Protocol Specie.Machines.WitnessSel Specie.Protocol.ExecLink Specie.Machines.LockAuth Specie.Machines.MerklePath Specie.Machines.StateRail

/-- The live state map entering segment `k`: the parent state with every earlier state op applied. -/
def liveBefore (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (k : Nat) : State :=
  ((opSpecs H b).take (k - b.coinbase.length)).foldl specStep st0

/-- The op spec and path level `d` when row `r` is a fold row of a state op. -/
def foldAt (ss : List OpSpec) (h r : Nat) : Option (OpSpec × Nat) :=
  if hasBlockSlot ss h r && 2 ≤ r % h then (ss[r / h]?).map (fun a => (a, r % h - 2)) else none

/-- The live sibling, entering-tree sibling and left half of `order(...)` for one fold row. -/
def foldWords (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (a : OpSpec) (k d : Nat) : Word × Word × Word :=
  let st := liveBefore H b st0 k
  let sw := sibsOf H.P st a.slot d
  let leaf : Word := if a.op = 0 then a.leaf else ZERO
  (sw, sibsOf H.P st0 a.slot d,
    orderL (bitsOf a.slot d) (pathRoot H.P leaf (sibsOf H.P st a.slot) (bitsOf a.slot) d) sw)

def limb (w : Word) (l : Nat) : Int := if hl : l < 12 then w ⟨l, hl⟩ else 0

/-- `SIB`: the sibling in the live tree. -/
def sibOf (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (ss : List OpSpec) (h : Nat)
    (rest : Nat → Nat → Int) : Nat → Nat → Int := fun r l =>
  match foldAt ss h r with
  | some (a, d) => limb (foldWords H b st0 a (r / h) d).1 l
  | none => rest r l

/-- `RPSIB`: the sibling in the entering tree. -/
def rpsibOf (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (ss : List OpSpec) (h : Nat)
    (rest : Nat → Nat → Int) : Nat → Nat → Int := fun r l =>
  match foldAt ss h r with
  | some (a, d) => limb (foldWords H b st0 a (r / h) d).2.1 l
  | none => rest r l

/-- `INO[0..1]` on a fold row. -/
def inoFoldOf (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (ss : List OpSpec) (h : Nat)
    (rest : Nat → Nat → Int) : Nat → Nat → Int := fun r l =>
  match foldAt ss h r with
  | some (a, d) => if l < 2 then limb (foldWords H b st0 a (r / h) d).2.2 l else rest r l
  | none => rest r l

/-- The witness record with its fold rows filled in. -/
def withFold (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (ss : List OpSpec) (h : Nat) (s : Specie.Gen.WitnessBool.SelData) : Specie.Gen.WitnessBool.SelData :=
  { s with dSIB := sibOf H b st0 ss h s.dSIB, dRPSIB := rpsibOf H b st0 ss h s.dRPSIB,
           dINO := inoFoldOf H b st0 ss h s.dINO }

end Specie.Machines.WitnessFold
