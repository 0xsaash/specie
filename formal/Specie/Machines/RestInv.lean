import Specie.Machines.CompletenessAtBlock
import Specie.Block.ClassShape
import Specie.Machines.LaneInv
import Specie.Machines.LayoutJoint

/-!
Defines `restInv`, the block record with its zero-flag inverse lane filled in.
It is split out of `ClassComplete` so the canonicality chain (`SelCanonE` and friends) can name
it without importing the terminal completeness theorem.
-/

namespace Specie.Block.ClassComplete

open Specie.Gen.WitnessBool Specie.Machines.CompletenessAtBlock Specie.Block.ClassShape

/-- Sets the MWINV lane of a selector record to the inverse of 7 minus the top-seven-bit lane sum. -/
def restInv {Sig : Type} (C : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux) (pl ld sel : Nat) (s : SelData)
    (W : Nat → Nat → Specie.Poseidon2.St) : SelData :=
  { s with dMWINV := fun r => Specie.Machines.LaneInv.mwinvOf (Specie.Machines.LaneInv.Sbits (frB H b classH pl ld sel s W)
      (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r) }

end Specie.Block.ClassComplete
