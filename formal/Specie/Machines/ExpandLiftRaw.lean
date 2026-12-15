import Specie.Gen.GenPermConnect
import Specie.Machines.MsgLane
import Mathlib.Tactic

/-!
Derives the faithfulness of the AIR's message expansion lanes instead of assuming it.
The block AIR emits the expansion as an ordinary permutation block over
[DIGACC || [DOM_DIGEST, 0^11]], and the sixteen expansion lanes are that permutation's
output columns, so ExpandFaithful follows
from the block's exported permutation equations.
The base column and input wiring are the ones recovered from the production AIR and checked lane by
lane against the extracted permutation inputs by the CI wiring checker.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.ExpandLiftRaw

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Gen.GenPerm

/-- Reads any of the permutation's 24 output lanes of a block as an integer. -/
theorem block_lane {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) {r base i : Nat} {a b : Word} (hi : i < 24)
    (B : PermBlock (cellK t r) base (packW (ofWord a) (ofWord b))) :
    t.main r (base + 191 + i) = ((permute (packW (ofWord a) (ofWord b)) i).val : Int) := by
  have hf := perm_block_faithful B i hi
  have hidx : base + 119 + 3 * 24 + i = base + 191 + i := by omega
  rw [hidx] at hf
  have h2 := congrArg (fun z : K => (z.val : Int)) hf
  simpa [cellK, Poseidon2.val_of_canon (C.main r (base + 191 + i))] using h2

/-- Domain tag of the digest expansion, kept a named def so CI can compare it to production. -/
def DOM_DIGEST : Int := 1397773400

/-- The expansion block's second half, [DOM_DIGEST, 0^11]. -/
def domDigestW : Word := fun i => if i.val = 0 then DOM_DIGEST else 0

/-- The protocol's message expansion: the sixteen permutation output lanes over [d || domain half]. -/
def EZ (d : Word) : Specie.Machines.MsgLane.Lanes := fun i => ((permute (packW (ofWord d) (ofWord domDigestW)) i.val).val : Int)

/-- What the block AIR provides: on every row, the expansion block satisfies the permutation equations. -/
structure ExpandPermBlock (t : Trace) : Prop where
  mexp : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 3459 (packW (ofWord (word t r 2989)) (ofWord domDigestW))

/-- The AIR's expansion lanes equal the protocol expansion EZ (ExpandFaithful). -/
theorem expand_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : ExpandPermBlock t) :
    Specie.Machines.MsgLane.ExpandFaithful t EZ := by
  intro r hr i
  have h := block_lane C (i := i.val) (by omega) (Specie.Gen.GenPermConnect.raw_to_perm (B.mexp r hr))
  simpa [EZ] using h

end Specie.Machines.ExpandLiftRaw
