import Specie.Machines.PermWired

/-!
Named pins for constants that the generated wiring types by hand.

The generated module `Specie.Machines.PermWired` carries each domain tag as an inline literal, which
`check_lean_consts.py` cannot see: it only compares named pins against production. This module
names the bridge-coin tag (compared against `DOM_BRIDGE_COIN` in production) and proves the
generated wiring uses exactly that value, so the literal and the pin cannot drift apart.
-/

namespace Specie.Block.ConstPins

open Specie.Machines.PermWired Specie.Poseidon2

/-- The bridge-coin domain tag, placed on lane 12 of the permutation block at base 2228. -/
def DOM_BRIDGE_COIN : Nat := 1111707470

/-- The generated wiring of the bridge-coin permutation block feeds the pinned tag on lane 12. -/
theorem wired_2228_tag (free pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_2228 free pp pub r 12 = (((DOM_BRIDGE_COIN : Int) : Int) : K) := by
  simp [wired_2228, DOM_BRIDGE_COIN]

end Specie.Block.ConstPins
