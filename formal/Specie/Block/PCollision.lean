import Specie.Protocol.ValidBlock

namespace Specie.Block.BlockComposition

open Specie.Protocol Specie.Machines.LockAuth

def PCollision (H : Prim) (x y x' y' : Word) : Prop := H.P x y = H.P x' y' ∧ (x ≠ x' ∨ y ≠ y')

end Specie.Block.BlockComposition
