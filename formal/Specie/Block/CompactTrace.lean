import Specie.Block.CompactSoundness
import Specie.Machines.LiftCore

namespace Specie.Block.CompactLedger
open Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Trace
open CompactSoundness (Matrix)

def extend (rows : Matrix T) (r j : Nat) : K :=
  if h : r < T then rows ⟨r,h⟩ j else 0

/-- The ledger trace the compact-block theorems in `Specie.Block.CompactLedger` are about. A
compact-block proof is a satisfying assignment of the compact AIR: `WideSat wide fixed pi`
(`Specie.Block.CompactSoundness`) says the wide matrix `wide`, the preprocessed matrix `fixed`
and the public-input vector `pi` satisfy every composed gate. The ledger reasons about
`Int`-typed traces, so this definition lifts the assignment: every main and preprocessed cell
is the canonical representative (`ZMod.val`) of the corresponding field element, which is the
mod-p canonical lift, and `canonical` below records that each cell lies in `[0, p)`. Every
`CompactLedger` theorem takes the trace in this shape and discharges the ledger's permutation
obligations from `WideSat` alone. -/
def trace (wide fixed : Matrix T) (pi : Nat → K) : Trace where
  T := T
  main r j := (extend wide r j).val
  pp r j := (extend fixed r j).val
  pub_ j := (pi j).val

theorem canonical (wide fixed : Matrix T) (pi : Nat → K) :
    Specie.Machines.LiftCore.CanonCells (trace wide fixed pi) := by
  have bound (z : K) : 0 ≤ (z.val : Int) ∧ (z.val : Int) < 2130706433 := by
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast z.val_lt⟩
  exact ⟨Specie.Machines.MsgLane.koala_prime,fun r j => bound _,fun j => bound _⟩

theorem cells (wide fixed : Matrix T) (pi : Nat → K) (n : Fin T) :
    cellK (trace wide fixed pi) n.val = wide n := by
  funext j
  simp [cellK,trace,extend,n.isLt]

theorem main_cast (wide fixed : Matrix T) (pi : Nat → K) (n : Fin T) (j : Nat) :
    (((trace wide fixed pi).main n.val j : Int) : K) = wide n j := congrFun (cells wide fixed pi n) j

end Specie.Block.CompactLedger
