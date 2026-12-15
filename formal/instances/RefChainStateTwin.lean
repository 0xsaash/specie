/-!
Computes the empty state root and compares it with the fixture's exported stateRoot.

The empty state root is a depth-30 Merkle fold over a constant slot map, which collapses to a
30-step
ladder of Poseidon2 compressions (merkle_const). This file evaluates that ladder on the Array twin
of
the permutation and compares its 48 bytes with the exported root.

The comparison is executed by Lean's evaluator, not reduced by the kernel, because reducing even one
compression is impractical. What ties the executed result to the model root is ladder_bytes, a
proved
equality built from the permutation twin's pzA_holds by induction and powDigestBytesA_eq.
The evidence is therefore: merkle_const (kernel) + ladder_bytes (kernel) + the comparison
(executed).
-/

namespace Specie.RefChainStateTwin

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec
open Specie.PermEval Specie.DigEval Specie.PowEval
open Specie.RefChainChainFixture Specie.RefChainPrim


/-- The bottom-up compression ladder of levelUp, computed over Array K. -/
def levelUpA : Nat → Array Specie.Poseidon2.K → Array Specie.Poseidon2.K
  | 0, v => v
  | D + 1, v => levelUpA D (pzA v v)

/-- The array ladder carries the model ladder at every depth. -/
theorem levelUpA_holds : ∀ (D : Nat) (a : Array Specie.Poseidon2.K) (v : Word),
    Holds a v → Holds (levelUpA D a) (levelUp Specie.Poseidon2.PZ D v)
  | 0, _, _, h => h
  | D + 1, a, v, h => levelUpA_holds D (pzA a a) (Specie.Poseidon2.PZ v v) (pzA_holds h h)

/-- A ladder of positive depth is a compression output, hence has canonical limbs. -/
theorem levelUp_succ_pz : ∀ (D : Nat) (v : Word),
    ∃ w, levelUp Specie.Poseidon2.PZ (D + 1) v = Specie.Poseidon2.PZ w w
  | 0, v => ⟨v, rfl⟩
  | D + 1, v => levelUp_succ_pz D (Specie.Poseidon2.PZ v v)

theorem levelUp_canon (D : Nat) (v : Word) (i : Fin 12) :
    Specie.Machines.FieldCollision.Canon (levelUp Specie.Poseidon2.PZ (D + 1) v i) := by
  obtain ⟨w, hw⟩ := levelUp_succ_pz D v
  rw [hw]
  exact canon_PZ w w i

/-- The array ladder's 48 bytes equal the model ladder's, licensing the executed comparison. -/
theorem ladder_bytes (D : Nat) (v : Word) :
    powDigestBytesA (levelUpA (D + 1) (toA12 v)) = powDigestBytes (levelUp Specie.Poseidon2.PZ (D + 1) v) :=
  powDigestBytesA_eq (levelUpA_holds (D + 1) (toA12 v) v (holds_toA12 v)) (levelUp_canon D v)

/-- The model's depth-30 root of the empty state, as bytes, equals the ladder over ZERO. -/
theorem treeRoot_bytes :
    powDigestBytes (H.treeRoot emptyState) = powDigestBytes (levelUp Specie.Poseidon2.PZ 30 ZERO) := by
  rw [empty_state_root]


def stateRootA : List Nat := powDigestBytesA (levelUpA 30 (toA12 ZERO))

private def agree (name : String) (got want : List Nat) : IO Nat :=
  if got == want then do IO.println s!"  ok    {name}"; pure 0
  else do IO.println s!"  FAIL  {name}: got {got} want {want}"; pure 1

private def differ (name : String) (got want : List Nat) : IO Nat :=
  if got != want then do IO.println s!"  ok    {name}"; pure 0
  else do IO.println s!"  FAIL  {name}: INDISTINGUISHABLE from the exported state root"; pure 1

def stateMain : IO Unit := do
  let mut bad := 0
  bad := bad + (← agree "state root: the depth-30 ladder's BYTES are the exported stateRoot"
                   stateRootA stateRoot)
  bad := bad + (← differ "discrimination: depth 29 DIFFERS"
                   (powDigestBytesA (levelUpA 29 (toA12 ZERO))) stateRoot)
  bad := bad + (← differ "discrimination: depth 31 DIFFERS"
                   (powDigestBytesA (levelUpA 31 (toA12 ZERO))) stateRoot)
  bad := bad + (← differ "discrimination: a non-zero leaf DIFFERS"
                   (powDigestBytesA (levelUpA 30 (toA12 (fun i => if i.val = 0 then 1 else 0)))) stateRoot)
  if bad == 0 then
    IO.println "STATE: GREEN -- EXECUTED (Lean's evaluator, not the kernel), licensed by the PROVED"
    IO.println "              ladder_bytes. This is not a kernel-checked equality."
  else
    IO.println s!"STATE: RED -- {bad} comparison(s) failed"

end Specie.RefChainStateTwin

/-- `--run` looks for `main` at the ROOT namespace -/
def main : IO Unit := Specie.RefChainStateTwin.stateMain
