import Specie.Block.BridgeFinite
import BridgeEvalMod
import Mathlib.Tactic

/-!
The part of the bridge relation layer that needs the array evaluators.
`nfKeyW` is the nullifier key as a model `Word`, read off the array evaluator `nfKeyA`;
`nfKeyW_eq` proves it equals `nfKey`, and `releaseApplyB_sound` composes this with the
checked nullifier insertion and registry debit to give `ReleaseApply`.
The generated harness does not evaluate `nfKeyW` (two permutations are too costly for kernel
evaluation); it relates the exported key word to `nfKey` through a separate value check.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.BridgeRel

open Specie.Protocol Specie.Poseidon2 Specie.Machines.LockAuth Specie.DigEval Specie.Machines.BridgeModel
open Specie.BridgeEval Specie.Block.BridgeFinite

variable {H : Prim}


def nfKeyW (Q : Params) (cid nf : Word) : Word := wordOfK (nfKeyA Q cid nf)

theorem nfKeyW_eq (hP : H.P = PZ) (Q : Params) (cid nf : Word) : nfKeyW Q cid nf = nfKey Q H cid nf := by
  refine wordOfK_of_holds (nfKeyA_holds hP Q cid nf) (fun i => ?_)
  simp only [nfKey, hP]
  exact canon_PZ _ _ i

/-- The whole of `ReleaseApply`, with the nullifier key supplied by the proved evaluator. -/
theorem releaseApplyB_sound (hP : H.P = PZ) (Q : Params)
    {rocc rocc' : List (Nat × Entry)} {nocc nocc' : List (Nat × NLeaf)}
    {rl : Release} {ps : Nat → Option RegParams} {dg : Word} {i nj nlow : Nat} {nl : NLeaf}
    (hn : nullInsertB nocc nocc' (nfKeyW Q rl.chain rl.nf) nj nlow nl = true)
    (hd : debitB rocc rocc' rl.chain rl.gross i = true) :
    ReleaseApply Q H ⟨regOf rocc, nullOf nocc, ps, dg⟩ rl ⟨regOf rocc', nullOf nocc', ps, dg⟩ := by
  refine ⟨?_, debitB_sound rocc rocc' rl.chain rl.gross i hd, rfl, rfl⟩
  have := nullInsertB_sound nocc nocc' (nfKeyW Q rl.chain rl.nf) nj nlow nl hn
  rwa [nfKeyW_eq (H := H) hP Q rl.chain rl.nf] at this


end Specie.BridgeRel
