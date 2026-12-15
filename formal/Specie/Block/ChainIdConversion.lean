import Specie.Machines.FieldCollision
import Specie.Machines.BridgeModel
import Specie.Machines.SigState
import Specie.Block.FoldEvents
import Mathlib.Tactic

/-!
Collision extraction for the chain-id fold of a registration's parameters.

The chain id is a fold of the five registered parameter words over the seed [DOM_CHAIN_ID, 0, ...].
Two distinct parameter records with equal chain ids yield a compression collision at a named
position of the fold. Both sides share one seed and have equal length, so the single-seed pair
lemma `collision_witness` applies directly.

Assumptions: every parameter word is canonical (the transaction decoder checks this) and
`DOM_CHAIN_ID` is canonical (a bound, not a value). A signature-fold collision is already the
disjunction of an owner-fold and a message-fold collision, which are converted elsewhere.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.ChainIdConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol

variable {t : Trace} {H : Prim}

/-- The five parameter words of a registration, in the order the chain-id fold consumes them. -/
def paramList (p : RegParams) : List Word :=
  [p.burnContract, p.anchorGenesis, p.recoveryRule, p.releaseVkCommit, p.config]

theorem paramList_length (p : RegParams) : (paramList p).length = 5 := rfl

/-- Distinct parameter records give distinct word lists. -/
theorem paramList_ne {p p' : RegParams} (h : p ≠ p') : paramList p ≠ paramList p' := by
  intro he
  apply h
  simp only [paramList, List.cons.injEq] at he
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := he
  cases p; cases p'
  simp_all

/-- Every limb of every parameter word of the registration is canonical. -/
def RegParamsCanon (p : RegParams) : Prop := ∀ wd ∈ paramList p, ∀ i, Canon (wd i)

/-- The fold seed is canonical whenever `DOM_CHAIN_ID` is. -/
theorem chainIdSeed_canon {Q : Params} (hdom : Canon Q.DOM_CHAIN_ID) :
    ∀ i, Canon ((w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0) i) := by
  intro i
  simp only [w]
  split
  · exact hdom
  · exact ⟨by norm_num, by norm_num⟩

/-- A chain-id fold collision yields a compression collision at a named position of the fold. -/
theorem chainIdFoldCollision_field_events {Q : Params} {p p' : RegParams}
    (hP : H.P = PZ) (hdom : Canon Q.DOM_CHAIN_ID)
    (K : RegParamsCanon p) (K' : RegParamsCanon p')
    (hc : Specie.Machines.BridgeModel.ChainIdFoldCollision Q H p p') :
    ∃ k x y, k < 5 ∧ (paramList p)[k]? = some x ∧ (paramList p')[k]? = some y
      ∧ CompressionCollisionAt
          (((paramList p).take k).foldl PZ (w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0)) x
          (((paramList p').take k).foldl PZ (w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0)) y := by
  obtain ⟨heq, hne⟩ := hc
  have hseed := chainIdSeed_canon (Q := Q) hdom
  have hfold : (paramList p).foldl PZ (w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0)
      = (paramList p').foldl PZ (w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0) := by
    have h := heq
    simp only [chainIdFold, hP] at h
    exact h
  obtain ⟨k, x, y, hk, hx, hy, hpne, hpeq⟩ :=
    Specie.Machines.FoldPair.collision_witness PZ (w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0) 5
      (paramList p) (paramList p') (paramList_length p) (paramList_length p')
      ⟨paramList_ne hne, hfold⟩
  refine ⟨k, x, y, hk, hx, hy, ?_⟩
  have hdiff : ((paramList p).take k).foldl PZ (w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0)
      ≠ ((paramList p').take k).foldl PZ (w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0) ∨ x ≠ y := by
    by_contra hcon
    push_neg at hcon
    exact hpne (by rw [hcon.1, hcon.2])
  exact pair_collision
    (foldl_canon _ _ hseed) (K x (List.mem_of_getElem? hx))
    (foldl_canon _ _ hseed) (K' y (List.mem_of_getElem? hy))
    hdiff hpeq

/-- A signature-fold collision is an owner-fold or a message-fold collision. -/
theorem sigFoldCollision_covered {P : Word → Word → Word} {sigMsg : Nat → Word}
    (hc : Specie.Machines.SigState.SigFoldCollision t P sigMsg) :
    Specie.Machines.SigState.OwnerFoldCollision t P ∨ Specie.Machines.SigState.MsgFoldCollision t P sigMsg := hc

end Specie.Block.ChainIdConversion
