import Specie.Block.AggWorkWeld
import Specie.Block.AggDescent

/-!
A verification model in which every accepted work-wrap input is covered by one trace.
`WorkFieldTraceOf` quantifies over all witnesses accepted by `WorkComponents`, so a single
satisfying trace must cover every accepted input. `AggDescent.Usable` cannot serve: its
`CompVerified` only requires a 16-bit work slice, so it accepts zero work at a nonzero target,
which no trace matches (work24's division identity forces `work*(target+1) + r = 2^256`).
Here `CompVerified` at the work tag requires the component to equal a given public-input vector,
so every accepted witness carries that vector's target and work slices. The vector is a
parameter: the costly kernel check against an exported trace stays outside the corpus build.
Limits: only one target is accepted, and this model cannot carry `Usable.soundness`, whose
zero cumulative work contradicts a real work value.
-/

set_option autoImplicit false

namespace Specie.Block.WorkPinnedModel

open Specie.Block.AggInterface
open Specie.Trace

/-- The target slice (first 256 public inputs) of the work wrap, as `WorkComponents` reads it. -/
def targetOf (pis : List Nat) : List Nat := pis.take 256

/-- The 16 work-group values following the target, as `WorkComponents` reads them. -/
def workOf (pis : List Nat) : List Nat := (pis.drop 256).take 16

/-- `Usable`'s proof system, except that at the work tag a component must equal `pis`. -/
noncomputable def V (cfg : Config) (pis : List Nat) : ProofSystem :=
  { Specie.Block.AggDescent.Usable.V with
      CompVerified := fun tag c =>
        (tag = cfg.workVkTag → c = pis)
          ∧ ∀ g, g < 16 → ((c.drop 256).take 16).getD g 0 < Specie.Machines.WorkSpec.groupBase }

@[simp] theorem compPis_eq (cfg : Config) (pis : List Nat) (c : List Nat) :
    (V cfg pis).compPis c = c := rfl

/-- `Usable`'s witness with the work wrap and its two slices replaced by `pis`. -/
noncomputable def wit (cfg : Config) (pis : List Nat) : StepWitness (V cfg pis) :=
  let u := Specie.Block.AggDescent.Usable.wit 1 1 0
  { inner := u.inner
    oldRoot := u.oldRoot
    hashPrev := u.hashPrev
    enteringQ := u.enteringQ
    slot := u.slot
    heightBits := u.heightBits
    workGroups := workOf pis
    targetBits := targetOf pis
    nbitsLo := u.nbitsLo
    nbitsHi := u.nbitsHi
    cond := u.cond
    ringP := u.ringP
    workP := pis
    classProofs := u.classProofs
    sels := u.sels
    accBits := u.accBits
    accCarry := u.accCarry
    aggRegIn := u.aggRegIn
    aggNullIn := u.aggNullIn
    aggRegOut := u.aggRegOut
    aggNullOut := u.aggNullOut
    enteringPeaks := u.enteringPeaks
    histLeaf0 := u.histLeaf0
    histLeafH := u.histLeafH
    histCarry := u.histCarry
    bridgeRootHdr := u.bridgeRootHdr
    bridgeP := u.bridgeP
    blockDigest := u.blockDigest
    powWords := u.powWords
    nbits := u.nbits }

/-- `WorkComponents` holds for `wit`, so the quantified premise is not vacuous. -/
theorem components (cfg : Config) (pis : List Nat) (hlen : pis.length = 280)
    (hrange : ∀ g, g < 16 → (workOf pis).getD g 0 < Specie.Machines.WorkSpec.groupBase) :
    WorkComponents (V cfg pis) cfg (wit cfg pis) where
  work_verified :=
    ⟨fun _ => by simp [wit], fun g hg => by simpa [wit, workOf] using hrange g hg⟩
  work_pis_len := by simpa [wit] using hlen
  target_is_work_pi := by simp [airSlice, wit, targetOf]
  work_is_work_pi := by simp [airSlice, wit, workOf]

/-- One trace over the pinned public inputs yields `WorkFieldTraceOf` for every accepted witness. -/
theorem workFieldTraceOf_of_trace (cfg : Config) (pis : List Nat)
    (t : Trace)
    (hc : Specie.Block.WorkFieldLift.CanonW t)
    (hs : Specie.Lift.SatAllModP t Specie.Extracted.WorkIndex.allGates)
    (hT : 0 < t.T)
    (htb : ∀ s, s < 256 → t.pub_ s = ((targetOf pis).getD s 0 : Int))
    (hwg : ∀ g, g < 16 → t.pub_ (256 + g) = ((workOf pis).getD g 0 : Int)) :
    Specie.Block.AggWorkWeld.WorkFieldTraceOf (V cfg pis) cfg := by
  refine ⟨fun w SW => ⟨t, hc, hs, hT, ?_, ?_⟩⟩
  ·
    have hp : w.workP = pis := SW.work_verified.1 rfl
    have ht : w.targetBits = targetOf pis := by
      have := SW.target_is_work_pi
      rw [show airSlice (V cfg pis) w.workP 0 256 = targetOf pis by
        simp [airSlice, hp, targetOf]] at this
      exact this.symm
    rw [ht]; exact htb
  · have hp : w.workP = pis := SW.work_verified.1 rfl
    have hw : w.workGroups = workOf pis := by
      have := SW.work_is_work_pi
      rw [show airSlice (V cfg pis) w.workP 256 16 = workOf pis by
        simp [airSlice, hp, workOf]] at this
      exact this.symm
    rw [hw]; exact hwg

/-- The full work interface follows from the same trace via `AggWorkWeld`. -/
theorem workTraceOf_of_trace (cfg : Config) (pis : List Nat) (t : Trace)
    (hc : Specie.Block.WorkFieldLift.CanonW t)
    (hs : Specie.Lift.SatAllModP t Specie.Extracted.WorkIndex.allGates)
    (hT : 0 < t.T)
    (htb : ∀ s, s < 256 → t.pub_ s = ((targetOf pis).getD s 0 : Int))
    (hwg : ∀ g, g < 16 → t.pub_ (256 + g) = ((workOf pis).getD g 0 : Int)) :
    Specie.Block.AggWorkWeld.WorkTraceOf (V cfg pis) cfg :=
  Specie.Block.AggWorkWeld.workTraceOf_of_field (workFieldTraceOf_of_trace cfg pis t hc hs hT htb hwg)

end Specie.Block.WorkPinnedModel
