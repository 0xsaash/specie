import Specie.Block.BridgeInv
import Specie.Block.BridgeBlockExec
import Mathlib.Tactic

/-!
Discharges the entering-state hypotheses of the executable bridge results from `BridgeInv`.

`BridgeBlockExec` and `BridgeRegExec` assume `RegistryUnique` and `AnchorInv` of the entering state.
`BridgeInv`, the bundle `BridgeDispatch` takes and returns, already contains both: `regDistinct`
is `RegistryUnique` with its arguments reordered, and `anchor` is `AnchorInv`.
This module proves that equivalence and restates the executable results under `BridgeInv`.
It has no fold over a block sequence: that induction lives with whoever iterates the dispatcher,
starting from `bridgeInv_genesis`. Everything here is model level.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.BridgeChainLevel

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel Specie.Block.BridgeFinite
open Specie.Block.BridgeExec Specie.Block.BridgeRegExec Specie.Block.BridgeBlockExec Specie.Block.BridgeEnvelope
open Specie.Block.BridgeUnique Specie.Block.BridgeInv Specie.Block.IndexedSplice Specie.Block.IndexedSpliceInv

variable {Sig : Type}


/-- `RegistryUnique` and leaf-level `Distinct` over `regOps` are the same statement. -/
theorem registryUnique_iff_distinct (Q : Params) (H : Prim) (a : Word) (r : RegistryM) :
    RegistryUnique r ↔ Distinct (regOps Q H a) r := by
  constructor
  · intro U k l k' l' hk hk' hkey; exact U k k' l l' hk hk' hkey
  · intro D i j e f hi hj hcid; exact D i e j f hi hj hcid

/-- The bridge invariant implies the registry has unique chain ids. -/
theorem registryUnique_of_bridgeInv (Q : Params) (H : Prim) (b : BridgeM)
    (I : BridgeInv Q H b) : RegistryUnique b.reg :=
  (registryUnique_iff_distinct Q H ZERO b.reg).mpr I.regDistinct

/-- The bridge invariant carries the registration anchor invariant. -/
theorem anchorInv_of_bridgeInv (Q : Params) (H : Prim) (b : BridgeM)
    (I : BridgeInv Q H b) : AnchorInv Q H b.reg b.params := I.anchor


/-- Node provenance for a looked-up entry, with `AnchorInv` taken from `BridgeInv`. -/
theorem nodeProvenance_of_lookup_under_inv (Q : Params) (H : Prim) (b : BridgeM) (i : Nat) (e : Entry)
    (p : RegParams) (height gross net : Int) (dest nf : Word) (pi : BurnPI) (witnessVk : Word)
    (I : BridgeInv Q H b)
    (hre : b.reg i = some e) (hi0 : i ≠ 0) (hps : b.params i = some p) :
    Specie.Block.BridgeAccept.NodeProvenance b (acceptInputsOf e p height gross net dest nf pi witnessVk) i e :=
  nodeProvenance_of_lookup Q H b i e p height gross net dest nf pi witnessVk (anchorInv_of_bridgeInv Q H b I)
    hre hi0 hps

/-- A successful block run is a `BridgeStepM` and keeps the registry unique, given `BridgeInv`. -/
theorem runBridgeBlock_sound_under_inv (Q : Params) (E : EnvelopeParams) (H : Prim)
    (tws : List (Tx Sig × TxWitness)) (ws : List (Release × StepWitness))
    (rocc r2 : List (Nat × Entry)) (pocc p1 : List (Nat × RegParams))
    (nocc n2 : List (Nat × NLeaf)) (dg₀ : Word)
    (I : BridgeInv Q H ⟨regOf rocc, nullOf nocc, paramsOf pocc, dg₀⟩)
    (hnfk : ∀ p ∈ ws, p.2.nfk = nfKey Q H p.1.chain p.1.nf)
    (h : runBridgeBlock Q E tws ws rocc pocc nocc = some (r2, p1, n2)) :
    BridgeStepM Q H ⟨regOf rocc, nullOf nocc, paramsOf pocc, dg₀⟩
      (tws.map Prod.fst) (ws.map Prod.fst)
      ⟨regOf r2, nullOf n2, paramsOf p1,
        bridgeDigestM H (tws.map Prod.fst) (ws.map Prod.fst)⟩
    ∧ RegistryUnique (regOf r2) :=
  ⟨bridgeStepM_of_runBridgeBlock Q E H tws ws rocc r2 pocc p1 nocc n2 dg₀ hnfk h,
   runBridgeBlock_unique Q E H tws ws rocc r2 pocc p1 nocc n2 hnfk
     (registryUnique_of_bridgeInv Q H _ I) h⟩

end Specie.Block.BridgeChainLevel
