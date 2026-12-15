import Specie.Block.BridgeRegExec
import Mathlib.Tactic

/-!
Executable bridge block: a successful run of the three phases yields a `BridgeStepM` step.

`BridgeStepM` is the transactions' registry effects in block order, then `ReleaseCover` against the
registry they leave, then the release fold from a state carrying this block's bridge digest. This
module composes `registerOne`, the lock credit, `aggregateEligibleB` and `runReleases` into one run
that computes the after-state, and proves that a successful run satisfies `BridgeStepM`.
The result holds for any transaction list; it matches the circuit only at K = 1 (at most one
bridge op per block), where the spec's trailing release phase and the circuit's tx order agree.
Scope: model level; these are Lean functions, not the Rust implementation.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.BridgeBlockExec

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel Specie.Block.BridgeFinite
open Specie.Block.BridgeExec Specie.Block.BridgeRegExec Specie.Block.BridgeEnvelope Specie.Block.BridgeUnique

variable {Sig : Type}

/-- Prepending a balance-rewritten entry equals `updateBalance` with any update function. -/
theorem regOf_update (occ : List (Nat × Entry)) (i : Nat) (e : Entry) (g : Int → Int)
    (hre : regOf occ i = some e) :
    regOf ((i, { e with balance := g e.balance }) :: occ) = updateBalance (regOf occ) i g := by
  funext k
  rw [regOf_cons]
  by_cases hk : k = i
  · subst hk; simp [updateBalance, hre]
  · simp [updateBalance, hk]

/-- What production chose and read for one transaction's registry effect. -/
structure TxWitness where
  i : Nat
  j : Nat
  low : Nat
  e : Entry
  fee : Int

/-- Computes one transaction's registry and parameter-map effect, or `none` on refusal. -/
def txStepExec (Q : Params) (E : EnvelopeParams) (rocc : List (Nat × Entry))
    (pocc : List (Nat × RegParams)) (tx : Tx Sig) (wt : TxWitness) :
    Option (List (Nat × Entry) × List (Nat × RegParams)) :=
  match tx.kind with
  | .spend => some (rocc, pocc)
  | .lock a o _ =>
      if indexOfB rocc o.chainId wt.i && optEntryEqB (regOf rocc wt.i) (some wt.e)
      then some ((wt.i, { wt.e with balance := wt.e.balance + a }) :: rocc, pocc)
      else none
  | .register cid p => registerOne Q E rocc pocc cid p wt.fee wt.j wt.low wt.e

/-- A successful `txStepExec` is a `TxStep` between the corresponding states. -/
theorem txStep_of_txStepExec (Q : Params) (E : EnvelopeParams)
    (rocc rocc' : List (Nat × Entry)) (pocc pocc' : List (Nat × RegParams))
    (tx : Tx Sig) (wt : TxWitness)
    (h : txStepExec Q E rocc pocc tx wt = some (rocc', pocc')) :
    TxStep (regOf rocc) (paramsOf pocc) tx (regOf rocc') (paramsOf pocc') := by
  unfold TxStep
  simp only [txStepExec] at h
  cases hk : tx.kind with
  | spend =>
    simp only [hk] at h ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
    exact ⟨rfl, rfl⟩
  | lock a o mc =>
    simp only [hk] at h ⊢
    split at h
    case isFalse => simp at h
    case isTrue hchk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, hp⟩ := h
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hidx, hee⟩ := hchk
      have hre : regOf rocc wt.i = some wt.e := optEntryEqB_sound hee
      refine ⟨⟨wt.i, indexOfB_sound hidx, ?_⟩, by rw [← hp]⟩
      rw [← hr]
      exact regOf_update rocc wt.i wt.e (· + a) hre
  | register cid p =>
    simp only [hk] at h ⊢
    exact registerStepP_of_registerOne Q E rocc rocc' pocc pocc' cid p wt.fee wt.j wt.low wt.e h

/-- Runs the transaction phase in block order, threading the computed states. -/
def runTxs (Q : Params) (E : EnvelopeParams) : List (Tx Sig × TxWitness) → List (Nat × Entry) →
    List (Nat × RegParams) → Option (List (Nat × Entry) × List (Nat × RegParams))
  | [], rocc, pocc => some (rocc, pocc)
  | (tx, wt) :: rest, rocc, pocc =>
      match txStepExec Q E rocc pocc tx wt with
      | none => none
      | some (r1, p1) => runTxs Q E rest r1 p1

/-- A successful `runTxs` is a `TxsStep` over the transactions. -/
theorem txsStep_of_runTxs (Q : Params) (E : EnvelopeParams) :
    ∀ (tws : List (Tx Sig × TxWitness)) (rocc rocc' : List (Nat × Entry))
      (pocc pocc' : List (Nat × RegParams)),
      runTxs Q E tws rocc pocc = some (rocc', pocc') →
      TxsStep (regOf rocc) (paramsOf pocc) (tws.map Prod.fst) (regOf rocc') (paramsOf pocc') := by
  intro tws
  induction tws with
  | nil =>
    intro rocc rocc' pocc pocc' h
    simp only [runTxs, Option.some.injEq, Prod.mk.injEq] at h
    simp only [List.map_nil, TxsStep]
    rw [h.1, h.2]
    exact ⟨rfl, rfl⟩
  | cons q rest ih =>
    intro rocc rocc' pocc pocc' h
    obtain ⟨tx, wt⟩ := q
    simp only [runTxs] at h
    split at h
    case h_1 => simp at h
    case h_2 r1 p1 hs =>
      exact ⟨regOf r1, paramsOf p1, txStep_of_txStepExec Q E rocc r1 pocc p1 tx wt hs,
        ih r1 rocc' p1 pocc' h⟩


/-- Runs transactions, the aggregate cover check and the release fold; returns the after-state. -/
def runBridgeBlock (Q : Params) (E : EnvelopeParams) (tws : List (Tx Sig × TxWitness))
    (ws : List (Release × StepWitness)) (rocc : List (Nat × Entry)) (pocc : List (Nat × RegParams))
    (nocc : List (Nat × NLeaf)) :
    Option (List (Nat × Entry) × List (Nat × RegParams) × List (Nat × NLeaf)) :=
  match runTxs Q E tws rocc pocc with
  | none => none
  | some (r1, p1) =>
      match runBlockReleases Q ws r1 nocc with
      | none => none
      | some (r2, n2) => some (r2, p1, n2)

/-- A successful block run is a `BridgeStepM` carrying this block's digest. -/
theorem bridgeStepM_of_runBridgeBlock (Q : Params) (E : EnvelopeParams) (H : Prim)
    (tws : List (Tx Sig × TxWitness)) (ws : List (Release × StepWitness))
    (rocc r2 : List (Nat × Entry)) (pocc p1 : List (Nat × RegParams))
    (nocc n2 : List (Nat × NLeaf)) (dg₀ : Word)
    (hnfk : ∀ p ∈ ws, p.2.nfk = nfKey Q H p.1.chain p.1.nf)
    (h : runBridgeBlock Q E tws ws rocc pocc nocc = some (r2, p1, n2)) :
    BridgeStepM Q H ⟨regOf rocc, nullOf nocc, paramsOf pocc, dg₀⟩
      (tws.map Prod.fst) (ws.map Prod.fst)
      ⟨regOf r2, nullOf n2, paramsOf p1,
        bridgeDigestM H (tws.map Prod.fst) (ws.map Prod.fst)⟩ := by
  simp only [runBridgeBlock] at h
  cases hT : runTxs Q E tws rocc pocc with
  | none => simp only [hT] at h; simp at h
  | some rp =>
    obtain ⟨r1, q1⟩ := rp
    simp only [hT] at h
    cases hR : runBlockReleases Q ws r1 nocc with
    | none => simp only [hR] at h; simp at h
    | some rn =>
      obtain ⟨ra, na⟩ := rn
      simp only [hR] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hr2, hp1, hn2⟩ := h
      subst hr2; subst hp1; subst hn2
      obtain ⟨hcov, hrs⟩ := runBlockReleases_sound Q H (paramsOf q1)
        (bridgeDigestM H (tws.map Prod.fst) (ws.map Prod.fst)) ws r1 ra nocc na hnfk hR
      exact ⟨regOf r1, paramsOf q1, txsStep_of_runTxs Q E tws rocc r1 pocc q1 hT, hcov, hrs⟩

/-- A successful block run preserves registry uniqueness. -/
theorem runBridgeBlock_unique (Q : Params) (E : EnvelopeParams) (H : Prim)
    (tws : List (Tx Sig × TxWitness)) (ws : List (Release × StepWitness))
    (rocc r2 : List (Nat × Entry)) (pocc p1 : List (Nat × RegParams))
    (nocc n2 : List (Nat × NLeaf))
    (hnfk : ∀ p ∈ ws, p.2.nfk = nfKey Q H p.1.chain p.1.nf)
    (U : RegistryUnique (regOf rocc))
    (h : runBridgeBlock Q E tws ws rocc pocc nocc = some (r2, p1, n2)) :
    RegistryUnique (regOf r2) := by
  have S := bridgeStepM_of_runBridgeBlock Q E H tws ws rocc r2 pocc p1 nocc n2 ZERO hnfk h
  obtain ⟨r1, ps1, htxs, -, hrel⟩ := S
  exact Specie.Block.BridgeSequence.releasesStep_unique Q H (ws.map Prod.fst) _ _ hrel
    (registryUnique_txsStep (tws.map Prod.fst) (regOf rocc) r1 (paramsOf pocc) ps1 U htxs)

end Specie.Block.BridgeBlockExec
