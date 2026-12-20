import Specie.Block.BridgeAccept
import Specie.Block.BridgeSequence
import Specie.Block.BridgeUnique
import Mathlib.Tactic

/-!
Executable release fold: a successful run yields a `ReleasesStep`.

The finite checkers decide a relation between two given states. This fold computes each next
registry and nullifier state and returns them, so success witnesses that those states exist.
States are shadowing association lists read with `find?`, so prepending `(i, e')` rewrites slot `i`
and nothing else, with no duplicate-key side condition.
Two phases follow `apply_releases`: eligibility (registered, pool active, per-chain aggregate fits)
is tested once against the registry entering the release phase, by `runBlockReleases`; the fold
tests each debit against the evolving state and does not re-test the activity threshold.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.BridgeExec

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel Specie.Block.BridgeFinite
open Specie.Block.BridgeAccept Specie.Block.BridgeUnique


/-- Prepending an entry shadows exactly its slot in the registry reading. -/
theorem regOf_cons (occ : List (Nat × Entry)) (i : Nat) (e : Entry) (k : Nat) :
    regOf ((i, e) :: occ) k = if k = i then some e else regOf occ k := by
  by_cases h : k = i
  · subst h; simp [regOf]
  · simp [regOf, h, Ne.symm h]

/-- Prepending a leaf shadows exactly its slot in the nullifier reading. -/
theorem nullOf_cons (occ : List (Nat × NLeaf)) (i : Nat) (l : NLeaf) (k : Nat) :
    nullOf ((i, l) :: occ) k = if k = i then some l else nullOf occ k := by
  by_cases h : k = i
  · subst h; simp [nullOf]
  · simp [nullOf, h, Ne.symm h]

/-- The computed debit equals the model's `updateBalance`. -/
theorem regOf_debit (occ : List (Nat × Entry)) (i : Nat) (e : Entry) (gross : Int)
    (hre : regOf occ i = some e) :
    regOf ((i, { e with balance := e.balance - gross }) :: occ)
      = updateBalance (regOf occ) i (· - gross) := by
  funext k
  rw [regOf_cons]
  by_cases hk : k = i
  · subst hk; simp [updateBalance, hre]
  · simp [updateBalance, hk]

/-- The two computed prepends equal the model's nullifier splice. -/
theorem nullOf_splice (occ : List (Nat × NLeaf)) (v : Word) (j low : Nat) (l : NLeaf) (hjl : j ≠ low) :
    nullOf ((j, ⟨v, l.nextIndex, l.nextValue⟩) :: (low, { l with nextIndex := j, nextValue := v }) :: occ)
      = fun k => if k = j then some ⟨v, l.nextIndex, l.nextValue⟩
          else if k = low then some { l with nextIndex := j, nextValue := v } else nullOf occ k := by
  funext k
  rw [nullOf_cons, nullOf_cons]


/-- What production chose and read for one release; read values are checked. -/
structure StepWitness where
  i : Nat
  j : Nat
  low : Nat
  nfk : Word
  e : Entry
  l : NLeaf

/-- Checks one release against the evolving state and computes the next lists. -/
def stepOne (Q : Params) (rocc : List (Nat × Entry)) (nocc : List (Nat × NLeaf))
    (chain : Word) (gross : Int) (wt : StepWitness) :
    Option (List (Nat × Entry) × List (Nat × NLeaf)) :=
  if debitStepB Q rocc nocc chain gross wt.nfk wt.i
     && optEntryEqB (regOf rocc wt.i) (some wt.e)
     && optNLeafEqB (nullOf nocc wt.low) (some wt.l)
     && nullFreshB nocc wt.j && nullLowLeafB nocc wt.nfk wt.low wt.l
     && decide (wt.j < 2 ^ 30) && decide (wt.j ≠ wt.low)
  then some ((wt.i, { wt.e with balance := wt.e.balance - gross }) :: rocc,
             (wt.j, ⟨wt.nfk, wt.l.nextIndex, wt.l.nextValue⟩)
               :: (wt.low, { wt.l with nextIndex := wt.j, nextValue := wt.nfk }) :: nocc)
  else none

/-- A successful `stepOne` is a `ReleaseApply`. -/
theorem releaseApply_of_stepOne (Q : Params) (H : Prim) (ps : Nat → Option RegParams) (dg : Word)
    (rocc rocc' : List (Nat × Entry)) (nocc nocc' : List (Nat × NLeaf)) (rl : Release) (wt : StepWitness)
    (hnfk : wt.nfk = nfKey Q H rl.chain rl.nf)
    (h : stepOne Q rocc nocc rl.chain rl.gross wt = some (rocc', nocc')) :
    ReleaseApply Q H ⟨regOf rocc, nullOf nocc, ps, dg⟩ rl ⟨regOf rocc', nullOf nocc', ps, dg⟩ := by
  simp only [stepOne] at h
  split at h
  case isFalse => simp at h
  case isTrue hchk =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hr, hn⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hdeb, hee⟩, hll⟩, hfresh⟩, hlowl⟩, hcap⟩, hjl⟩ := hchk
    have hre : regOf rocc wt.i = some wt.e := optEntryEqB_sound hee
    have hnl : nullOf nocc wt.low = some wt.l := optNLeafEqB_sound hll
    simp only [debitStepB, Bool.and_eq_true] at hdeb
    have hcid : wt.e.chainId = rl.chain := by
      obtain ⟨e₀, hre₀, hcid₀, _⟩ := indexOfB_sound hdeb.1.1
      rw [hre₀] at hre
      rw [Option.some_injective _ hre] at hcid₀
      exact hcid₀
    have hbal : rl.gross ≤ wt.e.balance := by
      have hb := hdeb.1.2; rw [hre] at hb; simpa using hb
    have habs : ∀ k x, nullOf nocc k = some x → x.v ≠ wt.nfk := nullAbsentB_sound hdeb.2
    refine ⟨⟨?_, wt.j, wt.low, wt.l, nullFreshB_sound hfresh, hcap, ?_, ?_⟩,
      ⟨wt.i, wt.e, hre, hcid, hbal, ?_⟩, rfl, rfl⟩
    · rw [← hnfk]; exact habs
    · rw [← hnfk]; exact nullLowLeafB_sound hlowl
    · rw [← hn, nullOf_splice nocc wt.nfk wt.j wt.low wt.l hjl, hnfk]
    · rw [← hr, regOf_debit rocc wt.i wt.e rl.gross hre]


/-- Runs the releases in order, threading the computed states. -/
def runReleases (Q : Params) : List (Release × StepWitness) → List (Nat × Entry) → List (Nat × NLeaf) →
    Option (List (Nat × Entry) × List (Nat × NLeaf))
  | [], rocc, nocc => some (rocc, nocc)
  | (rl, wt) :: rest, rocc, nocc =>
      match stepOne Q rocc nocc rl.chain rl.gross wt with
      | none => none
      | some (rocc', nocc') => runReleases Q rest rocc' nocc'

/-- A successful `runReleases` is a `ReleasesStep`. -/
theorem releasesStep_of_runReleases (Q : Params) (H : Prim) (ps : Nat → Option RegParams) (dg : Word) :
    ∀ (ws : List (Release × StepWitness)) (rocc rocc' : List (Nat × Entry))
      (nocc nocc' : List (Nat × NLeaf)),
      (∀ p ∈ ws, p.2.nfk = nfKey Q H p.1.chain p.1.nf) →
      runReleases Q ws rocc nocc = some (rocc', nocc') →
      ReleasesStep Q H ⟨regOf rocc, nullOf nocc, ps, dg⟩ (ws.map Prod.fst)
        ⟨regOf rocc', nullOf nocc', ps, dg⟩ := by
  intro ws
  induction ws with
  | nil =>
    intro rocc rocc' nocc nocc' _ h
    simp only [runReleases, Option.some.injEq, Prod.mk.injEq] at h
    simp only [List.map_nil, ReleasesStep]
    rw [h.1, h.2]
  | cons p rest ih =>
    intro rocc rocc' nocc nocc' hnfk h
    obtain ⟨rl, wt⟩ := p
    simp only [runReleases] at h
    split at h
    case h_1 => simp at h
    case h_2 r1 n1 hs =>
      refine ⟨⟨regOf r1, nullOf n1, ps, dg⟩, ?_, ?_⟩
      · exact releaseApply_of_stepOne Q H ps dg rocc r1 nocc n1 rl wt
          (hnfk (rl, wt) (List.mem_cons_self)) hs
      · exact ih r1 rocc' n1 nocc' (fun q hq => hnfk q (List.mem_cons_of_mem _ hq)) h


/-- A successful run preserves registry uniqueness. -/
theorem runReleases_unique (Q : Params) (H : Prim) (ps : Nat → Option RegParams) (dg : Word)
    (ws : List (Release × StepWitness)) (rocc rocc' : List (Nat × Entry))
    (nocc nocc' : List (Nat × NLeaf))
    (hnfk : ∀ p ∈ ws, p.2.nfk = nfKey Q H p.1.chain p.1.nf)
    (U : RegistryUnique (regOf rocc))
    (h : runReleases Q ws rocc nocc = some (rocc', nocc')) : RegistryUnique (regOf rocc') :=
  Specie.Block.BridgeSequence.releasesStep_unique Q H (ws.map Prod.fst) _ _
    (releasesStep_of_runReleases Q H ps dg ws rocc rocc' nocc nocc' hnfk h) U

/-- Each chain's final balance is its opening balance minus its filtered release sum. -/
theorem runReleases_balance (Q : Params) (H : Prim) (ps : Nat → Option RegParams) (dg : Word)
    (ws : List (Release × StepWitness)) (rocc rocc' : List (Nat × Entry))
    (nocc nocc' : List (Nat × NLeaf)) (i : Nat) (e : Entry)
    (hnfk : ∀ p ∈ ws, p.2.nfk = nfKey Q H p.1.chain p.1.nf)
    (U : RegistryUnique (regOf rocc)) (hre : regOf rocc i = some e)
    (h : runReleases Q ws rocc nocc = some (rocc', nocc')) :
    ∃ e', regOf rocc' i = some e' ∧ e'.chainId = e.chainId
      ∧ e'.balance = e.balance
          - (((ws.map Prod.fst).filter (fun r => r.chain = e.chainId)).map
              (fun r => r.gross)).sum :=
  Specie.Block.BridgeSequence.releasesStep_balance_filtered Q H i (ws.map Prod.fst) _ _ e U
    (releasesStep_of_runReleases Q H ps dg ws rocc rocc' nocc nocc' hnfk h) hre

/-- A successful run forces pairwise distinct nullifier keys. -/
theorem runReleases_rejects_replay (Q : Params) (H : Prim) (ps : Nat → Option RegParams) (dg : Word)
    (ws : List (Release × StepWitness)) (rocc rocc' : List (Nat × Entry))
    (nocc nocc' : List (Nat × NLeaf))
    (hnfk : ∀ p ∈ ws, p.2.nfk = nfKey Q H p.1.chain p.1.nf)
    (h : runReleases Q ws rocc nocc = some (rocc', nocc')) :
    ((ws.map Prod.fst).map (fun r => nfKey Q H r.chain r.nf)).Pairwise (· ≠ ·) :=
  Specie.Block.BridgeSequence.releasesStep_keys_pairwise Q H (ws.map Prod.fst) _ _
    (releasesStep_of_runReleases Q H ps dg ws rocc rocc' nocc nocc' hnfk h)


/-- Per-chain aggregate eligibility of all releases against the entering registry. -/
def aggregateEligibleB (Q : Params) (rocc : List (Nat × Entry)) (ws : List (Release × StepWitness)) : Bool :=
  ws.all (fun p => coverOneB rocc Q (ws.map Prod.fst) p.1 p.2.i)

/-- Aggregate eligibility implies `ReleaseCover`. -/
theorem releaseCover_of_aggregateEligibleB (Q : Params) (rocc : List (Nat × Entry))
    (ws : List (Release × StepWitness)) (h : aggregateEligibleB Q rocc ws = true) :
    ReleaseCover Q (regOf rocc) (ws.map Prod.fst) := by
  intro rl hmem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
  exact coverOneB_sound rocc Q (ws.map Prod.fst) p.1 p.2.i ((List.all_eq_true.mp h) p hp)

/-- The whole release phase: eligibility once, then the fold. -/
def runBlockReleases (Q : Params) (ws : List (Release × StepWitness))
    (rocc : List (Nat × Entry)) (nocc : List (Nat × NLeaf)) :
    Option (List (Nat × Entry) × List (Nat × NLeaf)) :=
  if aggregateEligibleB Q rocc ws then runReleases Q ws rocc nocc else none

/-- A successful release phase supplies both `ReleaseCover` and `ReleasesStep`. -/
theorem runBlockReleases_sound (Q : Params) (H : Prim) (ps : Nat → Option RegParams) (dg : Word)
    (ws : List (Release × StepWitness)) (rocc rocc' : List (Nat × Entry))
    (nocc nocc' : List (Nat × NLeaf))
    (hnfk : ∀ p ∈ ws, p.2.nfk = nfKey Q H p.1.chain p.1.nf)
    (h : runBlockReleases Q ws rocc nocc = some (rocc', nocc')) :
    ReleaseCover Q (regOf rocc) (ws.map Prod.fst)
      ∧ ReleasesStep Q H ⟨regOf rocc, nullOf nocc, ps, dg⟩ (ws.map Prod.fst)
          ⟨regOf rocc', nullOf nocc', ps, dg⟩ := by
  simp only [runBlockReleases] at h
  split at h
  case isFalse => simp at h
  case isTrue hel =>
    exact ⟨releaseCover_of_aggregateEligibleB Q rocc ws hel,
      releasesStep_of_runReleases Q H ps dg ws rocc rocc' nocc nocc' hnfk h⟩

end Specie.Block.BridgeExec
