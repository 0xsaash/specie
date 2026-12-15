import Specie.Block.BridgeExec
import Specie.Block.BridgeEnvelope
import Mathlib.Tactic

/-!
The executable bridge registration step and its link to the registry's parameter map.
A release only carries the parameter map; how an entry came to hold its parameters is fixed at
registration. This module computes one registration (`registerOne`) and proves it is a
`RegisterStepP` and a `RegisterAcceptedM`, and that registry uniqueness survives it.
It proves `AnchorInv` (every occupied non-sentinel slot stores parameters whose digest is its key
and whose genesis anchor is its anchor) at genesis and through registration, balance update and
the release fold. `AnchorInv` alone does not give `NodeProvenance`: that would need the chain-id
hash to be injective. Two routes are given instead: inputs built by authenticated lookup from the
stored record (provenance by construction), and supplied inputs (provenance or a concrete
`ChainIdFoldCollision`). These are single-step lemmas on the model, not a chain-level result.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.BridgeRegExec

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel Specie.Block.BridgeFinite
open Specie.Block.BridgeEnvelope Specie.Block.BridgeUnique Specie.Block.BridgeExec

/-- The parameter map as a shadowing association list, the representation the registry uses. -/
def paramsOf (occ : List (Nat × RegParams)) : Nat → Option RegParams :=
  fun k => (occ.find? (fun p => decide (p.1 = k))).map Prod.snd

theorem paramsOf_cons (occ : List (Nat × RegParams)) (i : Nat) (p : RegParams) (k : Nat) :
    paramsOf ((i, p) :: occ) k = if k = i then some p else paramsOf occ k := by
  by_cases h : k = i
  · subst h; simp [paramsOf]
  · simp [paramsOf, h, Ne.symm h]

theorem paramsOf_extend (occ : List (Nat × RegParams)) (j : Nat) (p : RegParams) :
    paramsOf ((j, p) :: occ) = fun k => if k = j then some p else paramsOf occ k := by
  funext k; exact paramsOf_cons occ j p k

/-- The computed two-leaf splice (new entry, repointed low leaf) is `RegisterStepP`'s registry. -/
theorem regOf_register (occ : List (Nat × Entry)) (cid anchor : Word) (j low : Nat) (e : Entry)
    (hjl : j ≠ low) :
    regOf ((j, ⟨cid, anchor, 0, 0, e.nextIndex, e.nextValue⟩)
            :: (low, { e with nextIndex := j, nextValue := cid }) :: occ)
      = fun k => if k = j then some ⟨cid, anchor, 0, 0, e.nextIndex, e.nextValue⟩
          else if k = low then some { e with nextIndex := j, nextValue := cid } else regOf occ k := by
  funext k
  rw [regOf_cons, regOf_cons]


/-- Check and compute one registration; `none` is a refusal. -/
def registerOne (Q : Params) (E : EnvelopeParams) (rocc : List (Nat × Entry))
    (pocc : List (Nat × RegParams)) (cid : Word) (p : RegParams) (feeBurned : Int) (j low : Nat)
    (e : Entry) : Option (List (Nat × Entry) × List (Nat × RegParams)) :=
  if notRegisteredB rocc cid && freshIndexB rocc j && decide (j < 2 ^ 30)
     && lowLeafB rocc cid low e && decide (j ≠ low)
     && EnvelopeOkB E p && decide (Q.REGISTRATION_FEE ≤ feeBurned)
  then some ((j, ⟨cid, p.anchorGenesis, 0, 0, e.nextIndex, e.nextValue⟩)
               :: (low, { e with nextIndex := j, nextValue := cid }) :: rocc,
             (j, p) :: pocc)
  else none

/-- A successful registration is a `RegisterStepP`, including the parameter-map update. -/
theorem registerStepP_of_registerOne (Q : Params) (E : EnvelopeParams)
    (rocc rocc' : List (Nat × Entry)) (pocc pocc' : List (Nat × RegParams))
    (cid : Word) (p : RegParams) (feeBurned : Int) (j low : Nat) (e : Entry)
    (h : registerOne Q E rocc pocc cid p feeBurned j low e = some (rocc', pocc')) :
    RegisterStepP (regOf rocc) (paramsOf pocc) cid p (regOf rocc') (paramsOf pocc') := by
  simp only [registerOne] at h
  split at h
  case isFalse => simp at h
  case isTrue hchk =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hr, hp⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hnr, hfr⟩, hcap⟩, hll⟩, hjl⟩, henv⟩, hfee⟩ := hchk
    refine ⟨notRegisteredB_sound hnr, j, low, e, freshIndexB_sound hfr, hcap,
      lowLeafB_sound hll, ?_, ?_⟩
    · rw [← hr, regOf_register rocc cid p.anchorGenesis j low e hjl]
    · rw [← hp, paramsOf_extend pocc j p]

/-- A successful registration satisfies `RegisterAcceptedM`: envelope rule, duplicate check and fee. -/
theorem registerAccepted_of_registerOne (Q : Params) (E : EnvelopeParams) (H : Prim)
    (rocc rocc' : List (Nat × Entry)) (pocc pocc' : List (Nat × RegParams))
    (cid : Word) (p : RegParams) (feeBurned : Int) (j low : Nat) (e : Entry)
    (hcid : cid = chainIdFold Q H p)
    (h : registerOne Q E rocc pocc cid p feeBurned j low e = some (rocc', pocc')) :
    RegisterAcceptedM Q E H (regOf rocc) cid p feeBurned := by
  simp only [registerOne] at h
  split at h
  case isFalse => simp at h
  case isTrue hchk =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hnr, -⟩, -⟩, -⟩, -⟩, henv⟩, hfee⟩ := hchk
    exact ⟨hcid, envelopeOkB_iff.mp henv, notRegisteredB_sound hnr, hfee⟩

/-- Registry uniqueness survives a registration. -/
theorem registerOne_unique (Q : Params) (E : EnvelopeParams)
    (rocc rocc' : List (Nat × Entry)) (pocc pocc' : List (Nat × RegParams))
    (cid : Word) (p : RegParams) (feeBurned : Int) (j low : Nat) (e : Entry)
    (U : RegistryUnique (regOf rocc))
    (h : registerOne Q E rocc pocc cid p feeBurned j low e = some (rocc', pocc')) :
    RegistryUnique (regOf rocc') :=
  registryUnique_registerP (regOf rocc) (regOf rocc') (paramsOf pocc) (paramsOf pocc') cid p U
    (registerStepP_of_registerOne Q E rocc rocc' pocc pocc' cid p feeBurned j low e h)


/-- At genesis `AnchorInv` holds vacuously: the only occupied slot is the sentinel. -/
theorem anchorInv_genesis (Q : Params) (H : Prim) (ps : Nat → Option RegParams) :
    AnchorInv Q H genesisReg ps := by
  intro i e hi hi0
  simp only [genesisReg, if_neg hi0] at hi
  exact absurd hi (by simp)

/-- A registration preserves `AnchorInv`: the new slot stores the parameters registered with it. -/
theorem anchorInv_registerOne (Q : Params) (E : EnvelopeParams) (H : Prim)
    (rocc rocc' : List (Nat × Entry)) (pocc pocc' : List (Nat × RegParams))
    (cid : Word) (p : RegParams) (feeBurned : Int) (j low : Nat) (e : Entry)
    (hcid : cid = chainIdFold Q H p) (hlow0 : low ≠ j)
    (A : AnchorInv Q H (regOf rocc) (paramsOf pocc))
    (h : registerOne Q E rocc pocc cid p feeBurned j low e = some (rocc', pocc')) :
    AnchorInv Q H (regOf rocc') (paramsOf pocc') := by
  simp only [registerOne] at h
  split at h
  case isFalse => simp at h
  case isTrue hchk =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hr, hp⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨-, hfr⟩, -⟩, hll⟩, hjl⟩, -⟩, -⟩ := hchk
    have hlowe : regOf rocc low = some e := (lowLeafB_sound hll).1
    intro i x hx hi0
    rw [← hr, regOf_cons, regOf_cons] at hx
    rw [← hp, paramsOf_cons]
    by_cases hij : i = j
    ·
      rw [if_pos hij] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      exact ⟨p, by rw [if_pos hij], by rw [← hcid], rfl⟩
    · rw [if_neg hij] at hx
      by_cases hil : i = low
      ·
        rw [if_pos hil] at hx
        simp only [Option.some.injEq] at hx
        subst hx
        obtain ⟨p₀, hps, hdig, hanc⟩ := A low e hlowe (by rw [← hil]; exact hi0)
        refine ⟨p₀, ?_, hdig, hanc⟩
        rw [if_neg hij, hil]; exact hps
      · rw [if_neg hil] at hx
        obtain ⟨p₀, hps, hdig, hanc⟩ := A i x hx hi0
        exact ⟨p₀, by rw [if_neg hij]; exact hps, hdig, hanc⟩

/-- A balance update preserves `AnchorInv`: keys, anchors and the map are untouched. -/
theorem anchorInv_updateBalance (Q : Params) (H : Prim) (r : RegistryM) (ps : Nat → Option RegParams)
    (A : AnchorInv Q H r ps) (i : Nat) (g : Int → Int) : AnchorInv Q H (updateBalance r i g) ps := by
  intro k x hx hk0
  simp only [updateBalance] at hx
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl] at hx
    cases hr : r k with
    | none => rw [hr] at hx; simp at hx
    | some y =>
      rw [hr] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      obtain ⟨p₀, hps, hdig, hanc⟩ := A k y hr hk0
      exact ⟨p₀, hps, by rw [← hx]; exact hdig, by rw [← hx]; exact hanc⟩
  · rw [if_neg hki] at hx; exact A k x hx hk0

/-- Parameters stored at a slot satisfy that slot's digest and anchor relations; no hash argument. -/
theorem anchorInv_at (Q : Params) (H : Prim) (r : RegistryM) (ps : Nat → Option RegParams)
    (A : AnchorInv Q H r ps) (i : Nat) (e : Entry) (p : RegParams)
    (hre : r i = some e) (hi0 : i ≠ 0) (hps : ps i = some p) :
    chainIdFold Q H p = e.chainId ∧ e.anchor = p.anchorGenesis := by
  obtain ⟨p₀, hps₀, hdig, hanc⟩ := A i e hre hi0
  rw [hps] at hps₀
  have hpp : p = p₀ := Option.some_injective _ hps₀
  subst hpp
  exact ⟨hdig, hanc⟩

/-- The release fold preserves `AnchorInv`, since every step is a balance update. -/
theorem anchorInv_releasesStep (Q : Params) (H : Prim) : ∀ (rels : List Release) (b b' : BridgeM),
    ReleasesStep Q H b rels b' → AnchorInv Q H b.reg b.params → AnchorInv Q H b'.reg b'.params := by
  intro rels
  induction rels with
  | nil => intro b b' S A; rw [show b' = b from S]; exact A
  | cons rl rest ih =>
    intro b b' S A
    obtain ⟨b1, RA, hrest⟩ := S
    obtain ⟨-, ⟨i₀, e₀, -, -, -, hupd⟩, hpar, -⟩ := RA
    refine ih b1 b' hrest ?_
    rw [hupd, hpar]
    exact anchorInv_updateBalance Q H b.reg b.params A i₀ _


def acceptInputsOf (e : Entry) (p : RegParams) (height gross net : Int) (dest nf : Word) (pi : BurnPI)
    (witnessVk : Word) : Specie.Block.BridgeAccept.AcceptInputs :=
  { chain := e.chainId, height := height, gross := gross, net := net, dest := dest, nf := nf, params := p, pi := pi,
    witnessVkCommit := witnessVk,
    regVkCommit := p.releaseVkCommit, regBurnContract := p.burnContract, regAnchor := p.anchorGenesis }

/-- Acceptance inputs built from the stored record satisfy `NodeProvenance` by construction. -/
theorem nodeProvenance_of_lookup (Q : Params) (H : Prim) (b : BridgeM) (i : Nat) (e : Entry)
    (p : RegParams) (height gross net : Int) (dest nf : Word) (pi : BurnPI) (witnessVk : Word)
    (A : AnchorInv Q H b.reg b.params)
    (hre : b.reg i = some e) (hi0 : i ≠ 0) (hps : b.params i = some p) :
    Specie.Block.BridgeAccept.NodeProvenance b (acceptInputsOf e p height gross net dest nf pi witnessVk) i e :=
  { params_at_slot := hps, slot_nonzero := hi0,
    anchor_is_entry := (anchorInv_at Q H b.reg b.params A i e p hre hi0 hps).2 }

/-- Supplied acceptance inputs satisfy `NodeProvenance` or exhibit a concrete chain-id collision. -/
theorem nodeProvenance_or_chainIdFoldCollision (Q : Params) (H : Prim) (b : BridgeM)
    (a : Specie.Block.BridgeAccept.AcceptInputs) (i : Nat) (e : Entry)
    (A : AnchorInv Q H b.reg b.params)
    (hre : b.reg i = some e) (hi0 : i ≠ 0)
    (hfold : chainIdFold Q H a.params = a.chain) (hcid : e.chainId = a.chain)
    (hanc : a.params.anchorGenesis = a.regAnchor) :
    Specie.Block.BridgeAccept.NodeProvenance b a i e ∨ ∃ p₀, ChainIdFoldCollision Q H p₀ a.params := by
  obtain ⟨p₀, hps₀, hdig, hancE⟩ := A i e hre hi0
  by_cases hpp : p₀ = a.params
  · subst hpp
    exact Or.inl { params_at_slot := hps₀, slot_nonzero := hi0,
                   anchor_is_entry := by rw [hancE, hanc] }
  · exact Or.inr ⟨p₀, by rw [hdig, hcid, ← hfold], hpp⟩

end Specie.Block.BridgeRegExec
