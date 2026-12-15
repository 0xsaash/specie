import Specie.Machines.BridgeModel
import Mathlib.Tactic

/-!
Registry uniqueness: at most one registry slot per chain id, and why the release cover needs it.

`ReleaseCover` says SOME slot covers a chain's gross release sum, and the debit picks SOME slot with
the same chain id. Those two existentials are independent, so without uniqueness the cover could
bound a slot that is never debited. `cover_entry_is_debit_entry` identifies the two entries.

For a registry grown from genesis, `RegistryUnique` is derived here: genesis has one occupied slot,
a balance update leaves keys alone, and a register splice preserves it because the register step
requires the chain id to be absent before insertion. For an arbitrary incoming state it is not
derivable, so theorems over such a state take `RegistryUnique` as a hypothesis.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.BridgeUnique

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel

/-- No two occupied registry slots share a chain id (stated as index equality). -/
def RegistryUnique (r : RegistryM) : Prop :=
  ∀ i j e f, r i = some e → r j = some f → e.chainId = f.chainId → i = j


/-- Uniqueness survives any rewrite that keeps each occupied slot's chain id. -/
theorem registryUnique_of_keys_preserved {r r' : RegistryM} (U : RegistryUnique r)
    (h : ∀ k x, r' k = some x → ∃ y, r k = some y ∧ y.chainId = x.chainId) : RegistryUnique r' := by
  intro a b e f hae hbf hcid
  obtain ⟨y, hy, hye⟩ := h a e hae
  obtain ⟨z, hz, hzf⟩ := h b f hbf
  exact U a b y z hy hz (by rw [hye, hzf, hcid])

/-- The genesis registry has a single occupied slot, so it is unique. -/
theorem registryUnique_genesis : RegistryUnique genesisReg := by
  intro i j e f hi hj _
  simp only [genesisReg] at hi hj
  by_cases hi0 : i = 0
  · by_cases hj0 : j = 0
    · rw [hi0, hj0]
    · rw [if_neg hj0] at hj; exact absurd hj (by simp)
  · rw [if_neg hi0] at hi; exact absurd hi (by simp)

/-- A balance update changes a payload, never a key, so uniqueness is preserved. -/
theorem registryUnique_updateBalance (r : RegistryM) (U : RegistryUnique r) (i : Nat) (g : Int → Int) :
    RegistryUnique (updateBalance r i g) := by
  refine registryUnique_of_keys_preserved U (fun k x hx => ?_)
  simp only [updateBalance] at hx
  by_cases hki : k = i
  · rw [hki, if_pos rfl] at hx
    cases hr : r i with
    | none => rw [hr] at hx; simp at hx
    | some y =>
      rw [hr] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      exact ⟨y, by rw [hki]; exact hr, by subst hx; rfl⟩
  · rw [if_neg hki] at hx; exact ⟨x, hx, rfl⟩

/-- A register splice preserves uniqueness because the chain id must be absent beforehand. -/
theorem registryUnique_register (r r' : RegistryM) (cid anchor : Word)
    (U : RegistryUnique r) (S : RegisterStep r cid anchor r') : RegistryUnique r' := by
  obtain ⟨hnr, j, low, e, hfresh, hcap, hlow, hr'⟩ := S
  intro a b u v hau hbv hcid
  have key : ∀ k x, r' k = some x →
      (k = j ∧ x.chainId = cid) ∨ (∃ y, r k = some y ∧ y.chainId = x.chainId) := by
    intro k x hx
    simp only [hr'] at hx
    by_cases hkj : k = j
    · subst hkj
      rw [if_pos rfl] at hx
      simp only [Option.some.injEq] at hx
      exact Or.inl ⟨rfl, by rw [← hx]⟩
    · rw [if_neg hkj] at hx
      by_cases hkl : k = low
      · subst hkl
        rw [if_pos rfl] at hx
        simp only [Option.some.injEq] at hx
        exact Or.inr ⟨e, hlow.1, by rw [← hx]⟩
      · rw [if_neg hkl] at hx; exact Or.inr ⟨x, hx, rfl⟩
  rcases key a u hau with ⟨haj, hu⟩ | ⟨y, hry, hy⟩
  · rcases key b v hbv with ⟨hbj, -⟩ | ⟨z, hrz, hz⟩
    · rw [haj, hbj]
    ·
      exact absurd ⟨b, z, hrz, by rw [hz, ← hcid, hu]⟩ hnr
  · rcases key b v hbv with ⟨hbj, hv⟩ | ⟨z, hrz, hz⟩
    · exact absurd ⟨a, y, hry, by rw [hy, hcid, hv]⟩ hnr
    · exact U a b y z hry hrz (by rw [hy, hz, hcid])

/-- The params-carrying register splice used by `TxStep` also preserves uniqueness. -/
theorem registryUnique_registerP (r r' : RegistryM) (ps ps' : Nat → Option RegParams) (cid : Word)
    (p : RegParams) (U : RegistryUnique r) (S : RegisterStepP r ps cid p r' ps') : RegistryUnique r' := by
  obtain ⟨hnr, j, low, e, hfresh, hcap, hlow, hr', -⟩ := S
  exact registryUnique_register r r' cid p.anchorGenesis U ⟨hnr, j, low, e, hfresh, hcap, hlow, hr'⟩

/-- Uniqueness survives one transaction of any kind. -/
theorem registryUnique_txStep {Sig : Type} (r r' : RegistryM) (ps ps' : Nat → Option RegParams)
    (tx : Tx Sig) (U : RegistryUnique r) (S : TxStep r ps tx r' ps') : RegistryUnique r' := by
  unfold TxStep at S
  match hk : tx.kind, S with
  | .spend, S => rw [S.1]; exact U
  | .lock a o m, S =>
    obtain ⟨⟨i, -, hupd⟩, -⟩ := S
    rw [hupd]; exact registryUnique_updateBalance r U i _
  | .register cid p, S => exact registryUnique_registerP r r' ps ps' cid p U S

/-- Uniqueness is inductive over a block's transactions, so genesis-grown registries have it. -/
theorem registryUnique_txsStep {Sig : Type} : ∀ (txs : List (Tx Sig)) (r r' : RegistryM)
    (ps ps' : Nat → Option RegParams), RegistryUnique r → TxsStep r ps txs r' ps' → RegistryUnique r'
  | [], r, r', ps, ps', U, S => by rw [S.1]; exact U
  | tx :: rest, r, r', ps, ps', U, S => by
    obtain ⟨r1, ps1, h1, hrest⟩ := S
    exact registryUnique_txsStep rest r1 r' ps1 ps' (registryUnique_txStep r r1 ps ps1 tx U h1) hrest


/-- Any slot holding a release's chain id carries the aggregate cover bound. -/
theorem cover_entry_is_debit_entry (Q : Params) (r : RegistryM) (rels : List Release) (rl : Release)
    (U : RegistryUnique r) (hmem : rl ∈ rels) (C : ReleaseCover Q r rels)
    (i : Nat) (e : Entry) (hre : r i = some e) (hcid : e.chainId = rl.chain) :
    ((rels.filter (fun x => x.chain = rl.chain)).map (fun x => x.gross)).sum ≤ e.balance := by
  obtain ⟨i₀, e₀, hre₀, hcid₀, hsum⟩ := C rl hmem
  have : i₀ = i := U i₀ i e₀ e hre₀ hre (by rw [hcid₀, hcid])
  subst this
  have : e₀ = e := by rw [hre₀] at hre; exact Option.some_injective _ hre
  subst this
  exact hsum

/-- One release's net plus fee is bounded by the balance of the debited entry. -/
theorem single_cover_on_debit_entry (Q : Params) (r : RegistryM) (rels : List Release) (rl : Release)
    (U : RegistryUnique r) (hmem : rl ∈ rels) (hnn : ∀ x ∈ rels, 0 ≤ x.gross)
    (C : ReleaseCover Q r rels) (i : Nat) (e : Entry) (hre : r i = some e) (hcid : e.chainId = rl.chain) :
    rl.gross ≤ e.balance := by
  have hsum := cover_entry_is_debit_entry Q r rels rl U hmem C i e hre hcid
  refine le_trans ?_ hsum
  refine List.single_le_sum (fun y hy => ?_) _ ?_
  · obtain ⟨x, hxf, rfl⟩ := List.mem_map.mp hy
    exact hnn x (List.mem_of_mem_filter hxf)
  · exact List.mem_map.mpr ⟨rl, List.mem_filter.mpr ⟨hmem, by simp⟩, rfl⟩

end Specie.Block.BridgeUnique
