import Specie.Machines.BridgeModel
import Specie.Block.PCollision
import Specie.Block.BridgeUnique
import Specie.Block.ReleaseOpWord
import Mathlib.Tactic

/-!
Sequencing of several bridge releases in one block.

`BridgeModel.ReleasesStep` folds `ReleaseApply` over a list of releases. Two facts about the fold
are invisible in the single-step relation:
  * Replay rejection: nullifier keys persist (a splice only adds), so a list holding two releases
    with the same chain-and-nullifier key admits no `ReleasesStep` (`releasesStep_no_replay`).
  * Sequencing needs the aggregate cover: the per-chain sum is checked once, then debits apply one
    at a time against a shrinking balance, so a per-release bound alone is not enough
    (`sequential_debits_covered`).
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.BridgeSequence

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel Specie.Block.BlockComposition


/-- A key is present in a nullifier set when some leaf holds it. -/
def HasKey (n : NullifierM) (v : Word) : Prop := ∃ k l, n k = some l ∧ l.v = v

/-- The inserted key is present in the set after the splice. -/
theorem nullInsert_has (n n' : NullifierM) (v : Word) (I : NullInsert n v n') : HasKey n' v := by
  obtain ⟨-, j, low, l, hfresh, hcap, hlow, hn'⟩ := I
  refine ⟨j, ⟨v, l.nextIndex, l.nextValue⟩, ?_, rfl⟩
  simp only [hn', if_pos rfl]

/-- A splice only adds: every key present before is present after. -/
theorem nullInsert_mono (n n' : NullifierM) (v : Word) (I : NullInsert n v n') {u : Word}
    (h : HasKey n u) : HasKey n' u := by
  obtain ⟨-, j, low, l, hfresh, hcap, hlow, hn'⟩ := I
  obtain ⟨k, x, hk, hx⟩ := h
  have hlj : low ≠ j := by
    intro hc
    have hnj : n j = some l := by rw [← hc]; exact hlow.1
    rw [hfresh.1] at hnj; cases hnj
  by_cases hkj : k = j
  ·
    exfalso; rw [hkj, hfresh.1] at hk; cases hk
  · by_cases hkl : k = low
    · refine ⟨low, { l with nextIndex := j, nextValue := v }, ?_, ?_⟩
      · simp [hn', hlj]
      · subst hkl
        rw [hlow.1] at hk
        simp only [Option.some.injEq] at hk
        rw [← hx, ← hk]
    · exact ⟨k, x, by simp only [hn', if_neg hkj, if_neg hkl]; exact hk, hx⟩

/-- One release preserves every nullifier key already present. -/
theorem releaseApply_mono (Q : Params) (H : Prim) (b b' : BridgeM) (rl : Release)
    (A : ReleaseApply Q H b rl b') {u : Word} (h : HasKey b.null u) : HasKey b'.null u :=
  nullInsert_mono b.null b'.null (nfKey Q H rl.chain rl.nf) A.1 h

/-- One release adds its own chain-and-nullifier key. -/
theorem releaseApply_has (Q : Params) (H : Prim) (b b' : BridgeM) (rl : Release)
    (A : ReleaseApply Q H b rl b') : HasKey b'.null (nfKey Q H rl.chain rl.nf) :=
  nullInsert_has b.null b'.null (nfKey Q H rl.chain rl.nf) A.1

/-- Nullifier keys persist down the whole fold of releases. -/
theorem releasesStep_mono (Q : Params) (H : Prim) (u : Word) : ∀ (rels : List Release) (b b' : BridgeM),
    ReleasesStep Q H b rels b' → HasKey b.null u → HasKey b'.null u := by
  intro rels
  induction rels with
  | nil => intro b b' S h; rw [show b' = b from S]; exact h
  | cons rl rest ih =>
    intro b b' S h
    obtain ⟨b1, A, hrest⟩ := S
    exact ih b1 b' hrest (releaseApply_mono Q H b b1 rl A h)

theorem releasesStep_no_replay (Q : Params) (H : Prim) (b b' : BridgeM) (rl r2 : Release)
    (rest : List Release) (hmem : r2 ∈ rest)
    (hsame : nfKey Q H r2.chain r2.nf = nfKey Q H rl.chain rl.nf) :
    ¬ ReleasesStep Q H b (rl :: rest) b' := by
  rintro ⟨b1, A, hrest⟩
  have h1 : HasKey b1.null (nfKey Q H rl.chain rl.nf) := releaseApply_has Q H b b1 rl A
  clear A
  induction rest generalizing b1 with
  | nil => exact absurd hmem (by simp)
  | cons r3 tl ih =>
    obtain ⟨b2, A2, htl⟩ := hrest
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · obtain ⟨habs, -⟩ := A2.1
      obtain ⟨k, l, hk, hv⟩ := h1
      exact habs k l hk (by rw [hv, hsame])
    · exact ih hmem' b2 htl (releaseApply_mono Q H b1 b2 r3 A2 h1)

theorem releasesStep_head_fresh (Q : Params) (H : Prim) (b b' : BridgeM) (rl : Release)
    (rest : List Release) (S : ReleasesStep Q H b (rl :: rest) b') :
    ∀ r2 ∈ rest, nfKey Q H r2.chain r2.nf ≠ nfKey Q H rl.chain rl.nf :=
  fun r2 hmem hsame => releasesStep_no_replay Q H b b' rl r2 rest hmem hsame S

theorem releasesStep_keys_pairwise (Q : Params) (H : Prim) : ∀ (rels : List Release) (b b' : BridgeM),
    ReleasesStep Q H b rels b' →
      (rels.map (fun r => nfKey Q H r.chain r.nf)).Pairwise (· ≠ ·) := by
  intro rels
  induction rels with
  | nil => intro b b' S; simp
  | cons rl rest ih =>
    intro b b' S
    obtain ⟨b1, A, hrest⟩ := S
    refine List.pairwise_cons.mpr ⟨?_, ih b1 b' hrest⟩
    intro y hy
    obtain ⟨r2, hmem, rfl⟩ := List.mem_map.mp hy
    exact fun hc => releasesStep_head_fresh Q H b b' rl rest ⟨b1, A, hrest⟩ r2 hmem hc.symm


/-- A release fold leaves the block's op digest unchanged. -/
theorem releasesStep_digest (Q : Params) (H : Prim) : ∀ (rels : List Release) (b b' : BridgeM),
    ReleasesStep Q H b rels b' → b'.digest = b.digest := by
  intro rels
  induction rels with
  | nil => intro b b' S; rw [S]
  | cons rl rest ih =>
    intro b b' S
    obtain ⟨b1, A, hrest⟩ := S
    rw [ih b1 b' hrest, A.2.2.2]

/-- A release fold leaves the registered parameters unchanged. -/
theorem releasesStep_params (Q : Params) (H : Prim) : ∀ (rels : List Release) (b b' : BridgeM),
    ReleasesStep Q H b rels b' → b'.params = b.params := by
  intro rels
  induction rels with
  | nil => intro b b' S; rw [S]
  | cons rl rest ih =>
    intro b b' S
    obtain ⟨b1, A, hrest⟩ := S
    rw [ih b1 b' hrest, A.2.2.1]

theorem release_leaf_mem {Sig : Type} (H : Prim) (txs : List (Tx Sig)) (rels : List Release) (r : Release)
    (hmem : r ∈ rels) :
    relLeaf H txs.length r.slot r.gross.toNat (H.P (commit H (releaseCoin H r)) r.nf) ∈ bridgeLeaves H txs rels := by
  simp only [bridgeLeaves]
  exact List.mem_append_right _ (List.mem_map_of_mem hmem)

def opWordOf (op txIdx slot : Nat) : Word :=
  w fun i => if i = 0 then (op : Int) else if i = 1 then (txIdx : Int)
    else if i = 2 then ((slot % 65536 : Nat) : Int) else if i = 3 then ((slot / 65536 : Nat) : Int) else 0

theorem opLeaf_as_compression (H : Prim) (op txIdx slot : Nat) (right : Word) :
    opLeaf H op txIdx slot right = H.P (opWordOf op txIdx slot) right := rfl

theorem release_leaf_binds_coin (H : Prim) (n slot gross : Nat) (c c' nf : Word)
    (h : relLeaf H n slot gross (H.P c nf) = relLeaf H n slot gross (H.P c' nf)) :
    c = c' ∨ PCollision H (Specie.Block.BridgeReleaseLink.relOpWord n slot gross) (H.P c nf) (Specie.Block.BridgeReleaseLink.relOpWord n slot gross) (H.P c' nf)
      ∨ PCollision H c nf c' nf := by
  simp only [Specie.Block.BridgeReleaseLink.relLeaf_word] at h
  by_cases hin : H.P c nf = H.P c' nf
  · by_cases hc : c = c'
    · exact Or.inl hc
    · exact Or.inr (Or.inr ⟨hin, Or.inl hc⟩)
  · exact Or.inr (Or.inl ⟨h, Or.inr hin⟩)

theorem bridgeStep_root {Sig : Type} (Q : Params) (H : Prim) (b b' : BridgeM) (txs : List (Tx Sig))
    (rels : List Release) (S : BridgeStepM Q H b txs rels b') :
    b'.digest = bridgeDigestM H txs rels
      ∧ bridgeRootM Q H b' = H.P (bridgeStateRootM Q H b') (bridgeDigestM H txs rels) := by
  obtain ⟨r1, ps1, -, -, hrel⟩ := S
  have hd : b'.digest = bridgeDigestM H txs rels := releasesStep_digest Q H rels _ b' hrel
  exact ⟨hd, by rw [bridgeRootM, hd]⟩


theorem sequential_debits_covered (gs : List Int) (bal : Int) (hnn : ∀ g ∈ gs, 0 ≤ g)
    (hcov : gs.sum ≤ bal) : ∀ k g, g ∈ gs.drop k → g ≤ bal - (gs.take k).sum := by
  intro k g hmem
  have hsplit : (gs.take k).sum + (gs.drop k).sum = gs.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hle : g ≤ (gs.drop k).sum :=
    List.single_le_sum (fun y hy => hnn y (List.mem_of_mem_drop hy)) _ hmem
  linarith

/-- A release fold preserves registry key uniqueness. -/
theorem releasesStep_unique (Q : Params) (H : Prim) : ∀ (rels : List Release) (b b' : BridgeM),
    ReleasesStep Q H b rels b' → Specie.Block.BridgeUnique.RegistryUnique b.reg →
    Specie.Block.BridgeUnique.RegistryUnique b'.reg := by
  intro rels
  induction rels with
  | nil => intro b b' S U; rw [show b' = b from S]; exact U
  | cons rl rest ih =>
    intro b b' S U
    obtain ⟨b1, A, hrest⟩ := S
    obtain ⟨-, ⟨i₀, e₀, -, -, -, hupd⟩, -⟩ := A
    exact ih b1 b' hrest (by rw [hupd]; exact Specie.Block.BridgeUnique.registryUnique_updateBalance b.reg U i₀ _)


/-- One release debits exactly its gross from the slot of its chain. -/
theorem releaseApply_balance (Q : Params) (H : Prim) (b b' : BridgeM) (rl : Release) (i : Nat) (e : Entry)
    (U : Specie.Block.BridgeUnique.RegistryUnique b.reg) (A : ReleaseApply Q H b rl b')
    (hre : b.reg i = some e) (hcid : e.chainId = rl.chain) :
    ∃ e', b'.reg i = some e' ∧ e'.balance = e.balance - rl.gross
      ∧ e'.chainId = e.chainId := by
  obtain ⟨-, ⟨i₀, e₀, hre₀, hcid₀, -, hupd⟩, -⟩ := A
  have : i₀ = i := U i₀ i e₀ e hre₀ hre (by rw [hcid₀, hcid])
  subst this
  have hee : e₀ = e := by rw [hre₀] at hre; exact Option.some_injective _ hre
  subst hee
  refine ⟨{ e₀ with balance := e₀.balance - rl.gross }, ?_, rfl, rfl⟩
  rw [hupd]
  simp [updateBalance, hre₀]

/-- A debit on another chain leaves this chain's slot untouched. -/
theorem releaseApply_balance_other (Q : Params) (H : Prim) (b b' : BridgeM) (rl : Release) (i : Nat)
    (e : Entry) (U : Specie.Block.BridgeUnique.RegistryUnique b.reg) (A : ReleaseApply Q H b rl b')
    (hre : b.reg i = some e) (hne : rl.chain ≠ e.chainId) : b'.reg i = some e := by
  obtain ⟨-, ⟨i₀, e₀, hre₀, hcid₀, -, hupd⟩, -⟩ := A
  have hii : i ≠ i₀ := by
    intro hc
    subst hc
    rw [hre] at hre₀
    have hee : e = e₀ := Option.some_injective _ hre₀
    rw [← hee] at hcid₀
    exact hne hcid₀.symm
  rw [hupd]
  simp only [updateBalance]
  rw [if_neg hii]
  exact hre

theorem releasesStep_balance_filtered (Q : Params) (H : Prim) (i : Nat) :
    ∀ (rels : List Release) (b b' : BridgeM) (e : Entry),
      Specie.Block.BridgeUnique.RegistryUnique b.reg → ReleasesStep Q H b rels b' → b.reg i = some e →
      ∃ e', b'.reg i = some e' ∧ e'.chainId = e.chainId
        ∧ e'.balance = e.balance
            - ((rels.filter (fun r => r.chain = e.chainId)).map (fun r => r.gross)).sum := by
  intro rels
  induction rels with
  | nil =>
    intro b b' e U S hre
    rw [show b' = b from S]
    exact ⟨e, hre, rfl, by simp⟩
  | cons rl rest ih =>
    intro b b' e U S hre
    obtain ⟨b1, A, hrest⟩ := S
    have U1 : Specie.Block.BridgeUnique.RegistryUnique b1.reg := by
      obtain ⟨-, ⟨i₀, e₀, -, -, -, hupd⟩, -⟩ := A
      rw [hupd]; exact Specie.Block.BridgeUnique.registryUnique_updateBalance b.reg U i₀ _
    by_cases hc : rl.chain = e.chainId
    ·
      obtain ⟨e1, hre1, hbal1, hcid1⟩ := releaseApply_balance Q H b b1 rl i e U A hre hc.symm
      obtain ⟨e', hre', hcid', hbal'⟩ := ih b1 b' e1 U1 hrest hre1
      refine ⟨e', hre', by rw [hcid', hcid1], ?_⟩
      rw [hbal', hbal1, hcid1]
      simp only [List.filter_cons, hc, decide_true, if_true, List.map_cons, List.sum_cons]
      ring
    ·
      have hre1 : b1.reg i = some e := releaseApply_balance_other Q H b b1 rl i e U A hre hc
      obtain ⟨e', hre', hcid', hbal'⟩ := ih b1 b' e U1 hrest hre1
      refine ⟨e', hre', hcid', ?_⟩
      rw [hbal']
      congr 2
      simp [hc]

theorem releasesStep_balance (Q : Params) (H : Prim) (i : Nat) :
    ∀ (rels : List Release) (b b' : BridgeM) (e : Entry),
      Specie.Block.BridgeUnique.RegistryUnique b.reg → ReleasesStep Q H b rels b' → b.reg i = some e →
      (∀ r ∈ rels, r.chain = e.chainId) →
      ∃ e', b'.reg i = some e' ∧ e'.chainId = e.chainId
        ∧ e'.balance = e.balance - (rels.map (fun r => r.gross)).sum := by
  intro rels
  induction rels with
  | nil =>
    intro b b' e U S hre _
    rw [show b' = b from S]
    exact ⟨e, hre, rfl, by simp⟩
  | cons rl rest ih =>
    intro b b' e U S hre hall
    obtain ⟨b1, A, hrest⟩ := S
    obtain ⟨e1, hre1, hbal1, hcid1⟩ :=
      releaseApply_balance Q H b b1 rl i e U A hre (hall rl (List.mem_cons_self)).symm
    have U1 : Specie.Block.BridgeUnique.RegistryUnique b1.reg := by
      obtain ⟨-, ⟨i₀, e₀, -, -, -, hupd⟩, -⟩ := A
      rw [hupd]; exact Specie.Block.BridgeUnique.registryUnique_updateBalance b.reg U i₀ _
    obtain ⟨e', hre', hcid', hbal'⟩ :=
      ih b1 b' e1 U1 hrest hre1 (fun r hr => by rw [hcid1]; exact (hall r (List.mem_cons_of_mem _ hr)))
    refine ⟨e', hre', by rw [hcid', hcid1], ?_⟩
    rw [hbal', hbal1]
    simp only [List.map_cons, List.sum_cons]
    ring

end Specie.Block.BridgeSequence
