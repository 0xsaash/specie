import Specie.Block.IndexedSpliceInv
import Mathlib.Tactic

/-!
The bridge invariant: the model facts every bridge step consumes, bundled in one structure.
For the registry it covers entry ranges (`WF`), the append-only allocator (`Prefix`), the sorted
linked list (`Sorted`), one slot per key (`Distinct`), the sentinel at slot 0 (`SentinelInv`), and
the registered parameters behind every non-sentinel entry (`AnchorInv`). For the nullifier set it
covers the allocator, sort order and distinctness.
The file proves the invariant at genesis (two sentinel-seeded trees, no registered chain) and
its preservation by each block shape: a lock's credit, a release's debit plus nullifier splice,
and a registration's registry splice. The dispatcher returns it for the next block together
with the next state.
-/

set_option linter.unusedVariables false

namespace Specie.Block.BridgeInv
open Specie.Machines.LockAuth Specie.Protocol Specie.Machines.BridgeModel Specie.Block.IndexedSplice Specie.Block.IndexedSpliceInv

/-- Bundle of registry and nullifier-set invariants that every bridge step preserves. -/
structure BridgeInv (Q : Params) (H : Prim) (b : BridgeM) : Prop where
  wf : WF b.reg
  regPrefix : Prefix b.reg
  regSorted : Sorted (regOps Q H ZERO) b.reg
  regDistinct : Distinct (regOps Q H ZERO) b.reg
  sentinel : SentinelInv b.reg
  anchor : AnchorInv Q H b.reg b.params
  nullPrefix : Prefix b.null
  nullSorted : Sorted (nullOps H) b.null
  nullDistinct : Distinct (nullOps H) b.null

/-- Registry sortedness does not depend on the registration anchor the leaf ops carry. -/
theorem sorted_regOps_any (Q : Params) (H : Prim) (a a' : Word) (r : RegistryM) (h : Sorted (regOps Q H a) r) : Sorted (regOps Q H a') r := h
/-- Registry distinctness does not depend on the registration anchor the leaf ops carry. -/
theorem distinct_regOps_any (Q : Params) (H : Prim) (a a' : Word) (r : RegistryM) (h : Distinct (regOps Q H a) r) : Distinct (regOps Q H a') r := h

theorem genesisReg_some (k : Nat) (e : Entry) (h : genesisReg k = some e) : k = 0 ∧ e = sentinelEntry := by
  simp only [genesisReg] at h
  by_cases hk : k = 0
  · rw [if_pos hk] at h; exact ⟨hk, by simpa using h.symm⟩
  · rw [if_neg hk] at h; simp at h
theorem genesisNull_some (k : Nat) (l : NLeaf) (h : genesisNull k = some l) : k = 0 ∧ l = sentinelNLeaf := by
  simp only [genesisNull] at h
  by_cases hk : k = 0
  · rw [if_pos hk] at h; exact ⟨hk, by simpa using h.symm⟩
  · rw [if_neg hk] at h; simp at h

/-- The genesis bridge state satisfies the invariant. -/
theorem bridgeInv_genesis (Q : Params) (H : Prim) : BridgeInv Q H genesisBridge where
  wf := by
    intro k e h; obtain ⟨_, rfl⟩ := genesisReg_some k e h
    simp [sentinelEntry]
  regPrefix := ⟨1, fun k => by
    simp only [genesisBridge, genesisReg]; split_ifs with hk <;> simp [hk]⟩
  regSorted := by
    intro k l k' l' hk hk' hlt
    obtain ⟨_, rfl⟩ := genesisReg_some k l hk; obtain ⟨_, rfl⟩ := genesisReg_some k' l' hk'
    exact absurd hlt (wordLt_irrefl _)
  regDistinct := by
    intro k l k' l' hk hk' _
    obtain ⟨rfl, _⟩ := genesisReg_some k l hk; obtain ⟨rfl, _⟩ := genesisReg_some k' l' hk'; rfl
  sentinel := ⟨sentinelEntry, by simp [genesisBridge, genesisReg], rfl, rfl⟩
  anchor := by
    intro i e h hi; obtain ⟨rfl, _⟩ := genesisReg_some i e h; exact absurd rfl hi
  nullPrefix := ⟨1, fun k => by
    simp only [genesisBridge, genesisNull]; split_ifs with hk <;> simp [hk]⟩
  nullSorted := by
    intro k l k' l' hk hk' hlt
    obtain ⟨_, rfl⟩ := genesisNull_some k l hk; obtain ⟨_, rfl⟩ := genesisNull_some k' l' hk'
    exact absurd hlt (wordLt_irrefl _)
  nullDistinct := by
    intro k l k' l' hk hk' _
    obtain ⟨rfl, _⟩ := genesisNull_some k l hk; obtain ⟨rfl, _⟩ := genesisNull_some k' l' hk'; rfl

/-- No valid registry can resolve the reserved key to a registered chain. -/
theorem zero_not_registered {Q : Params} {H : Prim} {b : BridgeM} (I : BridgeInv Q H b) :
    ¬ Registered b.reg ZERO := by
  rintro ⟨i, e, he, hc, hi⟩
  obtain ⟨s, hs, hz, _⟩ := I.sentinel
  exact hi (I.regDistinct i e 0 s he hs (hc.trans hz.symm))

theorem no_lock_to_zero {Q : Params} {H : Prim} {b : BridgeM} (I : BridgeInv Q H b)
    (a : Int) (r' : RegistryM) : ¬ LockStep b.reg ZERO a r' := by
  rintro ⟨i, h, _⟩
  exact zero_not_registered I ⟨i, h⟩

/-- A balance rewrite at a registered slot preserves the invariant when the new balance is in range. -/
theorem bridgeInv_balance (Q : Params) (H : Prim) (b : BridgeM) (I : BridgeInv Q H b) (i : Nat) (hi : i ≠ 0) (f : Int → Int)
    (hf : ∀ e, b.reg i = some e → 0 ≤ f e.balance ∧ f e.balance < 18446744073709551616) (null' : NullifierM) (d : Word)
    (hn : BridgeInv Q H ⟨b.reg, null', b.params, d⟩) :
    BridgeInv Q H ⟨updateBalance b.reg i f, null', b.params, d⟩ where
  wf := wf_updateBalance b.reg I.wf i f hf
  regPrefix := prefix_updateBalance b.reg I.regPrefix i f
  regSorted := sorted_updateBalance Q H ZERO b.reg I.regSorted i f
  regDistinct := distinct_updateBalance Q H ZERO b.reg I.regDistinct i f
  sentinel := sentinel_updateBalance b.reg I.sentinel i hi f
  anchor := anchorInv_updateBalance Q H b.reg b.params I.anchor i f
  nullPrefix := hn.nullPrefix
  nullSorted := hn.nullSorted
  nullDistinct := hn.nullDistinct

/-- A lock block's credit preserves the invariant. -/
theorem bridgeInv_lock (Q : Params) (H : Prim) (b : BridgeM) (I : BridgeInv Q H b) (i : Nat) (a : Int) (hi : i ≠ 0)
    (hf : ∀ e, b.reg i = some e → 0 ≤ e.balance + a ∧ e.balance + a < 18446744073709551616) (d : Word) :
    BridgeInv Q H ⟨updateBalance b.reg i (· + a), b.null, b.params, d⟩ :=
  bridgeInv_balance Q H b I i hi (· + a) hf b.null d { I with }

/-- A release block's debit and nullifier splice preserve the invariant. -/
theorem bridgeInv_release (Q : Params) (H : Prim) (b : BridgeM) (I : BridgeInv Q H b) (i : Nat) (gross : Int) (hi : i ≠ 0)
    (hf : ∀ e, b.reg i = some e → 0 ≤ e.balance - gross ∧ e.balance - gross < 18446744073709551616)
    (j low : Nat) (l : NLeaf) (v : Word) (hlow : b.null low = some l) (hj : b.null j = none) (hfresh : ∀ k, k < j → b.null k ≠ none)
    (habs : ∀ k l', b.null k = some l' → l'.v ≠ v) (hgap : Gap (nullOps H) l v) (hv : ¬ isInf v) (d : Word) :
    BridgeInv Q H ⟨updateBalance b.reg i (· - gross), spliceMap (nullOps H) b.null j low l v, b.params, d⟩ :=
  bridgeInv_balance Q H b I i hi (· - gross) hf _ d
    { I with
      nullPrefix := prefix_splice (nullOps H) b.null I.nullPrefix j low l v hj hfresh hlow
      nullSorted := sorted_splice (nullOps H) b.null I.nullSorted I.nullDistinct j low l v hj hlow hgap hv habs
      nullDistinct := distinct_splice (nullOps H) b.null I.nullDistinct j low l v hj hlow habs }

/-- A registration block's registry splice and recorded params preserve the invariant. -/
theorem bridgeInv_register (Q : Params) (H : Prim) (b : BridgeM) (I : BridgeInv Q H b) (p : RegParams) (cid : Word)
    (hcid : chainIdFold Q H p = cid)
    (j low : Nat) (e : Entry) (hlow : b.reg low = some e) (hj : b.reg j = none) (hfresh : ∀ k, k < j → b.reg k ≠ none) (hcap : j < 2 ^ 30)
    (habs : ∀ k l', b.reg k = some l' → l'.chainId ≠ cid) (hgap : Gap (regOps Q H p.anchorGenesis) e cid)
    (hv : ¬ isInf cid) (d : Word) :
    BridgeInv Q H ⟨spliceMap (regOps Q H p.anchorGenesis) b.reg j low e cid, b.null,
      fun k => if k = j then some p else b.params k, d⟩ where
  wf := wf_splice Q H p.anchorGenesis b.reg I.wf j low e _ hlow hj hcap
  regPrefix := prefix_splice _ b.reg I.regPrefix j low e _ hj hfresh hlow
  regSorted := sorted_regOps_any Q H p.anchorGenesis ZERO _
    (sorted_splice (regOps Q H p.anchorGenesis) b.reg (sorted_regOps_any Q H ZERO _ b.reg I.regSorted)
      (distinct_regOps_any Q H ZERO _ b.reg I.regDistinct) j low e _ hj hlow hgap hv habs)
  regDistinct := distinct_regOps_any Q H p.anchorGenesis ZERO _
    (distinct_splice (regOps Q H p.anchorGenesis) b.reg (distinct_regOps_any Q H ZERO _ b.reg I.regDistinct) j low e _ hj hlow habs)
  sentinel := sentinel_splice Q H p.anchorGenesis b.reg I.sentinel j low e _ hlow hj
  anchor := by rw [← hcid]; exact anchorInv_splice Q H b.reg b.params I.anchor p j low e hlow hj
  nullPrefix := I.nullPrefix
  nullSorted := I.nullSorted
  nullDistinct := I.nullDistinct

end Specie.Block.BridgeInv
