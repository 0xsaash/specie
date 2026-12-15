import Specie.Block.IndexedSplice
import Mathlib.Tactic

/-!
Invariant preservation under the indexed-tree splice.
The model invariants the splice theorems consume are Prefix (append-only allocator), Sorted (each
successor pointer is the least key above), Distinct (one slot per key) and, for the registry,
AnchorInv. The splice re-establishes them, given the gap, the key's absence and a non-infinite key.
Together with the balance-update lemmas of Specie.Block.IndexedSplice, lock, release and register
transitions carry the invariants to the next block.
The file also proves that the word order wordLt is a strict total order on Words: irreflexive,
transitive and total.
-/

set_option linter.unusedVariables false

namespace Specie.Block.IndexedSpliceInv
open Specie.Machines.LockAuth Specie.Protocol Specie.Machines.BridgeModel Specie.Block.IndexedSplice

theorem lexLtFrom_irrefl (x : Word) : ∀ n, ¬ lexLtFrom x x n
  | 0 => by simp [lexLtFrom]
  | n + 1 => by
    simp only [lexLtFrom]; intro h
    rcases h with h | ⟨_, h⟩
    · exact lt_irrefl _ h
    · exact lexLtFrom_irrefl x n h

theorem lexLtFrom_trans (x y z : Word) : ∀ n, lexLtFrom x y n → lexLtFrom y z n → lexLtFrom x z n
  | 0, h, _ => h.elim
  | n + 1, h1, h2 => by
    simp only [lexLtFrom] at h1 h2 ⊢
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · left; exact lt_trans h1 h2
    · left; rw [← e2]; exact h1
    · left; rw [e1]; exact h2
    · right; exact ⟨e1.trans e2, lexLtFrom_trans x y z n h1 h2⟩

theorem lexLtFrom_total (x y : Word) : ∀ n, lexLtFrom x y n ∨ (∀ i, i < n → limb x i = limb y i) ∨ lexLtFrom y x n
  | 0 => Or.inr (Or.inl (fun i h => absurd h (Nat.not_lt_zero _)))
  | n + 1 => by
    simp only [lexLtFrom]
    rcases lt_trichotomy (limb x n) (limb y n) with h | h | h
    · left; left; exact h
    · rcases lexLtFrom_total x y n with h1 | h1 | h1
      · left; right; exact ⟨h, h1⟩
      · right; left
        intro i hi
        rcases Nat.lt_or_ge i n with hi' | hi'
        · exact h1 i hi'
        · have : i = n := by omega
          subst this; exact h
      · right; right; right; exact ⟨h.symm, h1⟩
    · right; right; left; exact h

theorem wordLt_irrefl (x : Word) : ¬ wordLt x x := lexLtFrom_irrefl x 12
theorem wordLt_trans {x y z : Word} (h1 : wordLt x y) (h2 : wordLt y z) : wordLt x z := lexLtFrom_trans x y z 12 h1 h2
theorem wordLt_asymm {x y : Word} (h1 : wordLt x y) : ¬ wordLt y x := fun h2 => wordLt_irrefl x (wordLt_trans h1 h2)
theorem wordLt_total (x y : Word) : wordLt x y ∨ x = y ∨ wordLt y x := by
  rcases lexLtFrom_total x y 12 with h | h | h
  · exact Or.inl h
  · right; left; funext i
    have := h i.val i.isLt
    simp only [limb, dif_pos i.isLt] at this
    exact this
  · exact Or.inr (Or.inr h)

variable {L : Type}

/-- One slot per key. -/
def Distinct (O : LeafOps L) (m : Nat → Option L) : Prop :=
  ∀ k l k' l', m k = some l → m k' = some l' → O.key l = O.key l' → k = k'

theorem spliceMap_at_j (O : LeafOps L) (m : Nat → Option L) (j low : Nat) (l : L) (v : Word) :
    spliceMap O m j low l v j = some (O.mkLeaf v (O.ni l) (O.nv l)) := by simp [spliceMap]
theorem spliceMap_at_low (O : LeafOps L) (m : Nat → Option L) (j low : Nat) (l : L) (v : Word) (hjl : j ≠ low) :
    spliceMap O m j low l v low = some (O.repoint l j v) := by simp [spliceMap, Ne.symm hjl]
theorem spliceMap_other (O : LeafOps L) (m : Nat → Option L) (j low : Nat) (l : L) (v : Word) (k : Nat) (hk : k ≠ j) (hk' : k ≠ low) :
    spliceMap O m j low l v k = m k := by simp [spliceMap, hk, hk']

/-- Prefix is preserved: the appended slot is the allocator's index. -/
theorem prefix_splice (O : LeafOps L) (m : Nat → Option L) (hp : Prefix m) (j low : Nat) (l : L) (v : Word)
    (hj : m j = none) (hfresh : ∀ k, k < j → m k ≠ none) (hlow : m low = some l) : Prefix (spliceMap O m j low l v) := by
  obtain ⟨Hn, hH⟩ := hp
  have hjH : j = Hn := by
    have h1 : ¬ j < Hn := fun h => (hH j).2 h hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · by_contra hne
      have : 0 < Hn := by omega
      have := (hH 0).2 this; rw [h0] at hj; exact this hj
    · have := (hH (j - 1)).1 (hfresh (j - 1) (by omega)); omega
  refine ⟨Hn + 1, fun k => ?_⟩
  by_cases hkj : k = j
  · subst hkj; rw [spliceMap_at_j]; simp; omega
  · by_cases hkl : k = low
    · subst hkl; rw [spliceMap_at_low O m j k l v (Ne.symm hkj)]; simp
      have := (hH k).1 (by rw [hlow]; simp); omega
    · rw [spliceMap_other O m j low l v k hkj hkl, hH k]; omega

/-- Distinct is preserved because the inserted key is absent. -/
theorem distinct_splice (O : LeafOps L) (m : Nat → Option L) (hd : Distinct O m) (j low : Nat) (l : L) (v : Word)
    (hj : m j = none) (hlow : m low = some l) (habs : ∀ k l', m k = some l' → O.key l' ≠ v) :
    Distinct O (spliceMap O m j low l v) := by
  have hjl : j ≠ low := by intro h; rw [h, hlow] at hj; simp at hj
  have key_of : ∀ k l', spliceMap O m j low l v k = some l' →
      (k = j ∧ O.key l' = v) ∨ (k ≠ j ∧ ∃ l0, m k = some l0 ∧ O.key l' = O.key l0) := by
    intro k l' h
    by_cases hkj : k = j
    · subst hkj; rw [spliceMap_at_j] at h; simp at h; left; exact ⟨rfl, by rw [← h, O.mk_key]⟩
    · right; refine ⟨hkj, ?_⟩
      by_cases hkl : k = low
      · subst hkl; rw [spliceMap_at_low O m j k l v hjl] at h; simp at h
        exact ⟨l, hlow, by rw [← h, O.repoint_key]⟩
      · rw [spliceMap_other O m j low l v k hkj hkl] at h; exact ⟨l', h, rfl⟩
  intro k l1 k' l2 h1 h2 heq
  rcases key_of k l1 h1 with ⟨rfl, e1⟩ | ⟨hk, l0, h0, e1⟩ <;> rcases key_of k' l2 h2 with ⟨rfl, e2⟩ | ⟨hk', l0', h0', e2⟩
  · rfl
  · exfalso; exact habs k' l0' h0' (by rw [← e2, ← heq, e1])
  · exfalso; exact habs k l0 h0 (by rw [← e1, heq, e2])
  · exact hd k l0 k' l0' h0 h0' (by rw [← e1, heq, e2])

/-- Sorted is preserved: new leaf inherits the successor, low leaf points at the new key. -/
theorem sorted_splice (O : LeafOps L) (m : Nat → Option L) (hs : Sorted O m) (hd : Distinct O m) (j low : Nat) (l : L) (v : Word)
    (hj : m j = none) (hlow : m low = some l) (hgap : Gap O l v) (hv : ¬ isInf v)
    (habs : ∀ k l', m k = some l' → O.key l' ≠ v) : Sorted O (spliceMap O m j low l v) := by
  have hjl : j ≠ low := by intro h; rw [h, hlow] at hj; simp at hj
  obtain ⟨hlv, hup⟩ := hgap
  have shape : ∀ k x, spliceMap O m j low l v k = some x →
      (k = j ∧ x = O.mkLeaf v (O.ni l) (O.nv l)) ∨ (k = low ∧ x = O.repoint l j v) ∨ (k ≠ j ∧ k ≠ low ∧ m k = some x) := by
    intro k x h
    by_cases hkj : k = j
    · subst hkj; rw [spliceMap_at_j] at h; simp at h; left; exact ⟨rfl, h.symm⟩
    · by_cases hkl : k = low
      · subst hkl; rw [spliceMap_at_low O m j k l v hjl] at h; simp at h; right; left; exact ⟨rfl, h.symm⟩
      · rw [spliceMap_other O m j low l v k hkj hkl] at h; right; right; exact ⟨hkj, hkl, h⟩
  have below_low : ∀ k x, m k = some x → k ≠ low → wordLt (O.key x) v → wordLt (O.key x) (O.key l) := by
    intro k x hk hkl hxv
    rcases wordLt_total (O.key x) (O.key l) with h | h | h
    · exact h
    · exact absurd (hd k x low l hk hlow h) hkl
    · exfalso
      obtain ⟨hinf, hle⟩ := hs low l k x hlow hk h
      rcases hup with hup | hup
      · exact hinf hup
      · exact hle (wordLt_trans hxv hup)
  intro k x k' x' hk hk' hlt
  rcases shape k x hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hkl, hkm⟩ <;> rcases shape k' x' hk' with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hkl', hkm'⟩
  · exact absurd hlt (wordLt_irrefl _)
  ·
    rw [O.mk_key, O.repoint_key] at hlt; exact absurd hlt (wordLt_asymm hlv)
  ·
    rw [O.mk_key] at hlt; rw [O.mk_nv]
    exact hs low l k' x' hlow hkm' (wordLt_trans hlv hlt)
  ·
    rw [O.repoint_nv, O.mk_key]; exact ⟨hv, wordLt_irrefl v⟩
  · exact absurd hlt (wordLt_irrefl _)
  ·
    rw [O.repoint_key] at hlt; rw [O.repoint_nv]
    refine ⟨hv, fun hx' => ?_⟩
    obtain ⟨hinf, hle⟩ := hs low l k' x' hlow hkm' hlt
    rcases hup with hup | hup
    · exact hinf hup
    · exact hle (wordLt_trans hx' hup)
  ·
    rw [O.mk_key] at hlt
    have hxl := below_low k x hkm hkl hlt
    obtain ⟨hinf, hle⟩ := hs k x low l hkm hlow hxl
    refine ⟨hinf, fun hvx => ?_⟩
    rw [O.mk_key] at hvx; exact hle (wordLt_trans hlv hvx)
  ·
    rw [O.repoint_key] at hlt; rw [O.repoint_key]; exact hs k x low l hkm hlow hlt
  · exact hs k x k' x' hkm hkm' hlt

/-- AnchorInv is preserved by the registry splice, recording the params at the new slot. -/
theorem anchorInv_splice (Q : Params) (H : Prim) (r : RegistryM) (ps : Nat → Option RegParams) (hinv : AnchorInv Q H r ps) (p : RegParams)
    (j low : Nat) (e : Entry) (hlow : r low = some e) (hj : r j = none) :
    AnchorInv Q H (spliceMap (regOps Q H p.anchorGenesis) r j low e (chainIdFold Q H p)) (fun k => if k = j then some p else ps k) := by
  have hjl : j ≠ low := by intro h; rw [h, hlow] at hj; simp at hj
  intro k e' h hk0
  by_cases hkj : k = j
  · subst hkj; rw [spliceMap_at_j] at h; simp [regOps] at h; exact ⟨p, by simp, by rw [← h], by rw [← h]⟩
  · by_cases hkl : k = low
    · subst hkl; rw [spliceMap_at_low _ r j k e _ hjl] at h; simp [regOps] at h
      obtain ⟨p0, hp0, hfold, ha⟩ := hinv k e hlow hk0
      exact ⟨p0, by simp [Ne.symm hjl]; exact hp0, by rw [← h]; exact hfold, by rw [← h]; exact ha⟩
    · rw [spliceMap_other _ r j low e _ k hkj hkl] at h
      obtain ⟨p0, hp0, hfold, ha⟩ := hinv k e' h hk0
      exact ⟨p0, by simp [hkj]; exact hp0, hfold, ha⟩

/-- AnchorInv is untouched by a balance rewrite. -/
theorem anchorInv_updateBalance (Q : Params) (H : Prim) (r : RegistryM) (ps : Nat → Option RegParams) (hinv : AnchorInv Q H r ps) (i : Nat) (f : Int → Int) :
    AnchorInv Q H (updateBalance r i f) ps := by
  intro k e h hk0
  by_cases hki : k = i
  · subst hki; rw [updateBalance_at] at h
    rcases Option.eq_none_or_eq_some (r k) with h0 | ⟨e0, h0⟩
    · rw [h0] at h; simp at h
    · rw [h0] at h; simp at h; obtain ⟨p, hp, hfold, ha⟩ := hinv k e0 h0 hk0
      exact ⟨p, hp, by rw [← h]; exact hfold, by rw [← h]; exact ha⟩
  · rw [updateBalance_ne r i k f hki] at h; exact hinv k e h hk0

theorem sentinel_updateBalance (r : RegistryM) (hs : SentinelInv r) (i : Nat) (f : Int → Int) : SentinelInv (updateBalance r i f) := by
  obtain ⟨e, h0, hc⟩ := hs
  by_cases hi : 0 = i
  · subst hi; refine ⟨{ e with balance := f e.balance }, ?_, hc⟩; rw [updateBalance_at, h0]; rfl
  · refine ⟨e, ?_, hc⟩; rw [updateBalance_ne r i 0 f hi]; exact h0

/-- SentinelInv is preserved by a splice: slot 0 is occupied and a repoint keeps its key. -/
theorem sentinel_splice (Q : Params) (H : Prim) (anchor : Word) (r : RegistryM) (hs : SentinelInv r) (j low : Nat) (e : Entry) (v : Word)
    (hlow : r low = some e) (hj : r j = none) : SentinelInv (spliceMap (regOps Q H anchor) r j low e v) := by
  obtain ⟨e0, h0, hc⟩ := hs
  have hj0 : j ≠ 0 := by intro h; rw [h, h0] at hj; simp at hj
  by_cases hl : low = 0
  · subst hl
    refine ⟨(regOps Q H anchor).repoint e j v, ?_, ?_⟩
    · rw [spliceMap_at_low _ r j 0 e v hj0]
    · rw [h0] at hlow; simp at hlow; subst hlow
      simp only [regOps]; exact hc
  · refine ⟨e0, ?_, hc⟩; rw [spliceMap_other _ r j low e v 0 (Ne.symm hj0) (Ne.symm hl)]; exact h0

/-- WF is preserved by the registry splice: the new entry and repointed low index are in range. -/
theorem wf_splice (Q : Params) (H : Prim) (anchor : Word) (r : RegistryM) (hwf : WF r) (j low : Nat) (e : Entry) (v : Word)
    (hlow : r low = some e) (hj : r j = none) (hcap : j < 2 ^ 30) : WF (spliceMap (regOps Q H anchor) r j low e v) := by
  have hjl : j ≠ low := by intro h; rw [h, hlow] at hj; simp at hj
  intro k e' h
  by_cases hkj : k = j
  · subst hkj; rw [spliceMap_at_j] at h; simp [regOps] at h; rw [← h]
    obtain ⟨_, _, _, _, n0, n1⟩ := hwf low e hlow
    exact ⟨le_refl _, by norm_num, le_refl _, by norm_num, n0, n1⟩
  · by_cases hkl : k = low
    · subst hkl; rw [spliceMap_at_low _ r j k e v hjl] at h; simp [regOps] at h; rw [← h]
      obtain ⟨m0, m1, b0, b1, _, _⟩ := hwf k e hlow
      exact ⟨m0, m1, b0, b1, show (0 : Int) ≤ (j : Int) by positivity, show ((j : Nat) : Int) < 1073741824 by exact_mod_cast hcap⟩
    · rw [spliceMap_other _ r j low e v k hkj hkl] at h; exact hwf k e' h

theorem distinct_updateBalance (Q : Params) (H : Prim) (anchor : Word) (r : RegistryM) (hd : Distinct (regOps Q H anchor) r) (i : Nat) (f : Int → Int) :
    Distinct (regOps Q H anchor) (updateBalance r i f) := by
  have key_of : ∀ k l, updateBalance r i f k = some l → ∃ l0, r k = some l0 ∧ l.chainId = l0.chainId := by
    intro k l h
    by_cases hki : k = i
    · subst hki; rw [updateBalance_at] at h
      rcases Option.eq_none_or_eq_some (r k) with h0 | ⟨l0, h0⟩
      · rw [h0] at h; simp at h
      · rw [h0] at h; simp at h; exact ⟨l0, h0, by rw [← h]⟩
    · rw [updateBalance_ne r i k f hki] at h; exact ⟨l, h, rfl⟩
  intro k l k' l' hk hk' heq
  obtain ⟨l0, h0, e0⟩ := key_of k l hk
  obtain ⟨l0', h0', e0'⟩ := key_of k' l' hk'
  exact hd k l0 k' l0' h0 h0' (by simp only [regOps] at heq ⊢; rw [← e0, ← e0']; exact heq)

end Specie.Block.IndexedSpliceInv
