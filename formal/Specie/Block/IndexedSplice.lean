import Specie.Machines.BridgeModel
import Mathlib.Tactic

/-!
The indexed-tree splice shared by bridge REGISTER and RELEASE, tied to the model's transition.
The fold's two-leaf splice repoints the low leaf in place, then appends the new leaf at an empty
slot, under the gap low_v < key < low_next (or +infinity) and the allocation opening at index - 1.
This file proves that splice is the model's NullInsert / RegisterStep: the low leaf is in the set,
the appended slot is the allocator's next index, the key is absent (so a replayed nullifier or
duplicate chain id has no valid low leaf), and the exit root is the spliced map's root.
It is generic over the leaf type through LeafOps and instantiated for both trees at the bottom.
The alternatives in each conclusion are encoding events at the touched slots.
-/

set_option linter.unusedVariables false

namespace Specie.Block.IndexedSplice
open Specie.Machines.LockAuth Specie.Protocol Specie.Machines.BridgeModel

variable {L : Type} {P : Word → Word → Word}

/-- Interface of an indexed-tree leaf: key, successor pointer, encoding, and leaf constructors. -/
structure LeafOps (L : Type) where
  key : L → Word
  nv : L → Word
  ni : L → Int
  enc : L → Word
  mkLeaf : Word → Int → Word → L
  repoint : L → Nat → Word → L
  mk_key : ∀ v i w, key (mkLeaf v i w) = v
  mk_ni : ∀ v i w, ni (mkLeaf v i w) = i
  mk_nv : ∀ v i w, nv (mkLeaf v i w) = w
  repoint_key : ∀ l j v, key (repoint l j v) = key l
  repoint_nv : ∀ l j v, nv (repoint l j v) = v
  repoint_ni : ∀ l j v, ni (repoint l j v) = j

def encOf (O : LeafOps L) : Option L → Word
  | none => ZERO
  | some l => O.enc l
def rootOf (P : Word → Word → Word) (O : LeafOps L) (m : Nat → Option L) : Word := Specie.Machines.Merkle.merkle P 30 (fun k => encOf O (m k))

/-- The spliced map: new leaf at j, low leaf repointed, all else unchanged. -/
def spliceMap (O : LeafOps L) (m : Nat → Option L) (j low : Nat) (l : L) (v : Word) : Nat → Option L :=
  fun k => if k = j then some (O.mkLeaf v (O.ni l) (O.nv l)) else if k = low then some (O.repoint l j v) else m k

/-- Append-only allocator: the occupied slots are exactly [0, H). -/
def Prefix (m : Nat → Option L) : Prop := ∃ Hn : Nat, ∀ k, m k ≠ none ↔ k < Hn
/-- Sorted linked list: each successor pointer is finite and at most every key above it. -/
def Sorted (O : LeafOps L) (m : Nat → Option L) : Prop :=
  ∀ k l k' l', m k = some l → m k' = some l' → wordLt (O.key l) (O.key l') → ¬ isInf (O.nv l) ∧ ¬ wordLt (O.key l') (O.nv l)
/-- The low leaf's gap contains the key. -/
def Gap (O : LeafOps L) (l : L) (v : Word) : Prop := wordLt (O.key l) v ∧ (isInf (O.nv l) ∨ wordLt v (O.nv l))

/-- A key inside a low leaf's gap is absent from a sorted set. -/
theorem absent_of_gap (O : LeafOps L) (m : Nat → Option L) (hs : Sorted O m) (low : Nat) (l : L) (hlow : m low = some l)
    (v : Word) (hg : Gap O l v) : ∀ k l', m k = some l' → O.key l' ≠ v := by
  intro k l' hk heq
  have := hs low l k l' hlow hk (by rw [heq]; exact hg.1)
  rw [heq] at this
  rcases hg.2 with h | h
  · exact this.1 h
  · exact this.2 h

/-- The appended slot is the allocator's next index: empty, with index - 1 occupied. -/
theorem fresh_of_prefix (m : Nat → Option L) (hp : Prefix m) (j : Nat) (hj : m j = none) (hprev : j = 0 ∨ m (j - 1) ≠ none) :
    ∀ k, k < j → m k ≠ none := by
  obtain ⟨Hn, hH⟩ := hp
  have hjH : ¬ j < Hn := fun h => (hH j).2 h hj
  intro k hk
  rcases hprev with h0 | hne
  · omega
  · have := (hH (j - 1)).1 hne
    exact (hH k).2 (by omega)

/-- The circuit facts of a splice, one per field, for entering set m and inserted key v. -/
structure SpliceWelds (P : Word → Word → Word) (O : LeafOps L) (m : Nat → Option L) (v : Word) where
  low : Nat
  j : Nat
  l : L
  rootIn : Word
  mid : Word
  rootOut : Word
  sibsA : Nat → Word
  bitsA : Nat → Int
  sibsB : Nat → Word
  bitsB : Nat → Int
  hbA : ∀ i, i < 30 → bitsA i = 0 ∨ bitsA i = 1
  hbB : ∀ i, i < 30 → bitsB i = 0 ∨ bitsB i = 1
  idxA : Specie.Machines.Merkle.idx bitsA 30 = low
  idxB : Specie.Machines.Merkle.idx bitsB 30 = j
  openA_old : Specie.Machines.StateRail.pathRoot P (O.enc l) sibsA bitsA 30 = rootIn
  openA_new : Specie.Machines.StateRail.pathRoot P (O.enc (O.repoint l j v)) sibsA bitsA 30 = mid
  openB_old : Specie.Machines.StateRail.pathRoot P ZERO sibsB bitsB 30 = mid
  openB_new : Specie.Machines.StateRail.pathRoot P (O.enc (O.mkLeaf v (O.ni l) (O.nv l))) sibsB bitsB 30 = rootOut
  gap : Gap O l v
  alloc : j = 0 ∨ ∃ (leafPrev : Word) (sibsC : Nat → Word) (bitsC : Nat → Int), (∀ i, i < 30 → bitsC i = 0 ∨ bitsC i = 1)
    ∧ Specie.Machines.Merkle.idx bitsC 30 = j - 1 ∧ Specie.Machines.StateRail.pathRoot P leafPrev sibsC bitsC 30 = mid ∧ leafPrev ≠ ZERO
    ∧ ¬ Specie.Machines.Merkle.PathCollision P leafPrev sibsC bitsC (fun k => if k = low then O.enc (O.repoint l j v) else encOf O (m k)) 0 30
  ncA : ¬ Specie.Machines.Merkle.PathCollision P (O.enc l) sibsA bitsA (fun k => encOf O (m k)) 0 30
  ncB : ¬ Specie.Machines.Merkle.PathCollision P ZERO sibsB bitsB (fun k => if k = low then O.enc (O.repoint l j v) else encOf O (m k)) 0 30
  in_carried : rootIn = rootOf P O m

/-- The splice is the model's: fresh slot, absent key, spliced root, or an encoding event. -/
theorem splice_root (O : LeafOps L) (m : Nat → Option L) (hp : Prefix m) (hs : Sorted O m) (v : Word)
    (W : SpliceWelds P O m v) :
    (m W.low = some W.l ∧ m W.j = none ∧ (∀ k, k < W.j → m k ≠ none) ∧ W.j < 2 ^ 30
        ∧ (∀ k l', m k = some l' → O.key l' ≠ v) ∧ W.rootOut = rootOf P O (spliceMap O m W.j W.low W.l v))
    ∨ (∃ l', m W.low = some l' ∧ O.enc W.l = O.enc l' ∧ W.l ≠ l')
    ∨ (m W.low = none ∧ O.enc W.l = ZERO)
    ∨ (O.enc (O.repoint W.l W.j v) = ZERO)
    ∨ (∃ l'', m W.j = some l'' ∧ O.enc l'' = ZERO) := by
  have hrootA : Specie.Machines.StateRail.pathRoot P (O.enc W.l) W.sibsA W.bitsA 30 = Specie.Machines.Merkle.merkle P 30 (fun k => encOf O (m k)) := by
    rw [W.openA_old, W.in_carried]; rfl
  rcases Specie.Machines.Merkle.path_opens (P := P) (O.enc W.l) W.sibsA W.bitsA (fun k => encOf O (m k)) 30 W.hbA hrootA with hleaf | hcol
  · rw [W.idxA] at hleaf
    rcases Option.eq_none_or_eq_some (m W.low) with hlow | ⟨l', hlow⟩
    · right; right; left; rw [hlow] at hleaf; exact ⟨hlow, hleaf⟩
    · rw [hlow] at hleaf; simp only [encOf] at hleaf
      by_cases hl : W.l = l'
      · subst hl
        have hmid := Specie.Machines.Merkle.path_update (P := P) (O.enc W.l) (O.enc (O.repoint W.l W.j v)) W.sibsA W.bitsA
          (fun k => encOf O (m k)) 30 W.hbA hrootA W.ncA
        rw [W.openA_new, W.idxA] at hmid
        have hrootB : Specie.Machines.StateRail.pathRoot P ZERO W.sibsB W.bitsB 30
            = Specie.Machines.Merkle.merkle P 30 (fun k => if k = W.low then O.enc (O.repoint W.l W.j v) else encOf O (m k)) := by
          rw [W.openB_old, hmid]
        rcases Specie.Machines.Merkle.path_opens (P := P) ZERO W.sibsB W.bitsB _ 30 W.hbB hrootB with hz | hcolB
        · rw [W.idxB] at hz
          by_cases hjl : W.j = W.low
          · right; right; right; left; rw [if_pos hjl] at hz; exact hz.symm
          · rw [if_neg hjl] at hz
            rcases Option.eq_none_or_eq_some (m W.j) with hj | ⟨l'', hj⟩
            · left
              refine ⟨hlow, hj, fresh_of_prefix m hp W.j hj ?_, by rw [← W.idxB]; exact Specie.Machines.Merkle.idx_lt W.bitsB 30 W.hbB,
                absent_of_gap O m hs W.low W.l hlow v W.gap, ?_⟩
              · rcases W.alloc with h0 | ⟨leafPrev, sibsC, bitsC, hbC, hidxC, hopenC, hnz, hncC⟩
                · left; exact h0
                · right
                  have hrootC : Specie.Machines.StateRail.pathRoot P leafPrev sibsC bitsC 30
                      = Specie.Machines.Merkle.merkle P 30 (fun k => if k = W.low then O.enc (O.repoint W.l W.j v) else encOf O (m k)) := by
                    rw [hopenC, hmid]
                  rcases Specie.Machines.Merkle.path_opens (P := P) leafPrev sibsC bitsC _ 30 hbC hrootC with hprev | hcolC
                  · rw [hidxC] at hprev
                    by_cases hpl : W.j - 1 = W.low
                    · rw [hpl, hlow]; simp
                    · rw [if_neg hpl] at hprev
                      intro hnone; rw [hnone] at hprev; exact hnz hprev
                  · exact absurd hcolC hncC
              · have hout := Specie.Machines.Merkle.path_update (P := P) ZERO (O.enc (O.mkLeaf v (O.ni W.l) (O.nv W.l))) W.sibsB W.bitsB _ 30
                  W.hbB hrootB W.ncB
                rw [W.openB_new, W.idxB] at hout
                rw [hout]; unfold rootOf; apply congrArg (Specie.Machines.Merkle.merkle P 30); funext k
                simp only [spliceMap]
                split_ifs <;> rfl
            · right; right; right; right; rw [hj] at hz; simp only [encOf] at hz; exact ⟨l'', hj, hz.symm⟩
        · exact absurd hcolB W.ncB
      · right; left; exact ⟨l', hlow, hleaf, hl⟩
  · exact absurd hcol W.ncA


/-- Leaf interface for the nullifier tree. -/
def nullOps (H : Prim) : LeafOps NLeaf where
  key := NLeaf.v
  nv := NLeaf.nextValue
  ni := NLeaf.nextIndex
  enc := nullLeaf H
  mkLeaf := fun v i w => ⟨v, i, w⟩
  repoint := fun l j v => { l with nextIndex := j, nextValue := v }
  mk_key := fun _ _ _ => rfl
  mk_ni := fun _ _ _ => rfl
  mk_nv := fun _ _ _ => rfl
  repoint_key := fun _ _ _ => rfl
  repoint_nv := fun _ _ _ => rfl
  repoint_ni := fun _ _ _ => rfl

/-- Leaf interface for the registry tree for a registration seeded with anchor. -/
def regOps (Q : Params) (H : Prim) (anchor : Word) : LeafOps Entry where
  key := Entry.chainId
  nv := Entry.nextValue
  ni := Entry.nextIndex
  enc := regLeaf Q H
  mkLeaf := fun v i w => ⟨v, anchor, 0, 0, i, w⟩
  repoint := fun e j v => { e with nextIndex := j, nextValue := v }
  mk_key := fun _ _ _ => rfl
  mk_ni := fun _ _ _ => rfl
  mk_nv := fun _ _ _ => rfl
  repoint_key := fun _ _ _ => rfl
  repoint_nv := fun _ _ _ => rfl
  repoint_ni := fun _ _ _ => rfl

theorem encOf_null (H : Prim) (o : Option NLeaf) : encOf (nullOps H) o = nullLeafOf H o := by cases o <;> rfl
theorem encOf_reg (Q : Params) (H : Prim) (anchor : Word) (o : Option Entry) : encOf (regOps Q H anchor) o = regLeafOf Q H o := by
  cases o <;> rfl
theorem rootOf_null (H : Prim) (n : NullifierM) : rootOf H.P (nullOps H) n = nullifierRootM H n := by
  unfold rootOf nullifierRootM; apply congrArg (Specie.Machines.Merkle.merkle H.P 30); funext k; exact encOf_null H (n k)
theorem rootOf_reg (Q : Params) (H : Prim) (anchor : Word) (r : RegistryM) : rootOf H.P (regOps Q H anchor) r = registryRootM Q H r := by
  unfold rootOf registryRootM; apply congrArg (Specie.Machines.Merkle.merkle H.P 30); funext k; exact encOf_reg Q H anchor (r k)

/-- The release's splice welds give NullInsert and the inserted set's root, or an encoding event. -/
theorem nullInsert_of_splice (H : Prim) (n : NullifierM) (hp : Prefix n) (hs : Sorted (nullOps H) n) (v : Word)
    (W : SpliceWelds H.P (nullOps H) n v) :
    (NullInsert n v (spliceMap (nullOps H) n W.j W.low W.l v)
        ∧ W.rootOut = nullifierRootM H (spliceMap (nullOps H) n W.j W.low W.l v)
        ∧ n W.low = some W.l ∧ n W.j = none ∧ (∀ k, k < W.j → n k ≠ none) ∧ W.j < 2 ^ 30 ∧ (∀ k l', n k = some l' → l'.v ≠ v))
    ∨ (∃ l', n W.low = some l' ∧ nullLeaf H W.l = nullLeaf H l' ∧ W.l ≠ l')
    ∨ (n W.low = none ∧ nullLeaf H W.l = ZERO)
    ∨ (nullLeaf H ((nullOps H).repoint W.l W.j v) = ZERO)
    ∨ (∃ l'', n W.j = some l'' ∧ nullLeaf H l'' = ZERO) := by
  rcases splice_root (nullOps H) n hp hs v W with ⟨hlow, hj, hfresh, hcap, habs, hroot⟩ | h | h | h | h
  · left
    refine ⟨⟨habs, W.j, W.low, W.l, ⟨hj, hfresh⟩, hcap, ⟨hlow, W.gap⟩, rfl⟩, ?_, hlow, hj, hfresh, hcap, habs⟩
    rw [hroot, rootOf_null]
  · right; left; exact h
  · right; right; left; exact h
  · right; right; right; left; exact h
  · right; right; right; right; exact h

/-- The register's splice welds give RegisterStep and the exit root, or an encoding event. -/
theorem registerStep_of_splice (Q : Params) (H : Prim) (r : RegistryM) (hp : Prefix r) (anchor : Word)
    (hs : Sorted (regOps Q H anchor) r) (cid : Word) (W : SpliceWelds H.P (regOps Q H anchor) r cid) :
    (RegisterStep r cid anchor (spliceMap (regOps Q H anchor) r W.j W.low W.l cid)
        ∧ W.rootOut = registryRootM Q H (spliceMap (regOps Q H anchor) r W.j W.low W.l cid)
        ∧ r W.low = some W.l ∧ r W.j = none ∧ (∀ k, k < W.j → r k ≠ none) ∧ W.j < 2 ^ 30 ∧ (∀ k l', r k = some l' → l'.chainId ≠ cid))
    ∨ (∃ e', r W.low = some e' ∧ regLeaf Q H W.l = regLeaf Q H e' ∧ W.l ≠ e')
    ∨ (r W.low = none ∧ regLeaf Q H W.l = ZERO)
    ∨ (regLeaf Q H ((regOps Q H anchor).repoint W.l W.j cid) = ZERO)
    ∨ (∃ e'', r W.j = some e'' ∧ regLeaf Q H e'' = ZERO) := by
  rcases splice_root (regOps Q H anchor) r hp hs cid W with ⟨hlow, hj, hfresh, hcap, habs, hroot⟩ | h | h | h | h
  · left
    refine ⟨⟨fun ⟨i, e, hi, hcid⟩ => habs i e hi hcid, W.j, W.low, W.l, ⟨hj, hfresh⟩, hcap, ⟨hlow, W.gap⟩, rfl⟩, ?_, hlow, hj, hfresh, hcap, habs⟩
    rw [hroot, rootOf_reg]
  · right; left; exact h
  · right; right; left; exact h
  · right; right; right; left; exact h
  · right; right; right; right; exact h


theorem updateBalance_none_iff (r : RegistryM) (i : Nat) (f : Int → Int) (k : Nat) : updateBalance r i f k = none ↔ r k = none := by
  by_cases hk : k = i
  · subst hk; rw [updateBalance_at]; cases r k <;> simp
  · rw [updateBalance_ne r i k f hk]

theorem prefix_updateBalance (r : RegistryM) (hp : Prefix r) (i : Nat) (f : Int → Int) : Prefix (updateBalance r i f) := by
  obtain ⟨Hn, hH⟩ := hp
  exact ⟨Hn, fun k => by rw [ne_eq, updateBalance_none_iff]; exact hH k⟩

theorem sorted_updateBalance (Q : Params) (H : Prim) (anchor : Word) (r : RegistryM) (hs : Sorted (regOps Q H anchor) r)
    (i : Nat) (f : Int → Int) : Sorted (regOps Q H anchor) (updateBalance r i f) := by
  intro k l k' l' hk hk' hlt
  have key_of : ∀ k l, updateBalance r i f k = some l → ∃ l0, r k = some l0 ∧ l.chainId = l0.chainId ∧ l.nextValue = l0.nextValue := by
    intro k l h
    by_cases hki : k = i
    · subst hki; rw [updateBalance_at] at h
      rcases Option.eq_none_or_eq_some (r k) with h0 | ⟨l0, h0⟩
      · rw [h0] at h; simp at h
      · rw [h0] at h; simp at h; exact ⟨l0, h0, by rw [← h], by rw [← h]⟩
    · rw [updateBalance_ne r i k f hki] at h; exact ⟨l, h, rfl, rfl⟩
  obtain ⟨l0, h0, hkey, hnv⟩ := key_of k l hk
  obtain ⟨l0', h0', hkey', _⟩ := key_of k' l' hk'
  have := hs k l0 k' l0' h0 h0' (by simp only [regOps] at hlt ⊢; rw [← hkey, ← hkey']; exact hlt)
  simp only [regOps] at this ⊢; rw [hnv, hkey']; exact this

theorem wf_updateBalance (r : RegistryM) (hwf : WF r) (i : Nat) (f : Int → Int)
    (hf : ∀ e, r i = some e → 0 ≤ f e.balance ∧ f e.balance < 18446744073709551616) : WF (updateBalance r i f) := by
  intro k e hk
  by_cases hki : k = i
  · subst hki; rw [updateBalance_at] at hk
    rcases Option.eq_none_or_eq_some (r k) with h0 | ⟨e0, h0⟩
    · rw [h0] at hk; simp at hk
    · rw [h0] at hk; simp at hk; rw [← hk]
      obtain ⟨m0, m1, _, _, n0, n1⟩ := hwf k e0 h0
      obtain ⟨b0, b1⟩ := hf e0 h0
      exact ⟨m0, m1, b0, b1, n0, n1⟩
  · rw [updateBalance_ne r i k f hki] at hk; exact hwf k e hk

end Specie.Block.IndexedSplice
