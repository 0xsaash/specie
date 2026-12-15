import Specie.Block.PayloadLeafInj
import Specie.Block.PowHeaderRel

/-!
Proves that the payload root binds the body: if two decoded bodies have equal payload roots,
their coinbases, matured slots, transactions and releases are equal, or two distinct byte
strings with the same SHA-256 digest are exhibited. Combines per-kind leaf injectivity and
leaf-kind segmentation with injectivity of the digest-to-`Word` embedding on 32-byte arrays.
Generic over the leaf encoders and the embedding; the concrete instance is discharged in
formal/instances/RefChainPayloadBinds.lean.
-/

set_option autoImplicit false

namespace Specie.HP3

open Specie.CV2 Specie.CV2.Enc Specie.CV2.Inst Specie.CV2.Sha256 Specie.Protocol Specie.Machines.LockAuth

/-- The digest-to-`Word` embedding is injective on 32-byte arrays (not on other sizes). -/
theorem digestWord_array_inj (a b : Array UInt8) (ha : a.size = 32) (hb : b.size = 32)
    (h : Specie.Block.PowHeaderRel.digestWord (a.toList.map UInt8.toNat)
        = Specie.Block.PowHeaderRel.digestWord (b.toList.map UInt8.toNat)) : a = b := by
  have ba : Specie.Machines.PowSpec.Bytes (a.toList.map UInt8.toNat) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.toNat_lt
  have bb : Specie.Machines.PowSpec.Bytes (b.toList.map UInt8.toNat) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.toNat_lt
  have ea := Specie.Block.PowHeaderRel.digestBytes32_digestWord _ (by simp [ha]) ba
  have eb := Specie.Block.PowHeaderRel.digestBytes32_digestWord _ (by simp [hb]) bb
  have hm : a.toList.map UInt8.toNat = b.toList.map UInt8.toNat := by
    rw [← ea, ← eb, h]
  have hl : a.toList = b.toList :=
    List.map_injective_iff.mpr (fun x y hxy => UInt8.toNat_inj.mp hxy) hm
  exact Array.toList_inj.mp hl

/-- Equal payload roots give equal body components or an explicit SHA-256 collision. -/
theorem payloadRoot_binds_or_coll {Sig Witness : Type} (E : LeafEnc Sig Witness) (emb : Array UInt8 → Word)
    (hemb : ∀ a b : Array UInt8, a.size = 32 → b.size = 32 → emb a = emb b → a = b)
    (d1 d2 : Decoded Sig Witness)
    (p1 : d1.releases.length = d1.witnesses.length) (p2 : d2.releases.length = d2.witnesses.length)
    (k1 : LeafClasses E d1) (k2 : LeafClasses E d2)
    (inj_cb : d1.coinbase ≠ [] → d2.coinbase ≠ [] →
      E.coinbaseLeaf d1.coinbase = E.coinbaseLeaf d2.coinbase → d1.coinbase = d2.coinbase)
    (inj_mat : E.maturedLeaf d1.maturedSlots = E.maturedLeaf d2.maturedSlots →
      d1.maturedSlots = d2.maturedSlots)
    (inj_tx : ∀ t ∈ d1.txs, ∀ t' ∈ d2.txs, E.txLeaf t = E.txLeaf t' → t = t')
    (inj_rel : ∀ p ∈ d1.releases.zip d1.witnesses, ∀ p' ∈ d2.releases.zip d2.witnesses,
      E.releaseLeaf p.1 p.2 = E.releaseLeaf p'.1 p'.2 → p.1 = p'.1)
    (h : payloadRootOf E (mthOf emb) d1 = payloadRootOf E (mthOf emb) d2) :
    (d1.coinbase = d2.coinbase ∧ d1.maturedSlots = d2.maturedSlots
      ∧ d1.txs = d2.txs ∧ d1.releases = d2.releases) ∨ Specie.HP3.Sha256Collision := by
  unfold payloadRootOf mthOf at h
  have hm := hemb _ _ (mth_size _) (mth_size _) h
  rcases mth_inj_or_coll _ _ hm with hl | hc
  · left
    have hl' : payloadLeaves E d1 = payloadLeaves E d2 := by
      have := map_eq_of_inj_on List.toArray id (payloadLeaves E d1) (payloadLeaves E d2)
        (fun x _ y _ hxy => by simpa using congrArg Array.toList hxy) hl
      simpa using this
    exact payloadLeaves_inj E d1 d2 p1 p2 k1 k2 inj_cb inj_mat inj_tx inj_rel hl'
  · exact Or.inr hc

/-- Equal payload roots give equal body components, assuming SHA-256 collision resistance. -/
theorem payloadRoot_binds_of_cr {Sig Witness : Type} (hcr : Specie.HP3.Sha256CR) (E : LeafEnc Sig Witness)
    (emb : Array UInt8 → Word)
    (hemb : ∀ a b : Array UInt8, a.size = 32 → b.size = 32 → emb a = emb b → a = b)
    (d1 d2 : Decoded Sig Witness)
    (p1 : d1.releases.length = d1.witnesses.length) (p2 : d2.releases.length = d2.witnesses.length)
    (k1 : LeafClasses E d1) (k2 : LeafClasses E d2)
    (inj_cb : d1.coinbase ≠ [] → d2.coinbase ≠ [] →
      E.coinbaseLeaf d1.coinbase = E.coinbaseLeaf d2.coinbase → d1.coinbase = d2.coinbase)
    (inj_mat : E.maturedLeaf d1.maturedSlots = E.maturedLeaf d2.maturedSlots →
      d1.maturedSlots = d2.maturedSlots)
    (inj_tx : ∀ t ∈ d1.txs, ∀ t' ∈ d2.txs, E.txLeaf t = E.txLeaf t' → t = t')
    (inj_rel : ∀ p ∈ d1.releases.zip d1.witnesses, ∀ p' ∈ d2.releases.zip d2.witnesses,
      E.releaseLeaf p.1 p.2 = E.releaseLeaf p'.1 p'.2 → p.1 = p'.1)
    (h : payloadRootOf E (mthOf emb) d1 = payloadRootOf E (mthOf emb) d2) :
    d1.coinbase = d2.coinbase ∧ d1.maturedSlots = d2.maturedSlots
      ∧ d1.txs = d2.txs ∧ d1.releases = d2.releases :=
  (payloadRoot_binds_or_coll E emb hemb d1 d2 p1 p2 k1 k2 inj_cb inj_mat inj_tx inj_rel h).resolve_right hcr

end Specie.HP3
