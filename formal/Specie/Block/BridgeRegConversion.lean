import Specie.Block.PCollisionConversion
import Specie.Block.LockBridgeBinding
import Specie.Machines.LeafConversion
import Specie.Block.BridgeLockLink
import Specie.Block.BridgeRegisterLink
import Specie.Block.BridgeReleaseLink
import Specie.Block.RegRelConversion
import Mathlib.Tactic

/-!
Converts the bridge collision alternatives into field-level collision events. Each of the bridge
lock fold, registry leaf, register fold and release fold alternatives is a disjunction of Poseidon2
compression collisions; these proofs show that every word entering them is canonical (a field
residue), so each alternative reduces to a genuine field collision.
The lock fold needs no new premise: every word is an output, a weld fact or a native check input.
The registry leaf needs the registry's entries to be canonical (`EntryCanon`) and only a bound on
`DOM_REGISTRY`, not its value. `RegistryCanon` is an induction: genesis is proved here, and both
registry writes (release balance update, register splice) are shown to preserve it.
The release fold needs the release aggregate's raw public inputs canonical (`RelAggCanon`), which
is derived from the release welds.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.BridgeRegConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol Specie.Layout
open Specie.Block.PCollisionConversion Specie.Block.RegRelConversion

variable {t : Trace} {P : Word → Word → Word} {H : Prim} {Sig : Type}


/-- The lock aggregate's mint word is canonical: it is a public input of the mint component's trace. -/
theorem aggMint_canon {A : Specie.Machines.BridgeLockAgg.LockAgg} {m : Trace}
    (W : Specie.Machines.BridgeLockAgg.LockAggWelds A m PZ t) : ∀ i, Canon (A.mint i) := by
  intro i
  rw [← W.mint_out]
  exact W.mint_canon.pub _

/-- The lock aggregate's pair word is canonical because it is a compression output. -/
theorem aggPair_canon {A : Specie.Machines.BridgeLockAgg.LockAgg} {m : Trace}
    (W : Specie.Machines.BridgeLockAgg.LockAggWelds A m PZ t) : ∀ i, Canon (A.pair i) := by
  intro i
  rw [W.pair_perm]
  exact pz_canon _ _ i

/-- The lock fold collision reduces to field events given only native amount and chain checks. -/
theorem bridgeFoldCollision_field_events {segs h : Nat} {A : Specie.Machines.BridgeLockAgg.LockAgg} {m : Trace}
    {r0 : Nat} {a : Int} {mc : Word} {Q : Params}
    (C : Specie.Machines.LiftCore.CanonCells t) (B : Specie.Machines.LiftCore.Bools t) (L : Layout segs h t.pp)
    (hP : H.P = PZ) (W : Specie.Machines.BridgeLockAgg.LockAggWelds A m PZ t) (hr0 : r0 < t.T)
    (hamt : 0 ≤ a ∧ a ≤ 4294967295) (hmc : ∀ i, Canon (mc i))
    (hc : Specie.Block.BlockComposition.BridgeFoldCollision t H r0 A a mc) :
    CompressionCollisionAt ZERO (H.P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018))
        ZERO (H.P (Specie.Machines.BridgeLockAgg.aggOpWord A.txIndex) A.pair)
      ∨ CompressionCollisionAt (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018)
          (Specie.Machines.BridgeLockAgg.aggOpWord A.txIndex) A.pair
      ∨ CompressionCollisionAt (amountWord a) mc A.aWord A.mint := by
  have hout : ∀ x y : Word, ∀ i, Canon (H.P x y i) := by
    intro x y i; rw [hP]; exact pz_canon _ _ i
  have hop : ∀ i, Canon (Specie.Machines.OpDigest.opWord t r0 i) := Specie.Machines.LeafConversion.opWord_canon C B L r0 hr0
  have hagg : ∀ i, Canon (Specie.Machines.BridgeLockAgg.aggOpWord A.txIndex i) :=
    Specie.Block.LockBridgeBinding.aggOpWord_canon W.txIndex_canon
  have hpair := aggPair_canon W
  have hmint := aggMint_canon W
  rcases hc with h1 | h2 | h3
  · exact Or.inl (pCollision_field_event hP (fun i => zero_canon i) (hout _ _)
      (fun i => zero_canon i) (hout _ _) h1)
  · exact Or.inr (Or.inl (pCollision_field_event hP hop (fun i => C.main _ _) hagg hpair h2))
  · exact Or.inr (Or.inr (pCollision_field_event hP
      (Specie.Machines.CommitConversion.amountWord_canon hamt.1 hamt.2) hmc
      (fun i => W.aWord_canon i) hmint h3))


theorem mod_canon (x : Int) : Canon (x % 65536) :=
  ⟨Int.emod_nonneg x (by norm_num), by
    have := Int.emod_lt_of_pos x (show (0:Int) < 65536 by norm_num); omega⟩

/-- `auxWord` is canonical given a bound on `DOM_REGISTRY`; its other limbs are 16-bit residues. -/
theorem auxWord_canon {Q : Params} (hdom : Canon Q.DOM_REGISTRY) (mono balance : Int) :
    ∀ i, Canon (Specie.Machines.BridgeModel.auxWord Q mono balance i) := by
  intro i
  simp only [Specie.Machines.BridgeModel.auxWord, w]
  split
  · exact hdom
  · split
    · exact mod_canon _
    · split
      · exact mod_canon _
      · split
        · exact mod_canon _
        · split
          · exact mod_canon _
          · split
            · exact mod_canon _
            · split
              · exact mod_canon _
              · exact ⟨by norm_num, by norm_num⟩

theorem limb0_canon {x : Int} (hx : Canon x) : ∀ i, Canon (Specie.Machines.BridgeModel.limb0 x i) := by
  intro i
  simp only [Specie.Machines.BridgeModel.limb0, w]
  split
  · exact hx
  · exact ⟨by norm_num, by norm_num⟩

/-- A registry entry's three raw words and its `nextIndex` are canonical. -/
def EntryCanon (e : Specie.Machines.BridgeModel.Entry) : Prop :=
  (∀ i, Canon (e.chainId i)) ∧ (∀ i, Canon (e.anchor i)) ∧ (∀ i, Canon (e.nextValue i))
    ∧ Canon e.nextIndex

def RegistryCanon (r : Specie.Machines.BridgeModel.RegistryM) : Prop := ∀ k e, r k = some e → EntryCanon e

theorem sentinel_canon : EntryCanon Specie.Machines.BridgeModel.sentinelEntry := by
  simp only [EntryCanon, Specie.Machines.BridgeModel.sentinelEntry]
  exact ⟨fun i => zero_canon i, fun i => zero_canon i, fun i => zero_canon i,
    ⟨by norm_num, by norm_num⟩⟩

/-- The genesis registry holds only the all-zero sentinel entry, so it is canonical. -/
theorem registryCanon_genesis : RegistryCanon Specie.Machines.BridgeModel.genesisReg := by
  intro k e hk
  simp only [Specie.Machines.BridgeModel.genesisReg] at hk
  split at hk
  · cases hk; exact sentinel_canon
  · exact absurd hk (by simp)

/-- A leaf collision of canonical registry entries reduces to field events, given a registry tag bound. -/
theorem regLeafCollision_field_events {Q : Params} {e e' : Specie.Machines.BridgeModel.Entry} (hP : H.P = PZ)
    (hdom : Canon Q.DOM_REGISTRY) (K : EntryCanon e) (K' : EntryCanon e')
    (hc : Specie.Block.BridgeLockLink.RegLeafCollision Q H e e') :
    CompressionCollisionAt (H.P e.chainId (Specie.Machines.BridgeModel.mutableWord Q H e.anchor e.mono e.balance))
        (H.P e.nextValue (Specie.Machines.BridgeModel.limb0 e.nextIndex))
        (H.P e'.chainId (Specie.Machines.BridgeModel.mutableWord Q H e'.anchor e'.mono e'.balance))
        (H.P e'.nextValue (Specie.Machines.BridgeModel.limb0 e'.nextIndex))
      ∨ CompressionCollisionAt e.chainId (Specie.Machines.BridgeModel.mutableWord Q H e.anchor e.mono e.balance)
          e'.chainId (Specie.Machines.BridgeModel.mutableWord Q H e'.anchor e'.mono e'.balance)
      ∨ CompressionCollisionAt e.anchor (Specie.Machines.BridgeModel.auxWord Q e.mono e.balance)
          e'.anchor (Specie.Machines.BridgeModel.auxWord Q e'.mono e'.balance)
      ∨ CompressionCollisionAt e.nextValue (Specie.Machines.BridgeModel.limb0 e.nextIndex)
          e'.nextValue (Specie.Machines.BridgeModel.limb0 e'.nextIndex) := by
  have hout : ∀ x y : Word, ∀ i, Canon (H.P x y i) := by
    intro x y i; rw [hP]; exact pz_canon _ _ i
  have hmut : ∀ (an : Word) (mo ba : Int), ∀ i,
      Canon (Specie.Machines.BridgeModel.mutableWord Q H an mo ba i) := by
    intro an mo ba i; simp only [Specie.Machines.BridgeModel.mutableWord]; exact hout _ _ i
  rcases hc with h1 | h2 | h3 | h4
  · exact Or.inl (pCollision_field_event hP (hout _ _) (hout _ _) (hout _ _) (hout _ _) h1)
  · exact Or.inr (Or.inl (pCollision_field_event hP K.1 (hmut _ _ _) K'.1 (hmut _ _ _) h2))
  · exact Or.inr (Or.inr (Or.inl (pCollision_field_event hP K.2.1 (auxWord_canon hdom _ _)
      K'.2.1 (auxWord_canon hdom _ _) h3)))
  · exact Or.inr (Or.inr (Or.inr (pCollision_field_event hP K.2.2.1 (limb0_canon K.2.2.2)
      K'.2.2.1 (limb0_canon K'.2.2.2) h4)))


/-- The register op word is canonical given a bound on the transaction index. -/
theorem regOpWord_canon {txi : Int} (h : Canon txi) :
    ∀ i, Canon (Specie.Block.BridgeRegisterLink.regOpWord txi i) := by
  intro i
  simp only [Specie.Block.BridgeRegisterLink.regOpWord, w]
  split
  · exact ⟨by norm_num, by norm_num⟩
  · split
    · exact h
    · exact ⟨by norm_num, by norm_num⟩

/-- The register fold collision reduces to field events; the aggregate chain id needs no premise. -/
theorem registerFoldCollision_field_events {Q : Params} {bridge : Specie.Machines.BridgeModel.BridgeM}
    {hdr : Header} {R : Specie.Block.BridgeRegisterLink.RegisterWelds Q H bridge hdr t}
    {cid : Word} {n : Nat} (hP : H.P = PZ)
    (hcid : ∀ i, Canon (cid i)) (hn : Canon (n : Int))
    (hc : Specie.Block.BridgeRegisterLink.RegisterFoldCollision H R cid n) :
    CompressionCollisionAt ZERO (H.P (Specie.Block.BridgeRegisterLink.regOpWord n) (H.P cid cid))
        ZERO (H.P (Specie.Block.BridgeRegisterLink.regOpWord R.txIndex) (H.P R.cid R.cid))
      ∨ CompressionCollisionAt (Specie.Block.BridgeRegisterLink.regOpWord n) (H.P cid cid)
          (Specie.Block.BridgeRegisterLink.regOpWord R.txIndex) (H.P R.cid R.cid)
      ∨ CompressionCollisionAt cid cid R.cid R.cid := by
  have hout : ∀ x y : Word, ∀ i, Canon (H.P x y i) := by
    intro x y i; rw [hP]; exact pz_canon _ _ i
  have hrcid : ∀ i, Canon (R.cid i) := by
    rw [← R.cf_chain]; exact chainIdFold_canon hP R.params
  rcases hc with h1 | h2 | h3
  · exact Or.inl (pCollision_field_event hP (fun i => zero_canon i) (hout _ _)
      (fun i => zero_canon i) (hout _ _) h1)
  · exact Or.inr (Or.inl (pCollision_field_event hP (regOpWord_canon hn) (hout _ _)
      (regOpWord_canon R.txIndex_canon) (hout _ _) h2))
  · exact Or.inr (Or.inr (pCollision_field_event hP hcid hcid hrcid hrcid h3))


/-- `canonEntry` supplies only the index component of `EntryCanon`, since `nextIndex < 2^30 < p`. -/
theorem canon_nextIndex_of_canonEntry {e : Specie.Machines.BridgeModel.Entry}
    (h : Specie.Block.BridgeLockLink.canonEntry e) : Canon e.nextIndex :=
  ⟨h.2.2.2.2.1, by have := h.2.2.2.2.2; omega⟩


/-- The release op word is canonical given bounds on the index, the slot and the gross amount. -/
theorem relOpWord_canon {txi : Int} {slot gross : Nat} (htxi : Canon txi) (hslot : slot < 1073741824)
    (hgross : gross < 1073741824) :
    ∀ i, Canon (Specie.Block.BridgeReleaseLink.relOpWord txi slot gross i) := by
  intro i
  simp only [Specie.Block.BridgeReleaseLink.relOpWord, w]
  split
  · exact ⟨by norm_num, by norm_num⟩
  · split
    · exact htxi
    · split
      · exact ⟨by positivity, by
          have : slot % 65536 < 65536 := Nat.mod_lt _ (by norm_num)
          omega⟩
      · split
        · exact ⟨by positivity, by
            have : slot / 65536 ≤ slot := Nat.div_le_self _ _
            omega⟩
        · split
          · exact ⟨by positivity, by
              have : gross % 65536 < 65536 := Nat.mod_lt _ (by norm_num)
              omega⟩
          · split
            · exact ⟨by positivity, by
                have : gross / 65536 ≤ gross := Nat.div_le_self _ _
                omega⟩
            · exact ⟨by norm_num, by norm_num⟩

/-- The release aggregate's raw public inputs are canonical (coin and pair are outputs, so omitted). -/
structure RelAggCanon {Q : Params} {BV : Word → Specie.Machines.BridgeModel.BurnPI → Prop}
    {bridge : Specie.Machines.BridgeModel.BridgeM} {hdr : Header}
    (R : Specie.Block.BridgeReleaseLink.ReleaseWelds Q H BV bridge hdr t) : Prop where
  nf : ∀ i, Canon (R.nf i)
  dest : ∀ i, Canon (R.dest i)
  netWord : ∀ i, Canon (R.netWord i)
  txIndex : Canon R.txIndex
  slot : R.slot < 1073741824
  gross : R.gross.toNat < 1073741824

/-- The release welds supply `RelAggCanon`. -/
theorem relAggCanon_of_welds {Q : Params} {BV : Word → Specie.Machines.BridgeModel.BurnPI → Prop}
    {bridge : Specie.Machines.BridgeModel.BridgeM} {hdr : Header}
    (R : Specie.Block.BridgeReleaseLink.ReleaseWelds Q H BV bridge hdr t)
    (cap : Q.MAX_RELEASE_AMOUNT < 1073741824) : RelAggCanon R :=
  ⟨fun i => R.nf_canon i, fun i => R.dest_canon i, fun i => R.netWord_canon i,
   R.txIndex_canon, R.slot_lt, by have := R.gross_cap; omega⟩

/-- The release fold collision reduces to field events given wire ranges and `RelAggCanon`. -/
theorem releaseFoldCollision_field_events {Q : Params} {BV : Word → Specie.Machines.BridgeModel.BurnPI → Prop}
    {bridge : Specie.Machines.BridgeModel.BridgeM} {hdr : Header}
    {R : Specie.Block.BridgeReleaseLink.ReleaseWelds Q H BV bridge hdr t} {rl : Release} {n : Nat}
    (hP : H.P = PZ) (hsalt : ∀ nf, H.releaseSalt nf = H.P nf (Specie.Machines.BridgeModel.limb0 Q.DOM_BRIDGE_SALT))
    (K : RelAggCanon R)
    (hnf : ∀ i, Canon (rl.nf i)) (hdest : ∀ i, Canon (rl.dest i))
    (hnet : 0 ≤ rl.net ∧ rl.net ≤ 4294967295) (hslot : rl.slot < 1073741824)
    (hgross : rl.gross.toNat < 1073741824)
    (hn : Canon (n : Int))
    (hc : Specie.Block.BridgeReleaseLink.ReleaseFoldCollision Q H R rl n) :
    CompressionCollisionAt ZERO (H.P (Specie.Block.BridgeReleaseLink.relOpWord n rl.slot rl.gross.toNat)
          (H.P (commit H (releaseCoin H rl)) rl.nf))
        ZERO (H.P (Specie.Block.BridgeReleaseLink.relOpWord R.txIndex R.slot R.gross.toNat) R.pair)
      ∨ CompressionCollisionAt (Specie.Block.BridgeReleaseLink.relOpWord n rl.slot rl.gross.toNat)
          (H.P (commit H (releaseCoin H rl)) rl.nf)
          (Specie.Block.BridgeReleaseLink.relOpWord R.txIndex R.slot R.gross.toNat) R.pair
      ∨ CompressionCollisionAt (commit H (releaseCoin H rl)) rl.nf R.coin R.nf
      ∨ CompressionCollisionAt (H.P (amountWord rl.net) rl.dest) (H.releaseSalt rl.nf)
          (H.P R.netWord R.dest) (H.P R.nf (Specie.Machines.BridgeModel.limb0 Q.DOM_BRIDGE_SALT))
      ∨ CompressionCollisionAt (amountWord rl.net) rl.dest R.netWord R.dest := by
  have hout : ∀ x y : Word, ∀ i, Canon (H.P x y i) := by
    intro x y i; rw [hP]; exact pz_canon _ _ i
  have hcm : ∀ c : Coin, ∀ i, Canon (commit H c i) := by
    intro c i; simp only [commit, hP]; exact pz_canon _ _ i
  have hcoin : ∀ i, Canon (R.coin i) := by
    intro i; rw [R.coin_perm]; exact hout _ _ i
  have hpair : ∀ i, Canon (R.pair i) := by
    intro i; rw [R.pair_perm]; exact hout _ _ i
  have hsaltw : ∀ i, Canon (H.releaseSalt rl.nf i) := by
    intro i; rw [hsalt]; exact hout _ _ i
  rcases hc with h1 | h2 | h3 | h4 | h5
  · exact Or.inl (pCollision_field_event hP (fun i => zero_canon i) (hout _ _)
      (fun i => zero_canon i) (hout _ _) h1)
  · exact Or.inr (Or.inl (pCollision_field_event hP (relOpWord_canon hn hslot hgross) (hout _ _)
      (relOpWord_canon K.txIndex K.slot K.gross) hpair h2))
  · exact Or.inr (Or.inr (Or.inl (pCollision_field_event hP (hcm _) hnf hcoin K.nf h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (pCollision_field_event hP (hout _ _) hsaltw
      (hout _ _) (hout _ _) h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (pCollision_field_event hP
      (Specie.Machines.CommitConversion.amountWord_canon hnet.1 hnet.2) hdest K.netWord K.dest h5))))


/-- A release preserves `RegistryCanon`: the balance update changes only the balance. -/
theorem registryCanon_updateBalance {r : Specie.Machines.BridgeModel.RegistryM} (hr : RegistryCanon r)
    (i : Nat) (f : Int → Int) : RegistryCanon (Specie.Machines.BridgeModel.updateBalance r i f) := by
  intro k e hk
  simp only [Specie.Machines.BridgeModel.updateBalance] at hk
  split at hk
  ·
    rcases hri : r i with _ | e0
    · rw [hri] at hk; simp at hk
    · rw [hri] at hk
      simp only [Option.map_some] at hk
      obtain ⟨hc, ha, hn, hi⟩ := hr i e0 hri
      cases hk
      exact ⟨hc, ha, hn, hi⟩
  · exact hr k e hk

/-- A register preserves `RegistryCanon`: new entries come from the low leaf, chain id and anchor. -/
theorem registryCanon_splice {Q : Params} {m : Specie.Machines.BridgeModel.RegistryM}
    {j low : Nat} {l : Specie.Machines.BridgeModel.Entry} {v anchor : Word}
    (hm : RegistryCanon m) (hlow : m low = some l)
    (hv : ∀ i, Canon (v i)) (hanchor : ∀ i, Canon (anchor i)) (hj : Canon (j : Int)) :
    RegistryCanon (Specie.Block.IndexedSplice.spliceMap (Specie.Block.IndexedSplice.regOps Q H anchor) m j low l v) := by
  intro k e hk
  obtain ⟨hlc, hla, hln, hli⟩ := hm low l hlow
  simp only [Specie.Block.IndexedSplice.spliceMap] at hk
  split at hk
  ·
    simp only [Option.some.injEq] at hk
    cases hk
    exact ⟨hv, hanchor, hln, hli⟩
  · split at hk
    ·
      simp only [Option.some.injEq] at hk
      cases hk
      exact ⟨hlc, hla, hv, hj⟩
    · exact hm k e hk

end Specie.Block.BridgeRegConversion
