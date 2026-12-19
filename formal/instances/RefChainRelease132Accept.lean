import Specie.Block.BatchBurn

/-!
Derives acceptance of the bridge release in block 132 of the reference chain fixture.
Reads all 57 public inputs of the wrapped batch burn proof and shows the proof's statement is
this release and the block-130 registration, and that the key it verified under is the
registered key. It then discharges the stateless gate, the stateful decisions against the
bridge state entering block 132 (registry entry funded by the lock, fresh nullifier) and the
node provenance, so the release is accepted conditional only on the foreign proof's verdict
`BV`; nothing here claims the burn proof is valid. A single decidable check lets the driver
identify its decoded values with the recorded ones, and the one-item batch digest lets it
compare the decoded gross, destination and nullifier with the proof's statement.
-/

namespace Specie.Release132Accept

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel Specie.Block.BridgeAccept

/-- A fixture word from a list of limbs, spelled as every RefChain instance spells it. -/
def wOfL (l : List Nat) : Word := fun i => (l.getD i.val 0 : Int)

/-- The 12-limb window of the exported public-input vector at the given offset. -/
def piAt (off : Nat) : Word :=
  fun i => (Specie.RefChain132Release.rel_burn_pi.getD (off + i.val) 0 : Int)

open Specie.Block.BatchBurn

/-- The batch burn statement read from the exported public inputs. -/
def statement : Statement :=
  ⟨piAt 0, piAt 12, piAt 24, piAt 36, Specie.RefChain132Release.rel_burn_pi.getD 48 0,
    fun i => (Specie.RefChain132Release.rel_burn_pi.getD (49 + i.val) 0 : Int)⟩

/-- The release item whose membership in the proof's public digest is checked below. -/
def relPI : BurnPI :=
  { amount := amountWord Specie.RefChain132Release.rel_gross
    dest := wOfL Specie.RefChain132Release.rel_dest
    nf := wOfL Specie.RefChain132Release.rel_nf
    chain := statement.chain
    anchor := statement.anchor
    contract := statement.contract }

theorem burn_pi_len : Specie.RefChain132Release.rel_burn_pi.length = 57 := by rfl
theorem burn_pi_len_recorded : Specie.RefChain132Release.rel_burn_pi_len = 57 := by rfl


theorem pi_chain_is_release_chain :
    relPI.chain = wOfL Specie.RefChain132Release.rel_chain_id := by
  funext i; fin_cases i <;> rfl

theorem pi_dest_is_release_dest :
    relPI.dest = wOfL Specie.RefChain132Release.rel_dest := by
  funext i; fin_cases i <;> rfl

theorem pi_nf_is_release_nf :
    relPI.nf = wOfL Specie.RefChain132Release.rel_nf := by
  funext i; fin_cases i <;> rfl

theorem pi_amount_is_release_gross :
    relPI.amount = amountWord Specie.RefChain132Release.rel_gross := rfl


theorem pi_anchor_is_registered_anchor :
    relPI.anchor = wOfL Specie.RefChain132Release.reg_anchor_genesis := by
  funext i; fin_cases i <;> rfl

theorem pi_contract_is_registered_contract :
    relPI.contract = wOfL Specie.RefChain132Release.reg_burn_contract := by
  funext i; fin_cases i <;> rfl


/-- The witness's verifying-key commitment equals the key the block-130 registration recorded. -/
theorem witness_vk_is_registered_vk :
    wOfL Specie.RefChain132Release.rel_witness_vk_commit
      = wOfL Specie.RefChain132Release.reg_release_vk_commit := by
  funext i; fin_cases i <;> rfl

/-- The release record's copy of the key agrees with the registration's. -/
theorem release_vk_is_registered_vk :
    wOfL Specie.RefChain132Release.rel_release_vk_commit
      = wOfL Specie.RefChain132Release.reg_release_vk_commit := by
  funext i; fin_cases i <;> rfl


/-- The five registration parameter words written by block 130. -/
def relParams : RegParams :=
  { burnContract := wOfL Specie.RefChain132Release.reg_burn_contract
    anchorGenesis := wOfL Specie.RefChain132Release.reg_anchor_genesis
    recoveryRule := wOfL Specie.RefChain132Release.reg_recovery_rule
    releaseVkCommit := wOfL Specie.RefChain132Release.reg_release_vk_commit
    config := wOfL Specie.RefChain132Release.reg_config }

/-- The stateless gate's inputs for this release, including the proof's statement and key commitment. -/
def relAccept : AcceptInputs :=
  { chain := wOfL Specie.RefChain132Release.rel_chain_id
    gross := (Specie.RefChain132Release.rel_gross : Int)
    height := 132
    net := (Specie.RefChain132Release.rel_net : Int)
    dest := wOfL Specie.RefChain132Release.rel_dest
    nf := wOfL Specie.RefChain132Release.rel_nf
    params := relParams
    pi := relPI
    witnessVkCommit := wOfL Specie.RefChain132Release.rel_witness_vk_commit
    regVkCommit := wOfL Specie.RefChain132Release.reg_release_vk_commit
    regAnchor := wOfL Specie.RefChain132Release.reg_anchor_genesis
    regBurnContract := wOfL Specie.RefChain132Release.reg_burn_contract }

/-- The registration parameters fold to the release's chain id. -/
theorem fold_binds_fixture :
    chainIdFold Specie.RefChainPrim.Qprod Specie.RefChainPrim.H relParams
      = wOfL Specie.RefChain132Release.rel_chain_id := by
  rw [← Specie.RefChainBlock130Release.wordOfK_chainIdFoldA]
  funext i; fin_cases i <;> rfl

set_option maxHeartbeats 2000000 in
abbrev Hr : Prim := Specie.RefChainReleaseParse.Hrel Specie.RefChainPrim.Qprod

/-- The chain-id fold is the same under the release primitive record. -/
theorem fold_binds_rel :
    chainIdFold Specie.RefChainPrim.Qprod Hr relParams
      = wOfL Specie.RefChain132Release.rel_chain_id := fold_binds_fixture

/-- The stateless decision for this release accepts, given the foreign proof verdict `BV`. -/
theorem statelessAccept (BV : Word → BurnPI → Prop)
    (hBV : BV relAccept.witnessVkCommit relAccept.pi) :
    Specie.Block.BridgeAccept.StatelessAccept
      Specie.RefChainPrim.Qprod Hr BV relAccept where
  amount_range := by decide
  net_derived := by decide
  gross_cap := by decide
  fold_binds := fold_binds_rel
  param5_is_record := rfl
  param2_is_record := rfl
  param3_is_record := rfl
  vk_is_registered := witness_vk_is_registered_vk
  proof_verifies := hBV
  pi_chain := pi_chain_is_release_chain
  pi_dest := pi_dest_is_release_dest
  pi_nf := pi_nf_is_release_nf
  pi_amount := pi_amount_is_release_gross
  pi_anchor := pi_anchor_is_registered_anchor
  pi_contract := pi_contract_is_registered_contract
  above_floor := by
    show (21000 : Int) ≤ (Specie.RefChain132Release.rel_net : Int)
    decide


open Specie.Machines.BridgeModel in
/-- The registry entry at slot 1: the registered chain, its anchor and the locked balance. -/
def relEntry (cid : Word) (p : RegParams) (a : Int) : Entry :=
  ⟨cid, p.anchorGenesis, 0, a, sentinelEntry.nextIndex, sentinelEntry.nextValue⟩

open Specie.Machines.BridgeModel in
theorem reg_at_slot_one (cid : Word) (p : RegParams) (amt : Int) (mcL : Word) :
    (Specie.RefChainBlock131Release.tipBridgeNext cid p amt mcL).reg 1
      = some (relEntry cid p amt) := by
  rfl

open Specie.Machines.BridgeModel in
theorem params_at_slot_one (cid : Word) (p : RegParams) (amt : Int) (mcL : Word) :
    (Specie.RefChainBlock131Release.tipBridgeNext cid p amt mcL).params 1 = some p := by
  rfl

open Specie.Machines.BridgeModel in
/-- The nullifier map entering block 132 is still genesis: nothing has been consumed. -/
theorem null_entering_132 (cid : Word) (p : RegParams) (amt : Int) (mcL : Word) :
    (Specie.RefChainBlock131Release.tipBridgeNext cid p amt mcL).null = genesisNull := by
  rfl

open Specie.Machines.BridgeModel in
/-- The genesis sentinel leaf has value zero, so freshness needs only a nonzero key. -/
theorem null_some_is_sentinel {k : Nat} {l : NLeaf} (h : genesisNull k = some l) :
    l.v = ZERO := by
  unfold genesisNull at h
  split at h
  · injection h with h'; subst h'; rfl
  · exact absurd h (by simp)


open Specie.Machines.BridgeModel in
/-- The nullifier key of this release is nonzero. -/
theorem nfkey_ne_zero :
    nfKey Specie.RefChainPrim.Qprod Hr
        (wOfL Specie.RefChain132Release.rel_chain_id) (wOfL Specie.RefChain132Release.rel_nf)
      ≠ ZERO := by
  rw [← Specie.RefChainTipRelease.nfk_eq]
  intro h
  have h0 := congrFun h (0 : Fin 12)
  revert h0
  decide

open Specie.Machines.BridgeModel in
/-- The stateful decision against the registry and nullifier map entering block 132 accepts. -/
theorem statefulAccept (mcL : Word) :
    Specie.Block.BridgeAccept.StatefulAccept Specie.RefChainPrim.Qprod Hr
      (Specie.RefChainBlock131Release.tipBridgeNext
        (wOfL Specie.RefChain132Release.rel_chain_id) relParams
        (Specie.RefChain132Release.lk_a_lock : Int) mcL)
      relAccept 1
      (relEntry (wOfL Specie.RefChain132Release.rel_chain_id) relParams
        (Specie.RefChain132Release.lk_a_lock : Int)) where
  entry := reg_at_slot_one _ _ _ mcL
  entry_chain := rfl
  covered_single := by
    show (Specie.RefChain132Release.rel_gross : Int)
          ≤ (Specie.RefChain132Release.lk_a_lock : Int)
    decide
  nf_fresh := by
    intro k l hk
    rw [null_entering_132] at hk
    rw [null_some_is_sentinel hk]
    exact fun hz => nfkey_ne_zero hz.symm

open Specie.Machines.BridgeModel in
/-- The node-supplied provenance holds: registered non-sentinel slot with the registered anchor. -/
theorem nodeProvenance (mcL : Word) :
    Specie.Block.BridgeAccept.NodeProvenance
      (Specie.RefChainBlock131Release.tipBridgeNext
        (wOfL Specie.RefChain132Release.rel_chain_id) relParams
        (Specie.RefChain132Release.lk_a_lock : Int) mcL)
      relAccept 1
      (relEntry (wOfL Specie.RefChain132Release.rel_chain_id) relParams
        (Specie.RefChain132Release.lk_a_lock : Int)) where
  params_at_slot := params_at_slot_one _ _ _ mcL
  slot_nonzero := by decide
  anchor_is_entry := rfl

open Specie.Machines.BridgeModel in
/-- This release is accepted against the state after block 131, conditional only on `BV`. -/
theorem releaseAcceptedFor (BV : Word → BurnPI → Prop) (mcL : Word)
    (hBV : BV relAccept.witnessVkCommit relAccept.pi) :
    ReleaseAcceptedM Specie.RefChainPrim.Qprod Hr BV
      (Specie.RefChainBlock131Release.tipBridgeNext
        (wOfL Specie.RefChain132Release.rel_chain_id) relParams
        (Specie.RefChain132Release.lk_a_lock : Int) mcL)
      ⟨relAccept.chain, relAccept.nf, relAccept.net, relAccept.dest,
       Specie.RefChain132Release.rel_idx, (Specie.RefChain132Release.rel_gross : Int)⟩ :=
  Specie.Block.BridgeAccept.releaseAccepted_of_decisions
    Specie.RefChainPrim.Qprod Hr BV _ relAccept 1 _ _
    (statelessAccept BV hBV) (statefulAccept mcL) (nodeProvenance mcL)


open Specie.Machines.BridgeModel in
/-- The release the fixture records, as a `Release`. -/
def relRelease : Release :=
  ⟨wOfL Specie.RefChain132Release.rel_chain_id, wOfL Specie.RefChain132Release.rel_nf,
   (Specie.RefChain132Release.rel_net : Int), wOfL Specie.RefChain132Release.rel_dest,
   Specie.RefChain132Release.rel_idx, (Specie.RefChain132Release.rel_gross : Int)⟩

open Specie.Machines.BridgeModel in
/-- Acceptance over the driver's decoded values, once identified with the recorded ones. -/
theorem releaseAccepted_decoded (BV : Word → BurnPI → Prop)
    (cid : Word) (p : RegParams) (amt : Int) (mcL : Word) (r : Release)
    (hcid : cid = wOfL Specie.RefChain132Release.rel_chain_id)
    (hp : p = relParams) (hamt : amt = (Specie.RefChain132Release.lk_a_lock : Int))
    (hr : r = relRelease)
    (hBV : BV relAccept.witnessVkCommit relAccept.pi) :
    ReleaseAcceptedM Specie.RefChainPrim.Qprod Hr BV
      (Specie.RefChainBlock131Release.tipBridgeNext cid p amt mcL) r := by
  subst hcid; subst hp; subst hamt; subst hr
  exact releaseAcceptedFor BV mcL hBV


open Specie.Machines.BridgeModel in
/-- The release's chain id equals the registration's chain id. -/
theorem rel_chain_is_reg_chain :
    wOfL Specie.RefChain132Release.rel_chain_id
      = wOfL Specie.RefChain132Release.reg_chain_id := by
  funext i; fin_cases i <;> rfl

open Specie.Machines.BridgeModel in
/-- The four decoded-to-recorded identifications as one decidable proposition. -/
abbrev Identified (cid : Word) (p : RegParams) (amt : Int) (r : Release) : Prop :=
  (∀ i, cid i = wOfL Specie.RefChain132Release.reg_chain_id i)
  ∧ (∀ i, p.burnContract i = wOfL Specie.RefChain132Release.reg_burn_contract i)
  ∧ (∀ i, p.anchorGenesis i = wOfL Specie.RefChain132Release.reg_anchor_genesis i)
  ∧ (∀ i, p.recoveryRule i = wOfL Specie.RefChain132Release.reg_recovery_rule i)
  ∧ (∀ i, p.releaseVkCommit i = wOfL Specie.RefChain132Release.reg_release_vk_commit i)
  ∧ (∀ i, p.config i = wOfL Specie.RefChain132Release.reg_config i)
  ∧ amt = (Specie.RefChain132Release.lk_a_lock : Int)
  ∧ (∀ i, r.chain i = wOfL Specie.RefChain132Release.rel_chain_id i)
  ∧ (∀ i, r.nf i = wOfL Specie.RefChain132Release.rel_nf i)
  ∧ r.net = (Specie.RefChain132Release.rel_net : Int)
  ∧ (∀ i, r.dest i = wOfL Specie.RefChain132Release.rel_dest i)
  ∧ r.slot = Specie.RefChain132Release.rel_idx
  ∧ r.gross = (Specie.RefChain132Release.rel_gross : Int)

open Specie.Machines.BridgeModel in
/-- The decidable check discharges the four identifications. -/
theorem identified_gives {cid : Word} {p : RegParams} {amt : Int} {r : Release}
    (h : Identified cid p amt r) :
    cid = wOfL Specie.RefChain132Release.rel_chain_id ∧ p = relParams
      ∧ amt = (Specie.RefChain132Release.lk_a_lock : Int) ∧ r = relRelease := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨?_, ?_, h7, ?_⟩
  · rw [rel_chain_is_reg_chain]; exact funext h1
  · obtain ⟨b, ag, rr, rv, c⟩ := p
    simp only [relParams, RegParams.mk.injEq]
    exact ⟨funext h2, funext h3, funext h4, funext h5, funext h6⟩
  · obtain ⟨rc, rn, rnet, rd, rs, gross⟩ := r
    simp only [relRelease, Release.mk.injEq]
    exact ⟨funext h8, funext h9, h10, funext h11, h12, h13⟩

open Specie.Machines.BridgeModel in
/-- Acceptance from one decidable check plus the foreign verdict, with nothing left to the caller. -/
theorem releaseAccepted_identified (BV : Word → BurnPI → Prop)
    (cid : Word) (p : RegParams) (amt : Int) (mcL : Word) (r : Release)
    (hid : Identified cid p amt r)
    (hBV : BV relAccept.witnessVkCommit relAccept.pi) :
    ReleaseAcceptedM Specie.RefChainPrim.Qprod Hr BV
      (Specie.RefChainBlock131Release.tipBridgeNext cid p amt mcL) r :=
  let ⟨hc, hp, ha, hr⟩ := identified_gives hid
  releaseAccepted_decoded BV cid p amt mcL r hc hp ha hr hBV

open Specie.DigEval in
theorem item_digest (a : Item) :
    wordOfK (pzA (pzA (pzA (toA12 (seed 1 1 0 0 0)) (toA12 a.amount)) (toA12 a.dest)) (toA12 a.nf))
      = digest Hr [a] 1 0 0 0 :=
  wordOfK_of_holds (pzA_holds (pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _))
    (holds_toA12 _)) (holds_toA12 _)) (fun i => Specie.Machines.FieldCollision.pz_canon _ _ i)

/-- The proof's public digest equals the ordered hash of the decoded one-item batch. -/
theorem statement_digest : statement.digest = digest Hr [⟨relPI.amount,relPI.dest,relPI.nf⟩] 1 0 0 0 := by
  rw [← item_digest]
  funext i; fin_cases i <;> rfl

/-- If the batch proof verifies, this release is a verified member of the batch. -/
theorem member_of_batch (verify : Word → Statement → Prop)
    (h : verify relAccept.witnessVkCommit statement) :
    verifiedMember Hr verify relAccept.witnessVkCommit relAccept.pi 1 0 0 0 :=
  ⟨statement,[⟨relPI.amount,relPI.dest,relPI.nf⟩],h,by decide,by decide,rfl,statement_digest,
   rfl,rfl,rfl,List.mem_singleton_self _⟩

end Specie.Release132Accept
