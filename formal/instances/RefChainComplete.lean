/-!
The completeness theorem instantiated at the real block 2 and the production parameters.
Applies `Specie.Block.ClassComplete.modPremises_of_valid` to `RefChainBlock.validBlock_at_Qprod`,
a coinbase-only block, at the production parameter record `Qprod`.
Every binder is closed by a named lemma, `rfl` or `decide`, except the premises of
`validBlock_at_Qprod`, which arrive as hypotheses of `completeness_b2`.
This shows the pins, the primitive and the canonicality premises `BC` `TC` `hSig` `hst` `R0` are
jointly satisfiable at one concrete block. The transaction-side hypotheses hold vacuously here
(no transactions, nothing matured or released); it does not discharge them for arbitrary blocks.
Spliced after `RefChainBlock` with `import Specie.Block.ClassComplete` prepended;
not built by `lake`.
-/
set_option maxHeartbeats 8000000

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel Specie.PermEval Specie.DigEval Specie.PowEval Specie.BridgeEval
open Specie.RingModel (RingM ringRootM ringStepM ringPopM slotOf)
open Specie.RefChainChainFixture Specie.RefChainPrim Specie.RefChainNative

namespace Specie.RefChainComplete

abbrev B := Specie.RefChainDecode.b2BodyC

theorem b_txs : B.txs = [] := Specie.RefChainBlock.b2_body_shape.1
theorem b_matured : B.matured = [] := Specie.RefChainBlock.b2_body_shape.2.1
theorem b_releases : B.releases = [] := Specie.RefChainBlock.b2_body_shape.2.2.1

/-- The all-zero selector record: every lane is 0 or false. -/
def rest0 : Specie.Gen.WitnessBool.SelData := by
  constructor <;> intros <;> first | exact (0 : Int) | exact false | exact 0

def A0 : Specie.Gen.PubOfBlock.PubAux :=
  { msgDigest := ZERO, feeDigest := ZERO, bridgeOpDigest := ZERO, parentPayloadLen := 0, parentLoad := 0, network := fun _ => 0 }

theorem b_F : Specie.Block.ClassShape.CapacityFormula H := by
  constructor
  intro ncb tin tout nv2 nv3 nm nr
  show ((blockCapacityLoadN ncb tin tout nv2 nv3 nm nr : Nat) : Int) = _
  simp only [blockCapacityLoadN, blockSegs, SEG_PER_SIG_EQUIV]
  push_cast
  rfl

theorem b_hnz : ∀ (k : Nat) (tx : Tx Sg), B.txs[k]? = some tx → ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO := by
  intro k tx h; rw [b_txs] at h; simp at h
theorem b_hu32 : ∀ (k : Nat) (tx : Tx Sg), B.txs[k]? = some tx → tx.expiry ≤ 4294967295 := by
  intro k tx h; rw [b_txs] at h; simp at h

theorem b_owner : ∀ c ∈ B.coinbase, ∀ i : Fin 12, 0 ≤ c.owner i ∧ c.owner i < 2130706433 := by decide +kernel

theorem b_hBC : Specie.Machines.SelCanon.CommitRows.BodyCanon H B := by
  obtain ⟨c0, h0⟩ := List.length_eq_one_iff.1 Specie.RefChainBlock.b2_body_shape.2.2.2
  have hamt : c0.amount = 50000000 := by
    have := Specie.RefChainBlock.b2_amount_is_the_rule
    rw [h0] at this
    simp at this
    rw [this]; decide
  have hsalt : c0.salt = H.coinbaseSalt 2 0 := Specie.RefChainBlock.b2_salt_is_the_rule 0 c0 (by rw [h0]; simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [h0] at hc
    have hc' : c = c0 := by simpa using hc
    subst hc'
    refine ⟨fun i => b_owner c (by rw [h0]; simp) i, ?_, ?_, ?_⟩
    · rw [hsalt]; exact Specie.Machines.SelCanon.CommitRows.wcanon_PZ _ _
    · rw [hamt]; norm_num
    · rw [hamt]; norm_num
  · intro tx ht; rw [b_txs] at ht; simp at ht
  · intro tx ht; rw [b_txs] at ht; simp at ht
  · intro tx ht; rw [b_txs] at ht; simp at ht
  · intro tx ht; rw [b_txs] at ht; simp at ht
  · intro m hm; rw [b_matured] at hm; simp at hm
  · intro r hr; rw [b_releases] at hr; simp at hr
theorem b_hTC : Specie.Machines.SelCanon.BlockRecord.TxCn B := ⟨fun tx ht => by rw [b_txs] at ht; simp at ht⟩

theorem b_sigs : Specie.Machines.SigLanes.sigsOf (id : Sg → Specie.Protocol.SigVerifyInst.SigWitness) B = [] := by
  simp [Specie.Machines.SigLanes.sigsOf, b_txs]

theorem b_hSig : Specie.Machines.SelCanon.LayeredRest.SigCn (Specie.Machines.SigLanes.sigsOf (id : Sg → Specie.Protocol.SigVerifyInst.SigWitness) B) := by
  rw [b_sigs]; intro s hs; simp at hs

theorem b_hleaf : ∀ r, 0 ≤ (Specie.Machines.SigLanes.sigAt (Specie.Machines.SigLanes.sigsOf (id : Sg → Specie.Protocol.SigVerifyInst.SigWitness) B) r).leafIndex ∧
    (Specie.Machines.SigLanes.sigAt (Specie.Machines.SigLanes.sigsOf (id : Sg → Specie.Protocol.SigVerifyInst.SigWitness) B) r).leafIndex < 2 ^ 16 := by
  intro r
  have := (Specie.Machines.SelCanon.LayeredRest.sigAt_cn b_hSig r).2
  exact ⟨this.1, by have := this.2; norm_num at this ⊢; omega⟩

theorem b_hst : Specie.Machines.SelCanon.RailLanes.SCan emptyState := fun _ => Specie.Machines.SelCanon.CommitRows.wcanon_ZERO

theorem b_R0 : Specie.Machines.SelCanon.BlockRecord.RestCn rest0 := by
  constructor <;> intros <;> simp [rest0, Specie.Machines.SelCanon.CommitRows.Cn]

theorem b_hmat2 : B.matured.length ≤ 2 := by rw [b_matured]; simp

theorem b_hring : Specie.Machines.MaturedKnown.RingKnown H (ringPopM 7) (Specie.RefChainParent.ctx2 Specie.Machines.BridgeModel.genesisBridge).ring := by
  intro ht w hw
  simp only [Specie.RefChainParent.ctx2, Specie.RingModel.ringPopM, Specie.RefChainRingTwin.ring1, Specie.RefChainRingTwin.ringG] at hw
  split_ifs at hw
  · simp at hw; exact ⟨Specie.RefChainRingTwin.cb1, hw.symm⟩
  · simp at hw

theorem b_opSpecs : Specie.Protocol.ExecLink.opSpecs H B = [] := by
  simp [Specie.Protocol.ExecLink.opSpecs, b_matured, b_txs, b_releases]

theorem b_hfree : ∀ j, ∃ i, i < 2 ^ 30 ∧ Specie.Machines.WitnessFold.liveBefore H B emptyState j i = ZERO := by
  intro j
  refine ⟨0, by norm_num, ?_⟩
  simp [Specie.Machines.WitnessFold.liveBefore, b_opSpecs, emptyState]
theorem b_hpay : H.payloadLen B.words = 13 + (1 + (if 2 ≤ B.coinbase.length then 1 else 0)) * 56
      + (B.txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))).sum + 152 * (B.releases.length : Int) := by
  rw [b_txs, b_releases]
  decide +kernel
theorem b_hpr : Specie.Block.ClassComplete.PubRangePremises H (Specie.RefChainParent.ctx2 Specie.Machines.BridgeModel.genesisBridge).parent
    (Specie.RefChainParent.ctx2 Specie.Machines.BridgeModel.genesisBridge).parentBody B A0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i; show 0 ≤ Specie.Gen.PubOfBlock.lb ZERO i ∧ Specie.Gen.PubOfBlock.lb ZERO i < 2130706433
    unfold Specie.Gen.PubOfBlock.lb; split_ifs <;> simp [ZERO]
theorem b_hB : Specie.Machines.DecodeRefinement.BodyRanges B := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro tx ht; rw [b_txs] at ht; simp at ht
  · intro m hm; rw [b_matured] at hm; simp at hm
  · intro r hr; rw [b_releases] at hr; simp at hr
  · rw [b_txs]; norm_num
  · intro r hr; rw [b_releases] at hr; simp at hr
theorem b_specs : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (Specie.Machines.WitnessSel.segSpecsOf H B)[j]? = some a → a.op = 1 := by
  intro j a ha
  simp only [Specie.Machines.WitnessSel.segSpecsOf, b_opSpecs, List.append_nil] at ha
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? ha)
  rfl

theorem b_hmat0 : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (Specie.Machines.WitnessSel.segSpecsOf H B)[j]? = some a → a.op = 2 →
    ∃ aw ow sl : Word, (∃ amt, aw = amountWord amt) ∧ a.right = H.P (H.P aw ow) sl
      ∧ (∀ l, l < 24 → rest0.dINO (j * Specie.Block.ClassShape.classH) l = if l < 12 then Specie.Machines.WitnessSel.wlimb aw l else Specie.Machines.WitnessSel.wlimb ow (l - 12))
      ∧ (∀ l, l < 24 → rest0.dINO (j * Specie.Block.ClassShape.classH + 1) l = if l < 12 then Specie.Machines.WitnessSel.wlimb (H.P aw ow) l else Specie.Machines.WitnessSel.wlimb sl (l - 12)) := by
  intro j a ha h2
  have := b_specs j a ha
  omega
theorem b_hmatR0 : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (Specie.Machines.WitnessSel.segSpecsOf H B)[j]? = some a → a.op = 2 →
    0 ≤ rest0.dINO (j * Specie.Block.ClassShape.classH) 1 ∧ rest0.dINO (j * Specie.Block.ClassShape.classH) 1 < 65536 := by
  intro j a ha h2
  have := b_specs j a ha
  omega

/-- Completeness instantiated at block 2 under the production parameters. -/
noncomputable def completeness_b2 (SigVerify : Word → Word → Sg → Prop)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (hsv : ∀ owner m (sig : Sg), ¬ SigVerify owner m sig)
    (preG : List Nat) (hpreG : powPreimage gRaw = some preG)
    (hhashG : Specie.Machines.Blake3.blake3Chunk preG = genesisId)
    (pre1 : List Nat) (hpre1 : powPreimage b1Raw = some pre1)
    (hhash1 : Specie.Machines.Blake3.blake3Chunk pre1 = b1Id)
    (d : Word) (hd : powDigest b2Raw = some d) (hdig : powDigestBytes d = b2Dig)
    (hstate : powDigestBytesA (Specie.RefChainStateTwin.levelUpA 30 (toA12 ZERO)) = stateRoot)
    (hring1 : powDigestBytesA (Specie.RefChainRingTwin.subR Specie.RefChainRingTwin.leafA1 [slotOf 7 1] 7 0) = ringRootB1)
    (hring2 : powDigestBytesA
      (Specie.RefChainRingTwin.subR Specie.RefChainRingTwin.leafA2 [slotOf 7 1, slotOf 7 2] 7 0) = ringRootB2)
    (hcbexec : powDigestBytesA (Specie.RefChainRingTwin.commitA Specie.RefChainRingTwin.cb2 2)
      ≠ List.replicate 48 0)
    (hbexec : powDigestBytesA (bridgeRootA Specie.RefChainRingTwin.QB
        (registryRootS Specie.RefChainRingTwin.QB [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
        (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = b1Raw.bridgeRoot) :=
  Specie.Block.ClassComplete.modPremises_of_valid b_F rfl (by decide)
    (Specie.RefChainBlock.validBlock_at_Qprod SigVerify ReleaseAccepted preG hpreG hhashG pre1 hpre1 hhash1 d hd hdig hstate hring1 hring2 hcbexec hbexec)
    A0 0 0 0 rest0 (fun _ _ => rfl) b_hB (fun _ _ => rfl) b_hmat0 b_hfree (fun _ => rfl) (by decide) b_hnz rfl rfl rfl ⟨rfl, rfl⟩ b_hu32
    (by decide) (by decide) (by decide) (by decide) (by decide) b_hmat2 b_hpay b_hpr ⟨by decide, by decide⟩ Specie.RefChainPrim.formulas rfl b_hmatR0
    id b_hleaf rfl (by decide) (by decide) rfl b_hring (fun o m s h => absurd h (hsv o m s)) b_hBC b_hTC b_hSig b_hst b_R0

#print axioms completeness_b2

end Specie.RefChainComplete
