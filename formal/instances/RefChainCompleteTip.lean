import Specie.Block.ClassComplete
/-
**THE COMPLETENESS THEOREM AT THE TRANSACTION-BEARING TIP.** `Specie.Block.ClassComplete.modPremises_of_valid` applied to
`RefChainUniform.valid_block_130`, the tip's `ValidBlock` over a real spend, at the production parameter record.

Closed here, with no `sorry` and the standard axioms only: the pins and formulas, the parent and own block-load
and payload-length ranges (on `Htx`, whose `payloadLen` goes through the transaction-capable decoder), `hfree`,
`hSig`, `hst`, `BC`, `TC`, `hB`, `hnz`, `hu32`, `hleaf`, and, from the matured coin's canonical preimage,
`rest0` / `hmat0` / `hmatR0` / `R0` (`MaturedRest`, general in the body) and `hring_known`. `hsw` is the general
`Specie.Block.NativeReconstructed.reconstructed_of_native`.

WHAT IT ASSUMES, and where the evidence is. `completeFacts130` (a decidable bundle on the decoded tip),
`coinsCheckB` (heights 1..129: one coinbase, its pushed commitment is the exported one, its coin is canonical) and
the 128-slot `ringAt 130 = tipRing` comparison are EXECUTED by `ci/lean/validate_refchain_tip.sh` on the real values,
where `completeness_130_at` is applied. The auxiliary public data is universal in `completeness_130`.

WHAT IT DOES NOT SHOW. That `BC` `TC` `hSig` `hst` `R0` hold of every valid block: it shows the premise set is
jointly satisfiable at this block, with the transaction-side premises carrying real content.
-/


set_option maxHeartbeats 4000000



-- `Specie.Block.NativeReconstructed` (a native verification is a reconstructed one) and `Specie.Machines.MaturedRest` (the
-- matured coins' rest-lane record) were proved HERE and are now corpus modules `Specie/Block.NativeReconstructed.lean`
-- and `Specie/Machines.MaturedRest.lean`, unchanged, so that a general theorem can use them (`lake build` does not
-- compile `formal/instances`). The tip lane's import prelude names both.


namespace Specie.RefChainCompleteTip

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel Specie.PermEval Specie.DigEval Specie.PowEval Specie.BridgeEval
open Specie.RingModel (RingM ringRootM ringStepM ringPopM slotOf)
open Specie.RefChainChainFixture Specie.RefChainPrim Specie.RefChainNative
open Specie.Machines.BaseDigits Specie.Machines.DigitExtraction

theorem t_F : Specie.Block.ClassShape.CapacityFormula (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) := by
  constructor
  intro ncb tin tout nv2 nv3 nm nr
  show ((blockCapacityLoadN ncb tin tout nv2 nv3 nm nr : Nat) : Int) = _
  simp only [blockCapacityLoadN, blockSegs, SEG_PER_SIG_EQUIV]
  push_cast
  rfl

theorem foldl_specStep_off (i : Nat) :
    ∀ (l : List Specie.Protocol.ExecLink.OpSpec), (∀ a ∈ l, a.slot ≠ i) → ∀ s : State,
      (l.foldl Specie.Protocol.ExecLink.specStep s) i = s i := by
  intro l
  induction l with
  | nil => intro _ s; rfl
  | cons a l ih =>
    intro h s
    rw [List.foldl_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have ha := h a List.mem_cons_self
    unfold Specie.Protocol.ExecLink.specStep
    split_ifs
    · unfold State.clear; rw [if_neg (Ne.symm ha)]
    · unfold State.write; rw [if_neg (Ne.symm ha)]
    · rfl

theorem ringAt_known (H : Prim)
    (hcoins : ∀ i, 1 ≤ i → i < 130 → ∃ c, Specie.Machines.MaturedRest.CanonCoin c ∧ commit H c = Specie.RefChainUniform.cbCommitAt i) :
    ∀ n, 1 ≤ n → n ≤ 130 → ∀ k, ∀ w ∈ Specie.RefChainUniform.ringAt n k,
      ∃ c, Specie.Machines.MaturedRest.CanonCoin c ∧ commit H c = w := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hn k w hw
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Specie.RefChainUniform.ringAt] at hw
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hdef : Specie.RefChainUniform.ringAt (m' + 1 + 1) = Specie.Block.BlockComposition.ringNext 7
          (Specie.RefChainUniform.ringAt (m' + 1)) ((m' + 1 : Nat) : Int) [Specie.RefChainUniform.cbCommitAt (m' + 1)] := rfl
      rw [hdef] at hw
      unfold Specie.Block.BlockComposition.ringNext at hw
      split_ifs at hw
      · simp only [List.mem_singleton] at hw
        subst hw
        exact hcoins (m' + 1) (by omega) (by omega)
      · exact ih (by omega) (by omega) k w hw

instance (w : Word) : Decidable (Specie.Machines.SelCanon.CommitRows.WCanon w) := by
  unfold Specie.Machines.SelCanon.CommitRows.WCanon; infer_instance

instance (c : Coin) : Decidable (Specie.Machines.MaturedRest.CanonCoin c) := by
  unfold Specie.Machines.MaturedRest.CanonCoin; infer_instance

instance (x : Int) : Decidable (Specie.Machines.FieldCollision.Canon x) := by
  unfold Specie.Machines.FieldCollision.Canon; infer_instance

/-- a coin's owner is canonical and its amount is a 32-bit value. The SALT is deliberately absent: a coinbase salt is
    `PZ` of the height, and deciding its canonicality at run time evaluates the functional reference Poseidon,
    which is far too slow (it ran 30+ minutes on one coin). Its canonicality is symbolic (`coinbaseSalt_canon`). -/
def CanonOwnAmt (c : Coin) : Prop :=
  Specie.Machines.SelCanon.CommitRows.WCanon c.owner ∧ 0 ≤ c.amount ∧ c.amount ≤ 4294967295

instance (c : Coin) : Decidable (CanonOwnAmt c) := by
  unfold CanonOwnAmt; infer_instance

theorem coinbaseSalt_canon (ht : Int) (k : Nat) :
    Specie.Machines.SelCanon.CommitRows.WCanon (Specie.RefChainPrim.H.coinbaseSalt ht k) := by
  have h : Specie.RefChainPrim.H.coinbaseSalt ht k
      = Specie.Poseidon2.PZ (fun i => if i.val = 0 then ht else 0) (Specie.Machines.BlockPermLift.indexW k) := rfl
  rw [h]; exact Specie.Machines.SelCanon.CommitRows.wcanon_PZ _ _

/-- **the executed form of `hcoins`**: for every height 1..129 the body decodes to one coinbase, its pushed
    commitment IS the exported one (`ringPushMatchesAt`), and its coin is canonical. Heights 1..128 are the
    sweep's own `ringPushMatchesAt`; this is the same comparison with the canonicality of the coin added, and
    height 129. -/
def coinsCheckB : Bool := (List.range 129).all (fun j =>
  match Specie.RefChainUniform.decAt (j + 1) with
  | some d => decide (d.coinbase.length = 1)
      && decide (Specie.RefChainUniform.ringPushMatchesAt (j + 1) d)
      && decide (CanonOwnAmt (Specie.RefChainUniform.cbCoinAt (j + 1) d))
  | none => false)

theorem hcoins_of_check (h : coinsCheckB = true) :
    ∀ i, 1 ≤ i → i < 130 → ∃ c, Specie.Machines.MaturedRest.CanonCoin c
      ∧ commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) c = Specie.RefChainUniform.cbCommitAt i := by
  intro i hi1 hi2
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj := (List.all_eq_true.1 h) j (List.mem_range.2 (by omega))
  revert hj
  cases hd : Specie.RefChainUniform.decAt (j + 1) with
  | none => intro hj; simp at hj
  | some d =>
    intro hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨⟨-, hpush⟩, hcan⟩ := hj
    obtain ⟨ho, ha0, ha1⟩ := hcan
    exact ⟨Specie.RefChainUniform.cbCoinAt (j + 1) d,
      ⟨ho, coinbaseSalt_canon ((j + 1 : Nat) : Int) 0, ha0, ha1⟩,
      Specie.RefChainUniform.cb_commit_is_exported (j + 1) d hpush⟩

/-- the zero auxiliary public data: its fee digest is canonical -/
def zeroAux : Specie.Gen.PubOfBlock.PubAux :=
  { msgDigest := ZERO, feeDigest := ZERO, bridgeOpDigest := ZERO, parentPayloadLen := 0, parentLoad := 0,
    network := fun _ => 0 }

theorem zeroAux_cw : Specie.Block.PubCanonProof.CW zeroAux.feeDigest := by
  intro i
  show 0 ≤ Specie.Gen.PubOfBlock.lb ZERO i ∧ Specie.Gen.PubOfBlock.lb ZERO i < 2130706433
  unfold Specie.Gen.PubOfBlock.lb
  split_ifs <;> simp [ZERO]

/-- `Htx`'s payload length, general in the words (so nothing is evaluated) -/
theorem htx_payloadLen (ws : List Word) :
    (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadLen ws =
      match Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H ws with
      | none => 0
      | some d => Specie.Block.BodyWireDecode.payloadVbytesOf d := rfl

theorem t_formulas : Specie.Block.BlockComposition.ProtocolFormulas (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) := by
  have f := Specie.RefChainPrim.formulas
  constructor <;> first
    | exact f.realizedFee_def | exact f.baseFeeNext_def | exact f.blockLoad_nonneg
    | exact f.vsize_v1 | exact f.vsize_v2 | exact f.vsize_v3 | exact f.emission_def
    | exact f.coinbaseSalt_def | exact f.secFee_def
    | (intro w; rw [htx_payloadLen]
       cases Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H w with
       | none => exact le_refl _
       | some d => exact Specie.RefChainPrim.payloadVbytesOf_nonneg d)

theorem t_hfree {d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    {tx : Tx Specie.Protocol.SigVerifyInst.SigWitness} {i0 : Input Specie.Protocol.SigVerifyInst.SigWitness}
    {o1 o2 : Specie.Protocol.Output} {mc : Word} {ms : Nat}
    (htxb : (Specie.RefChainTip.tipBodyOf d).txs = [tx]) (hrelb : (Specie.RefChainTip.tipBodyOf d).releases = [])
    (hmat : (Specie.RefChainTip.tipBodyOf d).matured = [(mc, ms)])
    (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1, o2]) (hspend : tx.kind = Kind.spend)
    (hislot : i0.slot = Specie.RefChainTip.tipInSlot) :
    ∀ j, ∃ i, i < 2 ^ 30 ∧ Specie.Machines.WitnessFold.liveBefore (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.RefChainTip.tipBodyOf d) Specie.RefChainTip.tipState j i = ZERO := by
  have hslots : ∀ a ∈ Specie.Protocol.ExecLink.opSpecs (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) (Specie.RefChainTip.tipBodyOf d),
      a.slot = ms ∨ a.slot = i0.slot ∨ a.slot = o1.slot ∨ a.slot = o2.slot := by
    intro a ha
    simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      hmat, hrelb, htxb] at ha
    rcases ha with (⟨m, hm, rfl⟩ | ⟨k, hk, hka⟩) | ⟨r, hr, rfl⟩
    · simp only [List.mem_singleton] at hm; subst hm; left; rfl
    · have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hka
      simp [Specie.Protocol.ExecLink.txSpecs, hin, hout, hspend] at hka
      rcases hka with rfl | rfl | rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
    · simp at hr
  intro j
  obtain ⟨i, hi5, hi⟩ : ∃ i, i < 5 ∧ i ≠ ms ∧ i ≠ i0.slot ∧ i ≠ o1.slot ∧ i ≠ o2.slot := by
    by_contra hcon
    push_neg at hcon
    have h0 := hcon 0 (by norm_num); have h1 := hcon 1 (by norm_num); have h2 := hcon 2 (by norm_num)
    have h3 := hcon 3 (by norm_num); have h4 := hcon 4 (by norm_num)
    omega
  refine ⟨i, by omega, ?_⟩
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hi
  unfold Specie.Machines.WitnessFold.liveBefore
  rw [foldl_specStep_off i _ ?_]
  · unfold Specie.RefChainTip.tipState State.write
    rw [if_neg (by rw [← hislot] at *; intro h; exact hi2 h)]
  · intro a ha
    have ha' := List.mem_of_mem_take ha
    rcases hslots a ha' with h | h | h | h <;> (rw [h]; omega)

/-- **the executed facts `completeness_130` assumes about the decoded tip**, as ONE decidable bundle the tip
    lane's driver evaluates on the real values -/
def completeFacts130 (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat) : Prop :=
  tx.expiry ≤ 4294967295
  ∧ Specie.RefChainTip.tipInCommit ≠ ZERO
  ∧ (∀ c ∈ (Specie.RefChainTip.tipBodyOf d).coinbase, Specie.Machines.SelCanon.CommitRows.WCanon c.owner
      ∧ 0 ≤ c.amount ∧ c.amount ≤ 4294967295)
  ∧ (∀ c ∈ [i0.coin, o1.coin, o2.coin], Specie.Machines.SelCanon.CommitRows.WCanon c.owner ∧ Specie.Machines.SelCanon.CommitRows.WCanon c.salt)
  ∧ ms < 1073741824
  ∧ Specie.Machines.SelCanon.CommitRows.WCanon mc
  ∧ (pd.txs.length = 0 ∧ pd.coinbase.length = 1)
  ∧ (∀ w ∈ i0.sig.words, Specie.Machines.FieldCollision.Canon w)

instance (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness) (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat) :
    Decidable (completeFacts130 d pd tx i0 o1 o2 mc ms) := by
  unfold completeFacts130; infer_instance

noncomputable def completeness_130
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hd : Specie.RefChainTip.tipDecoded = some d)
    (hpd : Specie.RefChainTip.parentDecoded = some pd)
    (htx : d.txs = [tx]) (hrel : d.releases = [])
    (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1, o2])
    (hmat : (Specie.RefChainTip.tipBodyOf d).matured = [(mc, ms)])
    (hspend : tx.kind = Kind.spend) (hislot : i0.slot = Specie.RefChainTip.tipInSlot)
    (F : Specie.RefChainUniform.facts130 d pd) (T : Specie.RefChainUniform.txFacts130 tx i0)
    (hpow : Specie.RefChainTip.powOkB = true)
    (hps : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hpr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hrr : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA d)
             = (Specie.RefChainChain.rawAt 130).ringRoot)
    (hsr : powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot ms
             (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
           = (Specie.RefChainChain.rawAt 130).stateRoot)
    (hex : powDigestBytesA (Specie.RefChainTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
             (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
             (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainChain.rawAt 130).executionRoot)
    (hexp : tx.expiry ≤ 4294967295) (hnzc : Specie.RefChainTip.tipInCommit ≠ ZERO)
    (hcbC0 : ∀ c ∈ (Specie.RefChainTip.tipBodyOf d).coinbase, Specie.Machines.SelCanon.CommitRows.WCanon c.owner
      ∧ 0 ≤ c.amount ∧ c.amount ≤ 4294967295)
    (hcoinC : ∀ c ∈ [i0.coin, o1.coin, o2.coin], Specie.Machines.SelCanon.CommitRows.WCanon c.owner ∧ Specie.Machines.SelCanon.CommitRows.WCanon c.salt)
    (hms : ms < 1073741824) (hmcC : Specie.Machines.SelCanon.CommitRows.WCanon mc)
    (A0 : Specie.Gen.PubOfBlock.PubAux) (pl ld sel : Nat) (hA0 : Specie.Block.PubCanonProof.CW A0.feeDigest)
    (hpdshape : pd.txs.length = 0 ∧ pd.coinbase.length = 1)
    (hcoins : ∀ i, 1 ≤ i → i < 130 → ∃ c, Specie.Machines.MaturedRest.CanonCoin c
      ∧ commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) c = Specie.RefChainUniform.cbCommitAt i)
    (hring130 : Specie.RefChainUniform.ringAt130_eq_tipRingB = true)
    (hwordsC : ∀ w ∈ i0.sig.words, Specie.Machines.FieldCollision.Canon w)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainChain.rawAt 130).bridgeRoot) := by
  have V := Specie.RefChainUniform.valid_block_130 ReleaseAccepted d pd tx i0 o1 o2 mc ms hd hpd htx hrel hin hout hmat
    hspend hislot F T hpow hps hpr hrr hsr hex hbr
  have htxb : (Specie.RefChainTip.tipBodyOf d).txs = [tx] := by show d.txs = [tx]; exact htx
  have hsigs : Specie.Machines.SigLanes.sigsOf (id : Specie.Protocol.SigVerifyInst.SigWitness → Specie.Protocol.SigVerifyInst.SigWitness)
      (Specie.RefChainTip.tipBodyOf d) = [i0.sig] := by
    simp [Specie.Machines.SigLanes.sigsOf, htxb, hin]
  have hcanC : Specie.Machines.SelCanon.CommitRows.WCanon Specie.RefChainTip.tipInCommit := by
    intro j; revert j; decide +kernel
  have hst : Specie.Machines.SelCanon.RailLanes.SCan Specie.RefChainTip.tipState := by
    intro i
    unfold Specie.RefChainTip.tipState State.write
    split_ifs
    · exact hcanC
    · exact Specie.Machines.SelCanon.CommitRows.wcanon_ZERO
  have hSig : Specie.Machines.SelCanon.LayeredRest.SigCn (Specie.Machines.SigLanes.sigsOf
      (id : Specie.Protocol.SigVerifyInst.SigWitness → Specie.Protocol.SigVerifyInst.SigWitness) (Specie.RefChainTip.tipBodyOf d)) := by
    rw [hsigs]
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    obtain ⟨-, -, hcan, -, -, hidx, -, -, -⟩ := T
    obtain ⟨hsg, hsb, hkp, hkpx⟩ := hcan
    refine ⟨⟨?_, hsb, hkp, hkpx, hwordsC⟩, hidx.1, ?_⟩
    · intro n hn j; exact hsg n hn j
    · have := hidx.2; norm_num at this ⊢; omega
  have hleaf : ∀ r, 0 ≤ (Specie.Machines.SigLanes.sigAt (Specie.Machines.SigLanes.sigsOf
        (id : Specie.Protocol.SigVerifyInst.SigWitness → Specie.Protocol.SigVerifyInst.SigWitness) (Specie.RefChainTip.tipBodyOf d)) r).leafIndex
      ∧ (Specie.Machines.SigLanes.sigAt (Specie.Machines.SigLanes.sigsOf
        (id : Specie.Protocol.SigVerifyInst.SigWitness → Specie.Protocol.SigVerifyInst.SigWitness) (Specie.RefChainTip.tipBodyOf d)) r).leafIndex < 2 ^ 16 := by
    intro r
    have := (Specie.Machines.SelCanon.LayeredRest.sigAt_cn hSig r).2
    exact ⟨this.1, by have := this.2; norm_num at this ⊢; omega⟩
  have hu32 : ∀ (k : Nat) (t : Tx Specie.Protocol.SigVerifyInst.SigWitness), (Specie.RefChainTip.tipBodyOf d).txs[k]? = some t →
      t.expiry ≤ 4294967295 := by
    intro k t h
    rw [htxb] at h
    cases k with
    | zero => simp at h; subst h; exact hexp
    | succ k => simp at h
  have hnz : ∀ (k : Nat) (t : Tx Specie.Protocol.SigVerifyInst.SigWitness), (Specie.RefChainTip.tipBodyOf d).txs[k]? = some t →
      ∀ i ∈ t.inputs, commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) i.coin ≠ ZERO := by
    intro k t h i hi
    rw [htxb] at h
    cases k with
    | zero =>
      have ht : tx = t := by simpa using h
      have hi' : i = i0 := by rw [← ht, hin] at hi; simpa using hi
      have hv := (V.txs 0 t (by rw [htxb]; simp [ht])).inputs_exist i (by rw [← ht, hin]; simp [hi'])
      rw [← hv, hi', hislot]
      simp [Specie.RefChainTip.tipState, State.write]
      exact hnzc
    | succ k => simp at h
  have T1 := T.1
  have hTC : Specie.Machines.SelCanon.BlockRecord.TxCn (Specie.RefChainTip.tipBodyOf d) := by
    refine ⟨fun t ht => ?_⟩
    rw [htxb] at ht
    simp only [List.mem_singleton] at ht
    subst ht
    obtain ⟨⟨-, hi1⟩, ⟨-, ho1⟩, ⟨he0, -⟩, ⟨-, -, hf0, hf1, -⟩, -⟩ := T1
    exact ⟨hi1, ho1, hf0, hf1, by omega, hexp⟩
  have hB : Specie.Machines.DecodeRefinement.BodyRanges (Specie.RefChainTip.tipBodyOf d) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [htxb] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      obtain ⟨-, -, -, ⟨hia, hoa, -, -, -⟩, -, ⟨his, hos⟩, -⟩ := T1
      refine ⟨?_, ?_⟩
      · intro inp hinp
        have hinp' := hinp
        rw [hin] at hinp'
        simp only [List.mem_singleton] at hinp'
        subst hinp'
        have hc := hcoinC inp.coin (by simp)
        exact ⟨hia inp hinp, hc.1, hc.2, his inp hinp⟩
      · intro o ho
        have ho' := ho
        rw [hout] at ho'
        have hc := hcoinC o.coin (by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho' ⊢
          rcases ho' with rfl | rfl <;> simp)
        exact ⟨hoa o ho, hc.1, hc.2, hos o ho⟩
    · intro m hm
      rw [hmat] at hm
      simp only [List.mem_singleton] at hm
      subst hm; exact hms
    · intro r hr
      have : (Specie.RefChainTip.tipBodyOf d).releases = [] := by show d.releases = []; exact hrel
      rw [this] at hr; simp at hr
    · rw [htxb]; norm_num
    · intro r hr; have e : (Specie.RefChainTip.tipBodyOf d).releases = [] := hrel; rw [e] at hr; simp at hr
  have hcbC : ∀ c ∈ (Specie.RefChainTip.tipBodyOf d).coinbase, Specie.Machines.SelCanon.CommitRows.WCanon c.owner
      ∧ Specie.Machines.SelCanon.CommitRows.WCanon c.salt ∧ 0 ≤ c.amount ∧ c.amount ≤ 4294967295 := by
    intro c hc
    have h3 := hcbC0 c hc
    simp only [Specie.RefChainTip.tipBodyOf, Specie.RefChainTip.bodyOfDecodedMatured, List.mem_map, List.mem_range] at hc
    obtain ⟨k, -, rfl⟩ := hc
    exact ⟨h3.1, coinbaseSalt_canon _ _, h3.2.1, h3.2.2⟩
  have hBC : Specie.Machines.SelCanon.CommitRows.BodyCanon (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) (Specie.RefChainTip.tipBodyOf d) := by
    have hrelb : (Specie.RefChainTip.tipBodyOf d).releases = [] := by show d.releases = []; exact hrel
    refine ⟨hcbC, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht i hi
      rw [htxb] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      obtain ⟨-, -, -, ⟨hia, -, -, -, -⟩, -⟩ := T1
      rw [hin] at hi
      simp only [List.mem_singleton] at hi
      subst hi
      have hc := hcoinC i.coin (by simp)
      have ha := hia i (by rw [hin]; simp)
      exact ⟨hc.1, hc.2, ha.1, ha.2⟩
    · intro t ht o ho
      rw [htxb] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      obtain ⟨-, -, -, ⟨-, hoa, -, -, -⟩, -⟩ := T1
      have hc := hcoinC o.coin (by
        rw [hout] at ho
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho ⊢
        rcases ho with rfl | rfl <;> simp)
      have ha := hoa o ho
      exact ⟨hc.1, hc.2, ha.1, ha.2⟩
    · intro t ht a cid mc' hk
      rw [htxb] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      rw [hspend] at hk; cases hk
    · intro t ht cid p hk
      rw [htxb] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      rw [hspend] at hk; cases hk
    · intro m hm
      rw [hmat] at hm
      simp only [List.mem_singleton] at hm
      subst hm; exact hmcC
    · intro r hr; rw [hrelb] at hr; simp at hr
  have hrelb : (Specie.RefChainTip.tipBodyOf d).releases = [] := by show d.releases = []; exact hrel
  have hcb1 : (Specie.RefChainTip.tipBodyOf d).coinbase.length = 1 := by
    have h1 : d.coinbase.length = 1 := F.1.1
    show ((List.range d.coinbase.length).map _).length = 1
    simp [h1]
  have hpay : (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadLen (Specie.RefChainTip.tipBodyOf d).words
      = 13 + (1 + (if 2 ≤ (Specie.RefChainTip.tipBodyOf d).coinbase.length then 1 else 0)) * 56
        + ((Specie.RefChainTip.tipBodyOf d).txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0)
            + 200 * (if tx.kind.version = 3 then 1 else 0)
            + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))).sum
        + 152 * ((Specie.RefChainTip.tipBodyOf d).releases.length : Int) := by
    have hdec : Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H Specie.RefChainTip.tipWords
        = some d := hd
    have hw : (Specie.RefChainTip.tipBodyOf d).words = Specie.RefChainTip.tipWords := rfl
    rw [htx_payloadLen, hw, hdec]
    have h1 : d.coinbase.length = 1 := F.1.1
    rw [hcb1, htxb, hrelb]
    simp only [Specie.Block.BodyWireDecode.payloadVbytesOf, htx, hrel, h1, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_nil, Specie.Block.BodyWireDecode.vsizeOf]
    push_cast
    split_ifs <;> first | (exfalso; omega) | ring
  have hpr' : Specie.Block.ClassComplete.PubRangePremises (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.RefChainUniform.ctx130 (Specie.RefChainBlock129.body129 pd)).parent
      (Specie.RefChainUniform.ctx130 (Specie.RefChainBlock129.body129 pd)).parentBody (Specie.RefChainTip.tipBodyOf d) A0 := by
    refine ⟨?_, ?_, ?_, ?_, hA0⟩
    · show (Specie.RefChainChain.hdrOf 129).baseFee ≤ 4294967295
      decide
    · show (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadLen Specie.RefChainTip.parentWords < 2130706433
      decide +kernel
    · obtain ⟨hpt0, hpc⟩ := hpdshape
      have hpt : pd.txs = [] := List.length_eq_zero_iff.1 hpt0
      have hcb : (Specie.RefChainBlock129.body129 pd).coinbase.length = 1 := by
        show ((List.range pd.coinbase.length).map _).length = 1
        simp [hpc]
      have htxs : (Specie.RefChainBlock129.body129 pd).txs = [] := hpt
      have e1 : Specie.Protocol.totalInputs (Specie.RefChainBlock129.body129 pd) = 0 := by
        simp [Specie.Protocol.totalInputs, htxs]
      have e2 : Specie.Protocol.totalOutputs (Specie.RefChainBlock129.body129 pd) = 0 := by
        simp [Specie.Protocol.totalOutputs, htxs]
      have e3 : Specie.Protocol.countKind (Specie.RefChainBlock129.body129 pd) 2 = 0 := by
        simp [Specie.Protocol.countKind, htxs]
      have e4 : Specie.Protocol.countKind (Specie.RefChainBlock129.body129 pd) 3 = 0 := by
        simp [Specie.Protocol.countKind, htxs]
      have e5 : (Specie.RefChainBlock129.body129 pd).releases.length = 0 := by
        show pd.releases.length = 0
        rw [Specie.RefChainTxParse.decodeOfWordsTx_releases_nil hpd]
        rfl
      change (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).blockLoad (Specie.RefChainBlock129.body129 pd).coinbase.length (Specie.Protocol.totalInputs (Specie.RefChainBlock129.body129 pd)) (Specie.Protocol.totalOutputs (Specie.RefChainBlock129.body129 pd)) (Specie.Protocol.countKind (Specie.RefChainBlock129.body129 pd) 2) (Specie.Protocol.countKind (Specie.RefChainBlock129.body129 pd) 3) (Specie.RefChainBlock129.body129 pd).releases.length < 2130706433
      rw [hcb, e1, e2, e3, e4, e5]
      decide
    · have hv : tx.kind.version = 1 := by rw [hspend]; rfl
      have e1 : Specie.Protocol.totalInputs (Specie.RefChainTip.tipBodyOf d) = 1 := by
        simp [Specie.Protocol.totalInputs, htxb, hin]
      have e2 : Specie.Protocol.totalOutputs (Specie.RefChainTip.tipBodyOf d) = 2 := by
        simp [Specie.Protocol.totalOutputs, htxb, hout]
      have e3 : Specie.Protocol.countKind (Specie.RefChainTip.tipBodyOf d) 2 = 0 := by
        simp [Specie.Protocol.countKind, htxb, hv]
      have e4 : Specie.Protocol.countKind (Specie.RefChainTip.tipBodyOf d) 3 = 0 := by
        simp [Specie.Protocol.countKind, htxb, hv]
      have e5 : (Specie.RefChainTip.tipBodyOf d).releases.length = 0 := by
        simp [hrelb]
      change (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).blockLoad (Specie.RefChainTip.tipBodyOf d).coinbase.length (Specie.Protocol.totalInputs (Specie.RefChainTip.tipBodyOf d)) (Specie.Protocol.totalOutputs (Specie.RefChainTip.tipBodyOf d)) (Specie.Protocol.countKind (Specie.RefChainTip.tipBodyOf d) 2) (Specie.Protocol.countKind (Specie.RefChainTip.tipBodyOf d) 3) (Specie.RefChainTip.tipBodyOf d).releases.length < 2130706433
      rw [hcb1, e1, e2, e3, e4, e5]
      decide
  have hknown : ∀ k, ∀ w ∈ Specie.RefChainTip.tipRing k, ∃ c, Specie.Machines.MaturedRest.CanonCoin c
      ∧ commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) c = w := by
    intro k w hw
    rw [← Specie.RefChainUniform.ringAt130_eq_tipRing hring130] at hw
    exact ringAt_known _ hcoins 130 (by norm_num) le_rfl k w hw
  have hring : Specie.Machines.MaturedKnown.RingKnown (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) (ringPopM 7)
      (Specie.RefChainUniform.ctx130 (Specie.RefChainBlock129.body129 pd)).ring := by
    intro ht w hw
    obtain ⟨c, -, hc⟩ := hknown _ w hw
    exact ⟨c, hc⟩
  have hM : ∀ m ∈ (Specie.RefChainTip.tipBodyOf d).matured, ∃ c, Specie.Machines.MaturedRest.CanonCoin c
      ∧ commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) c = m.1 := by
    intro m hm
    have hfr := V.matured_from_ring
    rw [hmat] at hfr
    rw [hmat] at hm
    simp only [List.mem_singleton] at hm
    rw [hm]
    have hmem : mc ∈ ringPopM 7 (Specie.RefChainUniform.ctx130 (Specie.RefChainBlock129.body129 pd)).ring
        Specie.RefChainTip.tipHdr.height := by rw [← hfr]; simp
    exact hknown _ _ hmem
  exact Specie.Block.ClassComplete.modPremises_of_valid t_F rfl (by decide) V
    A0 pl ld sel (Specie.Machines.MaturedRest.matRest (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) (Specie.RefChainTip.tipBodyOf d))
    (fun _ _ => rfl) hB (fun _ _ => rfl) (Specie.Machines.MaturedRest.matRest_hmat0 _ _ hM) (t_hfree (by show d.txs = [tx]; exact htx) (by show d.releases = []; exact hrel) hmat hin hout hspend hislot) (fun _ => rfl) (by decide)
    hnz rfl rfl rfl ⟨rfl, rfl⟩ hu32
    (by decide) (by decide) (by decide) (by decide) (by show 2 ≤ (Specie.RefChainChain.hdrOf 129).baseFee; decide)
    (by rw [hmat]; simp) hpay hpr'
    ⟨by decide, by decide⟩ t_formulas rfl (Specie.Machines.MaturedRest.matRest_hmatR0 _ _ hM)
    id hleaf rfl (by decide) (by decide) rfl
    hring (fun _ _ _ h => Specie.Block.NativeReconstructed.reconstructed_of_native h) hBC hTC hSig hst
    (Specie.Machines.MaturedRest.matRest_cn _ _ (fun _ _ => rfl) hM)

/-- **`completeness_130` at the real tip, from the lane's executed evidence**: the decidable bundle, the
    `ringPushMatchesAt` + canonicality sweep, and the 128-slot ring comparison. The auxiliary public data is
    UNIVERSAL in the theorem; this instance picks the zero record, which has a canonical fee digest. -/
noncomputable def completeness_130_at
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hd : Specie.RefChainTip.tipDecoded = some d)
    (hpd : Specie.RefChainTip.parentDecoded = some pd)
    (htx : d.txs = [tx]) (hrel : d.releases = [])
    (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1, o2])
    (hmat : (Specie.RefChainTip.tipBodyOf d).matured = [(mc, ms)])
    (hspend : tx.kind = Kind.spend) (hislot : i0.slot = Specie.RefChainTip.tipInSlot)
    (F : Specie.RefChainUniform.facts130 d pd) (T : Specie.RefChainUniform.txFacts130 tx i0)
    (hpow : Specie.RefChainTip.powOkB = true)
    (hps : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hpr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hrr : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA d)
             = (Specie.RefChainChain.rawAt 130).ringRoot)
    (hsr : powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot ms
             (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
           = (Specie.RefChainChain.rawAt 130).stateRoot)
    (hex : powDigestBytesA (Specie.RefChainTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
             (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
             (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainChain.rawAt 130).executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainChain.rawAt 130).bridgeRoot)
    (CF : completeFacts130 d pd tx i0 o1 o2 mc ms) (hcc : coinsCheckB = true)
    (hr130 : Specie.RefChainUniform.ringAt130_eq_tipRingB = true) :=
  completeness_130 ReleaseAccepted d pd tx i0 o1 o2 mc ms hd hpd htx hrel hin hout hmat hspend hislot F T hpow
    hps hpr hrr hsr hex CF.1 CF.2.1 CF.2.2.1 CF.2.2.2.1 CF.2.2.2.2.1 CF.2.2.2.2.2.1 zeroAux 0 0 0 zeroAux_cw
    CF.2.2.2.2.2.2.1 (hcoins_of_check hcc) hr130 CF.2.2.2.2.2.2.2 hbr



-- ── the genesis body's shape, evaluated ──────────────────────────────────────────────────────────────────────

def genesisShapeB : Bool :=
  match Specie.RefChainUniform.decAt 0 with
  | some d => d.coinbase.isEmpty && d.txs.isEmpty && d.releases.isEmpty
  | none => false

theorem genesisShape_true : genesisShapeB = true := by decide +kernel

-- ── the formula pins of `Htx`, over the checked decoder ───────────────────────────────────────────────────────

theorem t_P1 : Specie.Block.PayloadOcc.PayloadLenFormula (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) Specie.RefChainUniform.decG := by
  intro rv words cb mat txs rel hdec
  have hb := Specie.Block.GatedDecode.base_of_checked hdec
  unfold Specie.RefChainTxParse.decodeCTx at hb
  rw [htx_payloadLen]
  cases hw : Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H words with
  | none => rw [hw] at hb; cases hb
  | some d =>
    rw [hw] at hb
    simp only [Option.map_some, Specie.CV2.Decoded.projected, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨h1, -, h3, h4⟩ := hb
    subst h1 h3 h4
    dsimp only
    unfold Specie.Block.BodyWireDecode.payloadVbytesOf
    have hmap : d.txs.map (fun t => Specie.Block.BodyWireDecode.vsizeOf t.kind.version t.inputs.length t.outputs.length)
        = d.txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
            + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) := by
      refine List.map_congr_left (fun tx _ => ?_)
      unfold Specie.Block.BodyWireDecode.vsizeOf
      split_ifs <;> omega
    rw [hmap]
    ring

theorem t_P2 : Specie.Block.PayloadOcc.LoadFormula (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) := by
  intro ncb tin tout nv2 nv3 nrel
  show ((Specie.RefChainPrim.blockLoadN ncb tin tout nv2 nv3 nrel : Nat) : Int) = _
  unfold Specie.RefChainPrim.blockLoadN Specie.RefChainPrim.blockSegs Specie.RefChainPrim.SEG_PER_SIG_EQUIV
  omega

theorem genesis_parentOcc (Tgt : Nat) (hrun : Specie.RefChainUniform.runOkB Tgt 0 128 = true)
    (hcr : Specie.HP3.Sha256CR) :
    Specie.Block.PayloadOcc.ParentOcc (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) Specie.RefChainUniform.decG
      (Specie.RefChainChain.hdrOf 0) := by
  have hP3 := Specie.RefChainPayloadBinds.hP3_of_cr hcr
  have hstep : Specie.RefChainUniform.stepOkB Tgt 0 = true := by
    unfold Specie.RefChainUniform.runOkB at hrun
    have := (List.all_eq_true.mp hrun) 0 (List.mem_range.mpr (by omega))
    simpa using this
  have hshape := genesisShape_true
  unfold Specie.RefChainUniform.stepOkB at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdec0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hgpar⟩, _⟩ := hstep
  cases hA : Specie.RefChainUniform.decAt (0 + 1) with
  | none => rw [hA] at hdec0; exact absurd hdec0 (by simp)
  | some d1 =>
    cases hB : Specie.RefChainUniform.decAt 0 with
    | none => rw [hA, hB] at hdec0; exact absurd hdec0 (by simp)
    | some pd =>
      rw [hA, hB] at hdec0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec0
      obtain ⟨hE, F⟩ := hdec0
      obtain ⟨⟨hone, hmat⟩, ⟨hc1, hc2⟩, hleaf, hpush, hver, hdiff, htime, hbf, hcba, hcbe, hsz, hcap,
              hnr, hndw, hie, hpay1, hpay0, hez, hst0, hst1, hbsame, hlink, hchain⟩ := F
      rw [Specie.RefChainUniform.bodyAtD_eq 0 pd hB] at hgpar
      have hroot := Specie.RefChainUniform.payload_at 0 pd hpay0
      have hparse := Specie.RefChainUniform.parses_at 0 pd hB
      have hgate : Specie.Block.GatedDecode.GateAt (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)
          (Specie.RefChainChain.hdrOf 0).rulesVersion (Specie.RefChainUniform.bodyAt 0 pd).words := by
        intro r hr
        rw [hparse] at hr
        cases hr
        exact Specie.Block.GatedDecode.gate_of_bodyGateB hgpar
      have hdec : Specie.RefChainUniform.decG (Specie.RefChainChain.hdrOf 0).rulesVersion (Specie.RefChainUniform.bodyAt 0 pd).words
          = some ((Specie.RefChainUniform.bodyAt 0 pd).coinbase.map (fun c => (c.amount, c.owner)),
                  (Specie.RefChainUniform.bodyAt 0 pd).matured.map (·.2), (Specie.RefChainUniform.bodyAt 0 pd).txs,
                  (Specie.RefChainUniform.bodyAt 0 pd).releases) := by
        show Specie.Block.DecodeGate.decodeCheckedWire _ _ _ = _
        rw [Specie.Block.GatedDecode.checked_eq_base hgate]
        exact hparse
      unfold genesisShapeB at hshape
      rw [hB] at hshape
      simp only [Bool.and_eq_true] at hshape
      obtain ⟨⟨hcb0, htx0⟩, hrl0⟩ := hshape
      have hcb' : pd.coinbase = [] := Specie.RefChainUniform.eq_nil_of_isEmpty hcb0
      have htx' : pd.txs = [] := Specie.RefChainUniform.eq_nil_of_isEmpty htx0
      have hrl' : pd.releases = [] := Specie.RefChainUniform.eq_nil_of_isEmpty hrl0
      have hb0cb : (Specie.RefChainUniform.bodyAt 0 pd).coinbase = [] := by
        simp [Specie.RefChainUniform.bodyAt, Specie.RefChainTip.bodyOfDecodedMatured, hcb']
      have hb0tx : (Specie.RefChainUniform.bodyAt 0 pd).txs = [] := by
        show pd.txs = []; exact htx'
      have hb0rl : (Specie.RefChainUniform.bodyAt 0 pd).releases = [] := by
        show pd.releases = []; exact hrl'
      refine Specie.Block.PayloadOcc.parentOcc_of_body t_P1 hP3 hdec hroot.symm ?_ ?_
      · rw [t_P1 _ _ _ _ _ _ hdec]
        simp [hb0cb, hb0tx, hb0rl]
      · rw [t_P2]
        simp [Specie.Protocol.totalInputs, Specie.Protocol.totalOutputs, Specie.Protocol.countKind,
          hb0cb, hb0tx, hb0rl]

-- ── the chain theorem applied to the real 130-block history ───────────────────────────────────────────────────
-- `Specie.Block.ChainComplete.modPremises_of_chain` at the tip of the RefChain chain: the history is `chained_to_129`, the block is the tip
-- (`valid_block_130`, moved onto the checked decoder), and every per-block premise of `completeness_130` is replaced by the
-- history. What this instance still takes of its own: `hcr`, SHA-256 collision resistance (`Sha256CR`). `hP3` (the payload root commits the
-- coinbase, matured slots, transactions and releases of every decodable body) is DERIVED from it (`RefChainPayloadBinds.hP3_of_cr`). The genesis occupancy
-- `hgenOcc` is DERIVED (`genesis_parentOcc`: the step-0 facts in `hrun`, the gate on the genesis body, its evaluated shape).

theorem t_room : Specie.Block.FreeSlot.Room Specie.RefChainTip.tipState :=
  Specie.Block.FreeSlot.room_of_support _ [Specie.RefChainTip.tipInSlot]
    (by
      intro i hi
      by_contra hne
      apply hi
      unfold Specie.RefChainTip.tipState State.write
      rw [if_neg (by simpa using hne)])
    (by norm_num)

noncomputable def chain_complete_130 (Tgt : Nat)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (hrun : Specie.RefChainUniform.runOkB Tgt 0 128 = true)
    -- the run's last block, height 129
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainTip.parentDecoded = some d)
    (hgp : Specie.RefChainBlock129.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : Specie.RefChainUniform.facts129 d gpd)
    (hpow : Specie.RefChainBlock129.powOkBAt 129 = true)
    (hst : powDigestBytesA Specie.RefChainBlock129.st129RootA = Specie.RefChainBlock129.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainBlock129.ring129RootA = Specie.RefChainBlock129.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainBlock129.exec129A Specie.RefChainTip.tipInSlot
             (toA12 Specie.RefChainTip.tipInCommit)) = Specie.RefChainBlock129.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainBlock129.raw129.bridgeRoot)
    (hrb : Specie.RefChainUniform.ringAt129_eq_ring129B = true)
    (hnb : 0 ≤ Specie.RefChainBlock129.hdr129.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainBlock129.hdr129.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups Specie.RefChainUniform.workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : Specie.RefChainUniform.accOkB (Specie.RefChainUniform.accGroups 128) Specie.RefChainUniform.workGroups
              (Specie.RefChainUniform.accGroups 129) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.body129 d) = true)
    (hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.gpBodyOf gpd) = true)
    -- the block after it, the tip at height 130
    (dT : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hdT : Specie.RefChainTip.tipDecoded = some dT)
    (htxT : dT.txs = [tx]) (hrelT : dT.releases = [])
    (hinT : tx.inputs = [i0]) (houtT : tx.outputs = [o1, o2])
    (hmatT : (Specie.RefChainTip.tipBodyOf dT).matured = [(mc, ms)])
    (hspendT : tx.kind = Kind.spend) (hislT : i0.slot = Specie.RefChainTip.tipInSlot)
    (FT : Specie.RefChainUniform.facts130 dT d) (TT : Specie.RefChainUniform.txFacts130 tx i0)
    (hpowT : Specie.RefChainTip.powOkB = true)
    (hrrT : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA dT) = (Specie.RefChainChain.rawAt 130).ringRoot)
    (hsrT : powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot ms
              (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
            = (Specie.RefChainChain.rawAt 130).stateRoot)
    (hexT : powDigestBytesA (Specie.RefChainTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
              (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
              (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainChain.rawAt 130).executionRoot)
    (hbrT : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
              (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
            = (Specie.RefChainChain.rawAt 130).bridgeRoot)
    (hnzT : Specie.RefChainTip.tipInCommit ≠ ZERO)
    (hg130 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainTip.tipBodyOf dT) = true)
    -- the one cryptographic premise (SHA-256 collision resistance; `hP3` is DERIVED from it in the body)
    (hcr : Specie.HP3.Sha256CR) :=
  let hP3 := Specie.RefChainPayloadBinds.hP3_of_cr hcr
  let run0 := Specie.RefChainUniform.chained_to_129 Tgt Specie.Protocol.SupplyLedger.genesisLedger (fun _ => [])
    ReleaseAccepted hrun d gpd hd hgp htx hrel F hpow hst hrg hsr hrr hex hbr hrb hnb hdec hwork hacc hmaxcb hg129 hggp
  let V := Specie.Protocol.ValidBlock.toCheckedB
    (Specie.RefChainUniform.valid_block_130 ReleaseAccepted dT d tx i0 o1 o2 mc ms hdT hd htxT hrelT hinT houtT hmatT
      hspendT hislT FT TT hpowT hsr hrr hrrT hsrT hexT hbrT) hg130 hg129
  let htxb : (Specie.RefChainTip.tipBodyOf dT).txs = [tx] := by show dT.txs = [tx]; exact htxT
  let hinz : ∀ k : Nat, ∀ t ∈ (Specie.RefChainTip.tipBodyOf dT).txs[k]?, ∀ i ∈ t.inputs,
      Specie.Protocol.commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) i.coin ≠ ZERO := by
    intro k t htk i hi
    rw [htxb] at htk
    have ht : t = tx := by
      rcases k with _ | k
      · rw [Option.mem_def, List.getElem?_cons_zero, Option.some.injEq] at htk
        exact htk.symm
      · rw [Option.mem_def] at htk
        simp at htk
    rw [ht] at hi
    have hii : i = i0 := by rw [hinT] at hi; simpa using hi
    rw [hii]
    exact Specie.RefChainUniform.tip_input_commit_ne_zero tx i0 hinT hislT TT.2.1 hnzT
  Specie.Block.ChainComplete.modPremises_of_chain (V := V) (F := t_F) (hmax := rfl) (hmaxcb := by decide)
    (A0 := zeroAux) (pl := 0) (ld := 0) (sel := 0) (ch := run0.choose_spec.choose_spec)
    (I0 := Specie.Machines.ChainInv.histInv_genesis _) (hpar := rfl) (hring := rfl) (hbr := rfl)
    (hgen := ⟨by decide, by decide⟩) (hP1 := t_P1) (hP2 := t_P2) (hP3 := hP3) (hgenOcc := genesis_parentOcc Tgt hrun hcr)
    (hA0 := zeroAux_cw) (hroom := t_room) (hinz := hinz)
    (hdecode := ⟨Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H, fun _ _ => rfl⟩)
    (hRSc := fun _ => Specie.Machines.SelCanon.CommitRows.wcanon_ZERO)
    (hHP := fun _ _ => rfl) (hCS := fun _ _ => rfl) (htree := fun _ => rfl) (hcap := by decide)
    (hamax := rfl) (hfloor := rfl) (hffee := rfl) (hmaxio := ⟨rfl, rfl⟩) (hhmax := by decide)
    (hnetid := ⟨by decide, by decide⟩) (hform := t_formulas) (hregfee := rfl) (sw := id)
    (hdom := rfl) (hfork := by decide) (hlot := rfl) (same_txMessage := rfl)
    (hsw := Specie.Block.SelCanonOfValid.sigSound_native id)

end Specie.RefChainCompleteTip

