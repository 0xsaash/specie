import Specie.Block.AggComposition
import Specie.Block.ChainEndpoint
import Specie.Machines.GetDLemmas

/-!
Full-history assembly: an accepted aggregate's verified predecessor path becomes a
`Specie.Machines.ChainHistory.Chained` history, and the combined supply-and-work theorem is applied.

One block is appended per path node. The path descends from the tip while `Chained` grows from
genesis upward, so the induction builds the tail's history first and appends the current block last.
Per-block native evidence (model validity, body decode, PoW) is data attached to each path node,
not a universally quantified supplier: `nativeSupplier_false` shows that supplier shape is
inconsistent. Each node ties the fold's `nBits` limbs to its header; identifier, height and state
roots are not identified. Cumulative work is tied to the tip; the state conclusion is split, and
root equality is not claimed to be state equality.
-/

set_option autoImplicit false

namespace Specie.Block.AggFullHistory

open Specie Specie.Protocol Specie.Block.BlockComposition Specie.Machines.BridgeModel
open Specie.Block.ConcreteBlock Specie.Protocol.ChainHistory Specie.Protocol.SupplyBlock
open Specie.Poseidon2 Specie.Block.PowHeaderRel Specie.Block.RegisterEnvelopeLink Specie.Block.BridgeInv
open Specie.Block.BridgeEnvelope
open Specie.Machines.LockAuth (Word ZERO)
open Specie.Block.AggInterface Specie.Block.AggDescent Specie.Block.AggWorkWeld


/-- Chained history instantiated with the native block, ring and bridge models. -/
abbrev CH (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)) :=
  Chained 7 Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
    (Specie.Machines.DecodeRefinement.decodeCheckedBody dec) powValidOfModel
    (RingModel.ringRootM 7 PZ) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)


def OneMoreBlock {V : ProofSystem} (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop)
    (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (Rest : BridgeM → Prop) (w : StepWitness V)
    (prevHdr : Protocol.Header) (st : State) (ring : RingModel.RingM) (br : BridgeM)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : RingCoins) : Prop :=
  ∃ (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
    (hdr : Protocol.Header) (body : Body Specie.Protocol.SigVerifyInst.SigWitness),
    ctx.parent = prevHdr ∧ ctx.ring = ring ∧ ctx.bridge = br
    ∧ w.nbitsLo + 65536 * w.nbitsHi = hdr.nBits.toNat
    ∧ ((hdr.nBits.toNat : Int) = hdr.nBits)
    ∧ (∃ bridge' : BridgeM,
        BridgeInv Q H bridge' ∧ BodyEnvelopeOk launchEnvelope body ∧
        ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
          (Specie.Machines.DecodeRefinement.decodeCheckedBody dec) powValidOfModel (RingModel.ringPopM 7)
          (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H)
          (ReleaseAcceptedM Q H BV)
          ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body)
          (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
        ∧ Rest bridge')
    ∧ Q.MAXCB = 2
    ∧ (∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    ∧ (∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    ∧ (∀ k : Nat, ∀ tx ∈ body.txs[k]?,
        Specie.Protocol.SupplyLedger.SpendsAgree H (Specie.Protocol.SupplyLedger.runLedger sc body.txs k) tx)


/-- Native evidence for one block: validity, body envelope, decode and non-zero coin facts. -/
structure BlockEvidence (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop)
    (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (Rest : BridgeM → Prop)
    (prevHdr : Protocol.Header) (st : State) (ring : RingModel.RingM) (br : BridgeM)
    (sc : Specie.Protocol.SupplyLedger.StateCoins)
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
    (hdr : Protocol.Header) (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : BridgeM) : Prop where
  par : ctx.parent = prevHdr
  ring_eq : ctx.ring = ring
  bridge_eq : ctx.bridge = br
  nbits_nonneg : ((hdr.nBits.toNat : Int) = hdr.nBits)
  inv : BridgeInv Q H bridge'
  env : BodyEnvelopeOk launchEnvelope body
  valid : ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
    (Specie.Machines.DecodeRefinement.decodeCheckedBody dec) powValidOfModel (RingModel.ringPopM 7)
    (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H)
    (ReleaseAcceptedM Q H BV)
    ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body)
    (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
  rest : Rest bridge'
  maxcb : Q.MAXCB = 2
  inz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO
  relnz : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO
  sa : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
    Specie.Protocol.SupplyLedger.SpendsAgree H (Specie.Protocol.SupplyLedger.runLedger sc body.txs k) tx


/-- One path node with its native evidence yields a one-block chained history. -/
theorem oneBlock_of_evidence {V : ProofSystem} {cfg : Config}
    (WF : WorkFieldTraceOf V cfg)
    {w : StepWitness V} (SW : WorkComponents V cfg w) (N : NBitsComponents V w)
    {is os : List Nat} (A : Specie.Machines.WorkSpec.AccChain 1 is w.workGroups os 0 0)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop}
    {prevHdr : Protocol.Header} {st : State} {ring : RingModel.RingM} {br : BridgeM}
    {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : RingCoins}
    {ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM}
    {hdr : Protocol.Header} {body : Body Specie.Protocol.SigVerifyInst.SigWitness} {bridge' : BridgeM}
    (enc : w.nbitsLo + 65536 * w.nbitsHi = hdr.nBits.toNat)
    (NB : BlockEvidence Q H BV E dec Rest prevHdr st ring br sc ctx hdr body bridge') :
    CH Q H BV E dec prevHdr st ring br sc coins is
      hdr (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
      (Specie.Protocol.SupplyLedger.nextLedger H sc body (mpsOf coins (RingModel.slotOf 7 hdr.height) body.matured))
      (coinsNext 7 coins hdr.height body.coinbase) os
      [(hdr, body, Specie.Block.NBitsGadget.beValue w.targetBits)] := by
  have hdec0 : Specie.Machines.PowSpec.targetOfNBits (w.nbitsLo + 65536 * w.nbitsHi)
      = some (Specie.Block.NBitsGadget.beValue w.targetBits) := step_target_bits_decode N
  have hdec : Specie.Machines.PowSpec.targetOfNBits hdr.nBits.toNat
      = some (Specie.Block.NBitsGadget.beValue w.targetBits) := by rw [← enc]; exact hdec0
  obtain ⟨hpos, -⟩ := work_weld_of_field WF SW N hdec0
  obtain ⟨wt, hwt1, hwt2⟩ := work_split_of_field WF SW N hdec0
  exact Specie.Block.ChainEndpoint.chained_one_block_of_endpoint_at (wt := wt) (is := is) (os := os)
    bridge' ⟨NB.inv, NB.env, NB.valid⟩ ⟨hpos, NB.nbits_nonneg, hdec, hwt1⟩ hwt2 A
    NB.par NB.ring_eq NB.bridge_eq NB.maxcb NB.inz NB.relnz NB.sa

theorem block_work_value {V : ProofSystem} {cfg : Config} (WF : WorkFieldTraceOf V cfg)
    {w : StepWitness V} (SW : WorkComponents V cfg w) (N : NBitsComponents V w) :
    0 < Specie.Block.NBitsGadget.beValue w.targetBits
      ∧ Specie.Machines.WorkSpec.ofGroups w.workGroups
          = Specie.Machines.WorkSpec.workFromTarget (Specie.Block.NBitsGadget.beValue w.targetBits) :=
  work_weld_of_field WF SW N (step_target_bits_decode N)


def NativeSupplier (V : ProofSystem) (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop)
    (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (Rest : BridgeM → Prop) (g : Protocol.Header) (coins₀ : RingCoins) : Prop :=
  ∀ (w : StepWitness V) (prevHdr : Protocol.Header) (st : State) (ring : RingModel.RingM)
    (br : BridgeM) (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : RingCoins) (is : List Nat)
    (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)),
    CH Q H BV E dec g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge
      Specie.Protocol.SupplyLedger.genesisLedger coins₀ zeroGroups prevHdr st ring br sc coins is bs →
    OneMoreBlock Q H BV E dec Rest w prevHdr st ring br sc coins

/-- A universal native-evidence supplier is inconsistent, so evidence must attach per node. -/
theorem nativeSupplier_false {V : ProofSystem} {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop}
    {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (w : StepWitness V) (hg : g.height = 0)
    (supply : NativeSupplier V Q H BV E dec Rest g coins₀) : False := by
  have guard : CH Q H BV E dec g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge
      Specie.Protocol.SupplyLedger.genesisLedger coins₀ zeroGroups g Specie.Protocol.SupplyLedger.emptyState genesisRing
      genesisBridge Specie.Protocol.SupplyLedger.genesisLedger coins₀ zeroGroups [] :=
    Chained.nil g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge Specie.Protocol.SupplyLedger.genesisLedger
      coins₀ zeroGroups
  have key : ∀ n : Nat, Q.MAX_TARGET_NBITS = (n : Int) := by
    intro n
    obtain ⟨ctx, hdr, body, hpar, -, -, henc, hnbnn, ⟨bridge', -, -, Vb, -⟩, -⟩ :=
      supply { w with nbitsLo := n, nbitsHi := 0 } g Specie.Protocol.SupplyLedger.emptyState genesisRing
        genesisBridge Specie.Protocol.SupplyLedger.genesisLedger coins₀ zeroGroups [] guard
    have hh : hdr.height = 1 := by
      have hv := Vb.height
      rw [hpar, hg] at hv
      omega
    have hd : hdr.nBits = Q.MAX_TARGET_NBITS := Vb.difficulty.2 (by omega)
    have hn : hdr.nBits.toNat = n := by simpa using henc.symm
    rw [← hd, ← hnbnn, hn]
  have h0 := key 0
  have h1 := key 1
  rw [h0] at h1
  exact absurd h1 (by norm_num)


def bytes32OfLimbs16 (l : List Nat) : List Nat :=
  (List.range 32).map (fun k => (l.getD (k / 2) 0 / 256 ^ (k % 2)) % 256)

def limbs16OfBytes32 (b : List Nat) : List Nat :=
  (List.range 16).map (fun i => b.getD (2 * i) 0 + 256 * b.getD (2 * i + 1) 0)

theorem bytes32OfLimbs16_truncates :
    bytes32OfLimbs16 (0 :: List.replicate 15 0) = bytes32OfLimbs16 (65536 :: List.replicate 15 0)
      ∧ (0 :: List.replicate 15 0) ≠ (65536 :: List.replicate 15 0) := by
  refine ⟨by decide, by simp⟩

private theorem getD_range_map (n : Nat) (f : Nat → Nat) (j : Nat) (hj : j < n) :
    ((List.range n).map f).getD j 0 = f j := by
  rw [Specie.GetD.eq_getElem _ _ (by simpa using hj)]
  simp

structure IdLimbs16 (l : List Nat) : Prop where
  len : l.length = 16
  bounded : ∀ x ∈ l, x < 65536

private theorem eq_range_map_getD {l : List Nat} (n : Nat) (h : l.length = n) :
    l = (List.range n).map (fun i => l.getD i 0) := by
  refine List.ext_getElem (by simp [h]) ?_
  intro i h1 h2
  simp [Specie.GetD.eq_getElem _ _ h1, List.getElem?_eq_getElem h1]

theorem limbs16_roundTrip {l : List Nat} (C : IdLimbs16 l) :
    limbs16OfBytes32 (bytes32OfLimbs16 l) = l := by
  have key : ∀ i ∈ List.range 16,
      (bytes32OfLimbs16 l).getD (2 * i) 0 + 256 * (bytes32OfLimbs16 l).getD (2 * i + 1) 0
        = l.getD i 0 := by
    intro i hi
    have hi16 : i < 16 := by simpa using hi
    have hlt : i < l.length := by rw [C.len]; exact hi16
    have hx : l.getD i 0 < 65536 := by
      refine C.bounded _ ?_
      rw [Specie.GetD.eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    simp only [bytes32OfLimbs16]
    rw [getD_range_map 32 _ (2 * i) (by omega), getD_range_map 32 _ (2 * i + 1) (by omega)]
    rw [show 2 * i / 2 = i from by omega, show (2 * i + 1) / 2 = i from by omega,
      show 2 * i % 2 = 0 from by omega, show (2 * i + 1) % 2 = 1 from by omega]
    simp only [pow_zero, pow_one, Nat.div_one]
    omega
  calc limbs16OfBytes32 (bytes32OfLimbs16 l)
      = (List.range 16).map (fun i => l.getD i 0) := List.map_congr_left key
    _ = l := (eq_range_map_getD 16 C.len).symm

theorem id_limbs_recovered {l : List Nat} {x : Word} (C : IdLimbs16 l)
    (hbytes : digestBytes32 x = bytes32OfLimbs16 l) :
    limbs16OfBytes32 (digestBytes32 x) = l := by
  rw [hbytes]
  exact limbs16_roundTrip C

theorem limbs16_inj {l l' : List Nat} (C : IdLimbs16 l) (C' : IdLimbs16 l')
    (h : bytes32OfLimbs16 l = bytes32OfLimbs16 l') : l = l' := by
  rw [← limbs16_roundTrip C, ← limbs16_roundTrip C', h]

structure NodeBinding (V : ProofSystem) (H : Prim) (a : V.Proof) (w : StepWitness V)
    (prevHdr : Protocol.Header) (st : State) (ring : RingModel.RingM)
    (hdr : Protocol.Header) : Prop where
  height : ((V.pisOf a).height : Int) = hdr.height
  hash_prev : digestBytes32 (headerIdOf prevHdr) = bytes32OfLimbs16 w.hashPrev
  id_latest : digestBytes32 (headerIdOf hdr) = bytes32OfLimbs16 (V.pisOf a).idLatest
  old_root : ∀ i : Fin 12, H.treeRoot st i = (w.oldRoot.getD i.val 0 : Int)
  r_latest : ∀ i : Fin 12, hdr.stateRoot i = ((V.pisOf a).rLatest.getD i.val 0 : Int)
  entering_q : ∀ i : Fin 12, RingModel.ringRootM 7 PZ ring i = (w.enteringQ.getD i.val 0 : Int)
  q_latest : ∀ i : Fin 12, hdr.ringRoot i = ((V.pisOf a).qLatest.getD i.val 0 : Int)


inductive BoundPath (V : ProofSystem) (cfg : Config) (Q : Params) (H : Prim)
    (BV : Word → BurnPI → Prop) (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (Rest : BridgeM → Prop) (g : Protocol.Header) (coins₀ : RingCoins) :
    V.Proof → V.Proof →
    Protocol.Header → State → RingModel.RingM → BridgeM → Specie.Protocol.SupplyLedger.StateCoins → RingCoins →
    List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat) → Prop
  | base {a : V.Proof} {w : StepWitness V}
      {ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM}
      {hdr : Protocol.Header} {body : Body Specie.Protocol.SigVerifyInst.SigWitness} {bridge' : BridgeM}
      (hv : V.InnerVerified cfg.vkTag a)
      (SC : StepConstraints V cfg (V.pisOf a) w)
      (SK : StepComponents V cfg (V.pisOf a) w)
      (SW : WorkComponents V cfg w)
      (SB : BlockComponents V cfg w)
      (SN : NBitsComponents V w)
      (SP : PowWordsComponents V cfg (V.pisOf a) w)
      (hc0 : w.cond = 0)
      (enc : w.nbitsLo + 65536 * w.nbitsHi = hdr.nBits.toNat)
      (NB : BlockEvidence Q H BV E dec Rest g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge
              Specie.Protocol.SupplyLedger.genesisLedger ctx hdr body bridge')
      (NBd : NodeBinding V H a w g Specie.Protocol.SupplyLedger.emptyState genesisRing hdr) :
      BoundPath V cfg Q H BV E dec Rest g coins₀ a a
        hdr (Specie.Protocol.ExecLink.nextState H Specie.Protocol.SupplyLedger.emptyState body)
        (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
        (Specie.Protocol.SupplyLedger.nextLedger H Specie.Protocol.SupplyLedger.genesisLedger body
          (mpsOf coins₀ (RingModel.slotOf 7 hdr.height) body.matured))
        (coinsNext 7 coins₀ hdr.height body.coinbase)
        [(hdr, body, Specie.Block.NBitsGadget.beValue w.targetBits)]
  | link {a a' bse : V.Proof} {w : StepWitness V}
      {ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM}
      {hdr : Protocol.Header} {body : Body Specie.Protocol.SigVerifyInst.SigWitness} {bridge' : BridgeM}
      {prevHdr : Protocol.Header} {stM : State} {ringM : RingModel.RingM} {brM : BridgeM}
      {scM : Specie.Protocol.SupplyLedger.StateCoins} {coinsM : RingCoins}
      {bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)}
      (hv : V.InnerVerified cfg.vkTag a)
      (SC : StepConstraints V cfg (V.pisOf a) w)
      (SK : StepComponents V cfg (V.pisOf a) w)
      (SW : WorkComponents V cfg w)
      (SB : BlockComponents V cfg w)
      (SN : NBitsComponents V w)
      (SP : PowWordsComponents V cfg (V.pisOf a) w)
      (hc : w.cond = 1)
      (hpis : V.pisOf a' = w.inner)
      (hv' : V.InnerVerified cfg.vkTag a')
      (enc : w.nbitsLo + 65536 * w.nbitsHi = hdr.nBits.toNat)
      (NB : BlockEvidence Q H BV E dec Rest prevHdr stM ringM brM scM ctx hdr body bridge')
      (NBd : NodeBinding V H a w prevHdr stM ringM hdr)
      (pre : BoundPath V cfg Q H BV E dec Rest g coins₀ a' bse
              prevHdr stM ringM brM scM coinsM bs) :
      BoundPath V cfg Q H BV E dec Rest g coins₀ a bse
        hdr (Specie.Protocol.ExecLink.nextState H stM body)
        (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
        (Specie.Protocol.SupplyLedger.nextLedger H scM body
          (mpsOf coinsM (RingModel.slotOf 7 hdr.height) body.matured))
        (coinsNext 7 coinsM hdr.height body.coinbase)
        (bs ++ [(hdr, body, Specie.Block.NBitsGadget.beValue w.targetBits)])

theorem vpath_of_boundPath {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} :
    ∀ {a bse : V.Proof} {hdrN st₂ ring₂ br₂ sc₂ coins₂ bs},
      BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs →
      VPath V cfg a bse := by
  intro a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs BP
  induction BP with
  | base hv SC SK SW SB SN SP hc0 enc NB NBd => exact VPath.refl _
  | link hv SC SK SW SB SN SP hc hpis hv' enc NB NBd pre ih =>
      exact VPath.link hv SC SK SW SB SN SP hc hpis hv' ih

theorem boundPath_nonempty {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} :
    ∀ {a bse : V.Proof} {hdrN st₂ ring₂ br₂ sc₂ coins₂ bs},
      BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs →
      bs ≠ [] := by
  intro a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs BP
  induction BP with
  | base => simp
  | link hv SC SK SW SB SN SP hc hpis hv' enc NB NBd pre ih => simp

theorem boundPath_base_height {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} :
    ∀ {a bse : V.Proof} {hdrN st₂ ring₂ br₂ sc₂ coins₂ bs},
      BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs →
      (V.pisOf bse).height = 1 := by
  intro a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs BP
  induction BP with
  | base hv SC SK SW SB SN SP hc0 enc NB NBd => exact base_height SC hc0
  | link hv SC SK SW SB SN SP hc hpis hv' enc NB NBd pre ih => exact ih

private theorem getElem?_zero_append {α : Type} {l : List α} (h : l ≠ []) (x : α) :
    (l ++ [x])[0]? = l[0]? := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp


theorem boundPath_exit_id {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    {a bse : V.Proof} {hdrN st₂ ring₂ br₂ sc₂ coins₂ bs}
    (BP : BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs) :
    digestBytes32 (headerIdOf hdrN) = bytes32OfLimbs16 (V.pisOf a).idLatest := by
  cases BP with
  | base hv SC SK SW SB SN SP hc0 enc NB NBd => exact NBd.id_latest
  | link hv SC SK SW SB SN SP hc hpis hv' enc NB NBd pre => exact NBd.id_latest

theorem boundPath_exit_root {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    {a bse : V.Proof} {hdrN st₂ ring₂ br₂ sc₂ coins₂ bs}
    (BP : BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs) :
    ∀ i : Fin 12, hdrN.stateRoot i = ((V.pisOf a).rLatest.getD i.val 0 : Int) := by
  cases BP with
  | base hv SC SK SW SB SN SP hc0 enc NB NBd => exact NBd.r_latest
  | link hv SC SK SW SB SN SP hc hpis hv' enc NB NBd pre => exact NBd.r_latest

theorem boundPath_base_height_binds {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} :
    ∀ {a bse : V.Proof} {hdrN st₂ ring₂ br₂ sc₂ coins₂ bs},
      BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs →
      ∀ b, bs[0]? = some b → ((V.pisOf bse).height : Int) = b.1.height := by
  intro a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs BP
  induction BP with
  | base hv SC SK SW SB SN SP hc0 enc NB NBd =>
      intro b hb
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact NBd.height
  | link hv SC SK SW SB SN SP hc hpis hv' enc NB NBd pre ih =>
      intro b hb
      exact ih b (by rwa [getElem?_zero_append (boundPath_nonempty pre)] at hb)

theorem boundPath_exit_ring {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    {a bse : V.Proof} {hdrN st₂ ring₂ br₂ sc₂ coins₂ bs}
    (BP : BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs) :
    ∀ i : Fin 12, hdrN.ringRoot i = ((V.pisOf a).qLatest.getD i.val 0 : Int) := by
  cases BP with
  | base hv SC SK SW SB SN SP hc0 enc NB NBd => exact NBd.q_latest
  | link hv SC SK SW SB SN SP hc hpis hv' enc NB NBd pre => exact NBd.q_latest


theorem link_bridges_the_sides {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    {H : Prim} {a a' : V.Proof} {w : StepWitness V}
    {prevHdr : Protocol.Header} {stM : State} {ringM : RingModel.RingM} {hdr : Protocol.Header}
    (SC : StepConstraints V cfg (V.pisOf a) w) (hc : w.cond = 1)
    (hpis : V.pisOf a' = w.inner) (hv' : V.InnerVerified cfg.vkTag a')
    (NBd : NodeBinding V H a w prevHdr stM ringM hdr) :
    (∀ i : Fin 12, H.treeRoot stM i = ((V.pisOf a').rLatest.getD i.val 0 : Int))
    ∧ digestBytes32 (headerIdOf prevHdr) = bytes32OfLimbs16 (V.pisOf a').idLatest
    ∧ (∀ i : Fin 12, RingModel.ringRootM 7 PZ ringM i = ((V.pisOf a').qLatest.getD i.val 0 : Int)) := by
  have hb : HeightBounded w.inner := by
    have hbb := S.height_bounded_of_verified hist a' hv'
    rwa [hpis] at hbb
  obtain ⟨hor, hhp, heq, -⟩ := continuity SC hc hb
  refine ⟨?_, ?_, ?_⟩
  · intro i; rw [NBd.old_root i, hor, hpis]
  · rw [NBd.hash_prev, hhp, hpis]
  · intro i; rw [NBd.entering_q i, heq, hpis]


theorem chained_of_boundPath {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (WF : WorkFieldTraceOf V cfg)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} :
    ∀ {a bse : V.Proof} {hdrN st₂ ring₂ br₂ sc₂ coins₂ bs},
      BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs →
      CH Q H BV E dec g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge
        Specie.Protocol.SupplyLedger.genesisLedger coins₀ zeroGroups
        hdrN st₂ ring₂ br₂ sc₂ coins₂ (V.pisOf a).cum bs := by
  have hrange := work24Range_of_field WF
  intro a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs BP
  induction BP with
  | base hv SC SK SW SB SN SP hc0 enc NB NBd =>
      have A := acc_chain_of_step SC SW (hrange.work_groups_bounded _ SW)
        (fun _ _ => by simp [hc0, Specie.Machines.WorkSpec.groupBase])
      rw [base_effEntering SC hc0] at A
      exact oneBlock_of_evidence WF SW SN A enc NB
  | link hv SC SK SW SB SN SP hc hpis hv' enc NB NBd pre ih =>
      rw [hpis] at ih
      have hein := inner_cum_bounded S SC (fun _ => ⟨_, hv', hpis⟩)
      have A := acc_chain_of_step SC SW (hrange.work_groups_bounded _ SW) hein
      rw [hc, effEntering_one] at A
      exact chained_append 7 ih (oneBlock_of_evidence WF SW SN A enc NB)


theorem chained_nil_ends {Sig : Type} {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Protocol.Header → Word}
    {decode : Nat → List Word →
      Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Protocol.Header → Prop}
    {ringRoot : RingModel.RingM → Word} {bridgeRoot : BridgeM → Word}
    {ReleaseAccepted : BridgeM → Release → Prop}
    {hA stA ringA brA scA coinsA gA hB stB ringB brB scB coinsB gB : _} {d : Nat}
    (h : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      hA stA ringA brA scA coinsA gA hB stB ringB brB scB coinsB gB
      ([] : List (Protocol.Header × Body Sig × Nat))) :
    hA = hB ∧ stA = stB := by
  cases h; exact ⟨rfl, rfl⟩

theorem chained_exit_state_root {Sig : Type} {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Protocol.Header → Word}
    {decode : Nat → List Word →
      Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Protocol.Header → Prop}
    {ringRoot : RingModel.RingM → Word} {bridgeRoot : BridgeM → Word}
    {ReleaseAccepted : BridgeM → Release → Prop}
    {d : Nat}
    {g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN : _}
    {bs : List (Protocol.Header × Body Sig × Nat)}
    (Hh : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs) :
    bs = [] ∨ hdrN.stateRoot = H.treeRoot st₂ := by
  induction Hh with
  | nil => exact Or.inl rfl
  | step hpar hring hbr Vb hmaxcb hinz hrelnz hsa W tail ih =>
    refine Or.inr ?_
    rcases ih with h | h
    · subst h
      obtain ⟨hh, hs⟩ := chained_nil_ends tail
      rw [← hh, ← hs]
      exact Vb.state_root
    · exact h


def HistoryFacts {V : ProofSystem} (cfg : Config) (Q : Params) (H : Prim)
    (BV : Word → BurnPI → Prop) (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (g : Protocol.Header) (coins₀ : RingCoins) (tip : TipValues) (agg bse : V.Proof)
    (hdrN : Protocol.Header) (st₂ : State) (ring₂ : RingModel.RingM) (br₂ : BridgeM)
    (sc₂ : Specie.Protocol.SupplyLedger.StateCoins) (coins₂ : RingCoins)
    (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)) : Prop :=
  bs ≠ []
  ∧ VPath V cfg agg bse
  ∧ CH Q H BV E dec g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge
      Specie.Protocol.SupplyLedger.genesisLedger coins₀ zeroGroups
      hdrN st₂ ring₂ br₂ sc₂ coins₂ tip.cumWork bs
  ∧ LinkedFrom headerIdOf g bs
  ∧ (∀ (i : Nat) (b : Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat),
      bs[i]? = some b → b.1.height = 1 + (i : Int))
  ∧ Specie.Protocol.SupplyLedger.supplyTotal Q 128 (2 ^ 30) sc₂ coins₂ br₂.reg = netOf Q H (projBlocks bs)
  ∧ Specie.Machines.WorkSpec.ofGroups tip.cumWork = Specie.Machines.WorkSpec.cumWork (targetsOf bs)
  ∧ (∀ b ∈ bs, 0 ≤ b.1.nBits ∧ Specie.Machines.PowSpec.targetOfNBits b.1.nBits.toNat = some b.2.2)
  ∧ hdrN.stateRoot = H.treeRoot st₂
  ∧ (V.pisOf bse).height = 1
  ∧ (∀ b, bs[0]? = some b → ((V.pisOf bse).height : Int) = b.1.height)
  ∧ digestBytes32 (headerIdOf hdrN) = bytes32OfLimbs16 tip.id
  ∧ (∀ i : Fin 12, H.treeRoot st₂ i = (tip.stateRoot.getD i.val 0 : Int))
  ∧ (∀ i : Fin 12, hdrN.ringRoot i = ((V.pisOf agg).qLatest.getD i.val 0 : Int))

theorem full_history_of_bound_path {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (WF : WorkFieldTraceOf V cfg)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop}
    {g : Protocol.Header} (hg : g.height = 0)
    {coins₀ : RingCoins} (hring0 : ∀ k, coins₀ k = [])
    (rinv : RingInv H coins₀ genesisRing)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg)
    {bse : V.Proof} {hdrN : Protocol.Header} {st₂ : State} {ring₂ : RingModel.RingM}
    {br₂ : BridgeM} {sc₂ : Specie.Protocol.SupplyLedger.StateCoins} {coins₂ : RingCoins}
    {bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)}
    (BP : BoundPath V cfg Q H BV E dec Rest g coins₀ agg bse
            hdrN st₂ ring₂ br₂ sc₂ coins₂ bs) :
    HistoryFacts cfg Q H BV E dec g coins₀ tip agg bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs := by

  unfold HistoryFacts
  have hne := boundPath_nonempty BP
  have Hh := chained_of_boundPath S WF BP
  have hcum : (V.pisOf agg).cum = tip.cumWork := hacc.2.2.2.1.2.2.2.2.1
  rw [hcum] at Hh
  obtain ⟨hlink, hheights, hsupply, hwork, htargets⟩ :=
    chainHistory_supply_and_work 7 hg hring0 rinv Hh
  have hid : (V.pisOf agg).idLatest = tip.id := hacc.2.2.2.1.2.2.2.1
  have hrl : (V.pisOf agg).rLatest = tip.stateRoot := hacc.2.2.2.1.2.1
  have hexit := (chained_exit_state_root Hh).resolve_left hne
  refine ⟨hne, vpath_of_boundPath BP, Hh, hlink, hheights, hsupply, hwork, htargets, hexit,
    boundPath_base_height BP, boundPath_base_height_binds BP, ?_, ?_, boundPath_exit_ring BP⟩
  · rw [boundPath_exit_id BP, hid]
  · intro i
    rw [← hexit, boundPath_exit_root BP i, hrl]


structure NativeCorrespondence (V : ProofSystem) (cfg : Config) (Q : Params) (H : Prim)
    (BV : Word → BurnPI → Prop) (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (Rest : BridgeM → Prop) (g : Protocol.Header) (coins₀ : RingCoins) : Prop where
  base : ∀ (a : V.Proof) (w : StepWitness V), V.InnerVerified cfg.vkTag a →
    StepConstraints V cfg (V.pisOf a) w → StepComponents V cfg (V.pisOf a) w →
    WorkComponents V cfg w → BlockComponents V cfg w → NBitsComponents V w →
    w.cond = 0 →
    ∃ (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
      (hdr : Protocol.Header) (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : BridgeM),
      (w.nbitsLo + 65536 * w.nbitsHi = hdr.nBits.toNat)
      ∧ BlockEvidence Q H BV E dec Rest g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge
          Specie.Protocol.SupplyLedger.genesisLedger ctx hdr body bridge'
      ∧ NodeBinding V H a w g Specie.Protocol.SupplyLedger.emptyState genesisRing hdr
  link : ∀ (a a' : V.Proof) (w : StepWitness V), V.InnerVerified cfg.vkTag a →
    StepConstraints V cfg (V.pisOf a) w → StepComponents V cfg (V.pisOf a) w →
    WorkComponents V cfg w → BlockComponents V cfg w → NBitsComponents V w →
    w.cond = 1 → V.pisOf a' = w.inner → V.InnerVerified cfg.vkTag a' →
    ∀ (bse : V.Proof) (prevHdr : Protocol.Header) (stM : State) (ringM : RingModel.RingM)
      (brM : BridgeM) (scM : Specie.Protocol.SupplyLedger.StateCoins) (coinsM : RingCoins)
      (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)),
      BoundPath V cfg Q H BV E dec Rest g coins₀ a' bse prevHdr stM ringM brM scM coinsM bs →
      ∃ (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
        (hdr : Protocol.Header) (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : BridgeM),
        (w.nbitsLo + 65536 * w.nbitsHi = hdr.nBits.toNat)
        ∧ BlockEvidence Q H BV E dec Rest prevHdr stM ringM brM scM ctx hdr body bridge'
        ∧ NodeBinding V H a w prevHdr stM ringM hdr

theorem correspondence_pins_base_nbits {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (NC : NativeCorrespondence V cfg Q H BV E dec Rest g coins₀) (hg : g.height = 0)
    {a : V.Proof} {w : StepWitness V}
    (hv : V.InnerVerified cfg.vkTag a) (SC : StepConstraints V cfg (V.pisOf a) w)
    (SK : StepComponents V cfg (V.pisOf a) w) (SW : WorkComponents V cfg w)
    (SB : BlockComponents V cfg w) (SN : NBitsComponents V w) (hc0 : w.cond = 0) :
    ((w.nbitsLo + 65536 * w.nbitsHi : Nat) : Int) = Q.MAX_TARGET_NBITS := by
  obtain ⟨ctx, hdr, body, bridge', enc, NB, -⟩ := NC.base a w hv SC SK SW SB SN hc0
  have hh : hdr.height = 1 := by
    have hvh := NB.valid.height
    rw [NB.par, hg] at hvh
    omega
  have hd : hdr.nBits = Q.MAX_TARGET_NBITS := NB.valid.difficulty.2 (by omega)
  rw [enc, NB.nbits_nonneg]
  exact hd

theorem correspondence_false_of_base_nbits_mismatch {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (NC : NativeCorrespondence V cfg Q H BV E dec Rest g coins₀) (hg : g.height = 0)
    {a : V.Proof} {w : StepWitness V}
    (hv : V.InnerVerified cfg.vkTag a) (SC : StepConstraints V cfg (V.pisOf a) w)
    (SK : StepComponents V cfg (V.pisOf a) w) (SW : WorkComponents V cfg w)
    (SB : BlockComponents V cfg w) (SN : NBitsComponents V w) (hc0 : w.cond = 0)
    (hne : ((w.nbitsLo + 65536 * w.nbitsHi : Nat) : Int) ≠ Q.MAX_TARGET_NBITS) : False :=
  hne (correspondence_pins_base_nbits NC hg hv SC SK SW SB SN hc0)

theorem correspondence_base_nbits_agree {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (NC : NativeCorrespondence V cfg Q H BV E dec Rest g coins₀) (hg : g.height = 0)
    {a₁ a₂ : V.Proof} {w₁ w₂ : StepWitness V}
    (hv₁ : V.InnerVerified cfg.vkTag a₁) (SC₁ : StepConstraints V cfg (V.pisOf a₁) w₁)
    (SK₁ : StepComponents V cfg (V.pisOf a₁) w₁) (SW₁ : WorkComponents V cfg w₁)
    (SB₁ : BlockComponents V cfg w₁) (SN₁ : NBitsComponents V w₁) (hc₁ : w₁.cond = 0)
    (hv₂ : V.InnerVerified cfg.vkTag a₂) (SC₂ : StepConstraints V cfg (V.pisOf a₂) w₂)
    (SK₂ : StepComponents V cfg (V.pisOf a₂) w₂) (SW₂ : WorkComponents V cfg w₂)
    (SB₂ : BlockComponents V cfg w₂) (SN₂ : NBitsComponents V w₂) (hc₂ : w₂.cond = 0) :
    w₁.nbitsLo + 65536 * w₁.nbitsHi = w₂.nbitsLo + 65536 * w₂.nbitsHi := by
  have h₁ := correspondence_pins_base_nbits NC hg hv₁ SC₁ SK₁ SW₁ SB₁ SN₁ hc₁
  have h₂ := correspondence_pins_base_nbits NC hg hv₂ SC₂ SK₂ SW₂ SB₂ SN₂ hc₂
  exact Nat.cast_injective (h₁.trans h₂.symm)

theorem boundPath_of_accepted {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (NC : NativeCorrespondence V cfg Q H BV E dec Rest g coins₀)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ (bse : V.Proof) (hdrN : Protocol.Header) (st₂ : State) (ring₂ : RingModel.RingM)
      (br₂ : BridgeM) (sc₂ : Specie.Protocol.SupplyLedger.StateCoins) (coins₂ : RingCoins)
      (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)),
      BoundPath V cfg Q H BV E dec Rest g coins₀ agg bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs := by
  obtain ⟨bse, wb, hvb, hvpath, hsc, hsk, hsw, hsb, hsn, hsp, hc0⟩ :=
    reaches_base S hist tip agg hacc
  have key : ∀ {x y : V.Proof}, VPath V cfg x y →
      ∀ (wy : StepWitness V), V.InnerVerified cfg.vkTag y →
        StepConstraints V cfg (V.pisOf y) wy → StepComponents V cfg (V.pisOf y) wy →
        WorkComponents V cfg wy → BlockComponents V cfg wy → NBitsComponents V wy →
        PowWordsComponents V cfg (V.pisOf y) wy →
        wy.cond = 0 →
        ∃ (hdrN : Protocol.Header) (st₂ : State) (ring₂ : RingModel.RingM) (br₂ : BridgeM)
          (sc₂ : Specie.Protocol.SupplyLedger.StateCoins) (coins₂ : RingCoins)
          (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)),
          BoundPath V cfg Q H BV E dec Rest g coins₀ x y hdrN st₂ ring₂ br₂ sc₂ coins₂ bs := by
    intro x y hp
    induction hp with
    | refl c =>
        intro wy hvc hscc hskc hswc hsbc hsnc hspc hc0c
        obtain ⟨ctx, hdr, body, bridge', enc, NB, NBd⟩ :=
          NC.base c wy hvc hscc hskc hswc hsbc hsnc hc0c
        exact ⟨_, _, _, _, _, _, _,
          BoundPath.base hvc hscc hskc hswc hsbc hsnc hspc hc0c enc NB NBd⟩
    | link hv SC SK SW SB SN SP hc hpis hv' tail ih =>
        intro wy hvy hscy hsky hswy hsby hsny hspy hc0y
        obtain ⟨hdrM, stM, ringM, brM, scM, coinsM, bsM, BPpre⟩ :=
          ih wy hvy hscy hsky hswy hsby hsny hspy hc0y
        obtain ⟨ctx, hdr, body, bridge', enc, NB, NBd⟩ :=
          NC.link _ _ _ hv SC SK SW SB SN hc hpis hv' _ _ _ _ _ _ _ _ BPpre
        exact ⟨_, _, _, _, _, _, _,
          BoundPath.link hv SC SK SW SB SN SP hc hpis hv' enc NB NBd BPpre⟩
  obtain ⟨hdrN, st₂, ring₂, br₂, sc₂, coins₂, bs, BP⟩ :=
    key hvpath wb hvb hsc hsk hsw hsb hsn hsp hc0
  exact ⟨bse, hdrN, st₂, ring₂, br₂, sc₂, coins₂, bs, BP⟩


structure BoundDescend (V : ProofSystem) (cfg : Config) (Q : Params) (H : Prim)
    (BV : Word → BurnPI → Prop) (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (Rest : BridgeM → Prop) (g : Protocol.Header) (coins₀ : RingCoins) : Prop where
  step : ∀ (a : V.Proof), V.InnerVerified cfg.vkTag a →
    ∃ w : StepWitness V,
      StepConstraints V cfg (V.pisOf a) w
      ∧ StepComponents V cfg (V.pisOf a) w
      ∧ WorkComponents V cfg w
      ∧ BlockComponents V cfg w
      ∧ NBitsComponents V w
      ∧ PowWordsComponents V cfg (V.pisOf a) w
      ∧ (w.cond = 1 → ∃ a', V.InnerVerified cfg.vkTag a' ∧ V.pisOf a' = w.inner)
      ∧ (w.cond = 0 →
          ∃ (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
            (hdr : Protocol.Header) (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : BridgeM),
            (w.nbitsLo + 65536 * w.nbitsHi = hdr.nBits.toNat)
            ∧ BlockEvidence Q H BV E dec Rest g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge
                Specie.Protocol.SupplyLedger.genesisLedger ctx hdr body bridge'
            ∧ NodeBinding V H a w g Specie.Protocol.SupplyLedger.emptyState genesisRing hdr)
      ∧ (w.cond = 1 → ∀ (a' bse : V.Proof) (prevHdr : Protocol.Header) (stM : State)
            (ringM : RingModel.RingM) (brM : BridgeM) (scM : Specie.Protocol.SupplyLedger.StateCoins)
            (coinsM : RingCoins) (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)),
            V.InnerVerified cfg.vkTag a' → V.pisOf a' = w.inner →
            BoundPath V cfg Q H BV E dec Rest g coins₀ a' bse prevHdr stM ringM brM scM coinsM bs →
            ∃ (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
              (hdr : Protocol.Header) (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : BridgeM),
              (w.nbitsLo + 65536 * w.nbitsHi = hdr.nBits.toNat)
              ∧ BlockEvidence Q H BV E dec Rest prevHdr stM ringM brM scM ctx hdr body bridge'
              ∧ NodeBinding V H a w prevHdr stM ringM hdr)

theorem boundDescend_of_nativeCorrespondence {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (NC : NativeCorrespondence V cfg Q H BV E dec Rest g coins₀) :
    BoundDescend V cfg Q H BV E dec Rest g coins₀ := by
  refine ⟨fun a hver => ?_⟩
  obtain ⟨w, SC, SK, SW, SB, SN, SP, hnext⟩ := S.descend a hver
  exact ⟨w, SC, SK, SW, SB, SN, SP, hnext,
    fun h0 => NC.base a w hver SC SK SW SB SN h0,
    fun h1 a' bse prevHdr stM ringM brM scM coinsM bs hver' hpis BPpre =>
      NC.link a a' w hver SC SK SW SB SN h1 hpis hver' bse prevHdr stM ringM brM scM coinsM bs BPpre⟩

theorem boundPath_of_boundDescend {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (BD : BoundDescend V cfg Q H BV E dec Rest g coins₀) :
    ∀ (a : V.Proof), V.InnerVerified cfg.vkTag a →
      ∃ (bse : V.Proof) (hdrN : Protocol.Header) (st₂ : State) (ring₂ : RingModel.RingM)
        (br₂ : BridgeM) (sc₂ : Specie.Protocol.SupplyLedger.StateCoins) (coins₂ : RingCoins)
        (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)),
        BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs := by
  have key : ∀ (n : Nat) (a : V.Proof), V.InnerVerified cfg.vkTag a → (V.pisOf a).height = n →
      ∃ (bse : V.Proof) (hdrN : Protocol.Header) (st₂ : State) (ring₂ : RingModel.RingM)
        (br₂ : BridgeM) (sc₂ : Specie.Protocol.SupplyLedger.StateCoins) (coins₂ : RingCoins)
        (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)),
        BoundPath V cfg Q H BV E dec Rest g coins₀ a bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a hver hn
      obtain ⟨w, SC, SK, SW, SB, SN, SP, hnext, hbase, hlink⟩ := BD.step a hver
      rcases SC.cond_bool with h0 | h1
      · obtain ⟨ctx, hdr, body, bridge', enc, NB, NBd⟩ := hbase h0
        exact ⟨a, _, _, _, _, _, _, _, BoundPath.base hver SC SK SW SB SN SP h0 enc NB NBd⟩
      · obtain ⟨a', hver', hpis⟩ := hnext h1
        have hbin : HeightBounded w.inner := by
          have hb := S.height_bounded_of_verified hist a' hver'
          rwa [hpis] at hb
        have hlt : w.inner.height < n := by
          have hle := height_lt_of_enabled SC h1 hbin
          omega
        obtain ⟨bse, hdrM, stM, ringM, brM, scM, coinsM, bsM, BPpre⟩ :=
          ih w.inner.height hlt a' hver' (by rw [hpis])
        obtain ⟨ctx, hdr, body, bridge', enc, NB, NBd⟩ :=
          hlink h1 a' bse hdrM stM ringM brM scM coinsM bsM hver' hpis BPpre
        exact ⟨bse, _, _, _, _, _, _, _,
          BoundPath.link hver SC SK SW SB SN SP h1 hpis hver' enc NB NBd BPpre⟩
  intro a hver
  exact key (V.pisOf a).height a hver rfl

theorem full_history_of_bound_descend {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true) (WF : WorkFieldTraceOf V cfg)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop}
    {g : Protocol.Header} (hg : g.height = 0)
    {coins₀ : RingCoins} (hring0 : ∀ k, coins₀ k = [])
    (rinv : RingInv H coins₀ genesisRing)
    (BD : BoundDescend V cfg Q H BV E dec Rest g coins₀)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ (bse : V.Proof) (hdrN : Protocol.Header) (st₂ : State) (ring₂ : RingModel.RingM)
      (br₂ : BridgeM) (sc₂ : Specie.Protocol.SupplyLedger.StateCoins) (coins₂ : RingCoins)
      (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)),
      HistoryFacts cfg Q H BV E dec g coins₀ tip agg bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs := by
  obtain ⟨bse, hdrN, st₂, ring₂, br₂, sc₂, coins₂, bs, BP⟩ :=
    boundPath_of_boundDescend S hist BD agg (S.verified_of_accepted tip agg hacc)
  exact ⟨bse, hdrN, st₂, ring₂, br₂, sc₂, coins₂, bs,
    full_history_of_bound_path S WF hg hring0 rinv tip agg hacc BP⟩

theorem full_history_of_accepted {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true) (WF : WorkFieldTraceOf V cfg)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop}
    {g : Protocol.Header} (hg : g.height = 0)
    {coins₀ : RingCoins} (hring0 : ∀ k, coins₀ k = [])
    (rinv : RingInv H coins₀ genesisRing)
    (NC : NativeCorrespondence V cfg Q H BV E dec Rest g coins₀)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ (bse : V.Proof) (hdrN : Protocol.Header) (st₂ : State) (ring₂ : RingModel.RingM)
      (br₂ : BridgeM) (sc₂ : Specie.Protocol.SupplyLedger.StateCoins) (coins₂ : RingCoins)
      (bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)),
      HistoryFacts cfg Q H BV E dec g coins₀ tip agg bse hdrN st₂ ring₂ br₂ sc₂ coins₂ bs := by
  exact full_history_of_bound_descend S hist WF hg hring0 rinv
    (boundDescend_of_nativeCorrespondence S NC) tip agg hacc


namespace ChainIndexed

def prevHdrAt (g : Protocol.Header) (hdrOf : Nat → Protocol.Header) : Nat → Protocol.Header
  | 0 => g
  | i + 1 => hdrOf i

def brAt (brOf : Nat → BridgeM) : Nat → BridgeM
  | 0 => genesisBridge
  | i + 1 => brOf i

def stAt (H : Prim) (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness) : Nat → State
  | 0 => Specie.Protocol.SupplyLedger.emptyState
  | i + 1 => Specie.Protocol.ExecLink.nextState H (stAt H bodyOf i) (bodyOf i)

def coinsAt (coins₀ : RingCoins) (hdrOf : Nat → Protocol.Header)
    (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness) : Nat → RingCoins
  | 0 => coins₀
  | i + 1 => coinsNext 7 (coinsAt coins₀ hdrOf bodyOf i) (hdrOf i).height (bodyOf i).coinbase

def ringAt (H : Prim) (ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
    (hdrOf : Nat → Protocol.Header) (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Nat → RingModel.RingM
  | 0 => genesisRing
  | i + 1 => ringNext 7 (ctxOf i).ring (hdrOf i).height ((bodyOf i).coinbase.map (fun c => commit H c))

def scAt (H : Prim) (coins₀ : RingCoins) (hdrOf : Nat → Protocol.Header)
    (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness) : Nat → Specie.Protocol.SupplyLedger.StateCoins
  | 0 => Specie.Protocol.SupplyLedger.genesisLedger
  | i + 1 => Specie.Protocol.SupplyLedger.nextLedger H (scAt H coins₀ hdrOf bodyOf i) (bodyOf i)
      (mpsOf (coinsAt coins₀ hdrOf bodyOf i) (RingModel.slotOf 7 (hdrOf i).height) (bodyOf i).matured)

def bsUpTo (hdrOf : Nat → Protocol.Header)
    (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness) (tgtOf : Nat → Nat) (k : Nat) :
    List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat) :=
  (List.range k).map (fun j => (hdrOf j, bodyOf j, tgtOf j))

theorem bsUpTo_succ (hdrOf : Nat → Protocol.Header)
    (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness) (tgtOf : Nat → Nat) (k : Nat) :
    bsUpTo hdrOf bodyOf tgtOf (k + 1)
      = bsUpTo hdrOf bodyOf tgtOf k ++ [(hdrOf k, bodyOf k, tgtOf k)] := by
  simp [bsUpTo, List.range_succ]

end ChainIndexed

open ChainIndexed

theorem native_height_of_evidence {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop}
    {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (hg : g.height = 0) {len : Nat}
    {ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM}
    {hdrOf : Nat → Protocol.Header} {bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness}
    {brOf : Nat → BridgeM}
    (ev : ∀ i, i < len →
      BlockEvidence Q H BV E dec Rest (prevHdrAt g hdrOf i) (stAt H bodyOf i)
        (ringAt H ctxOf hdrOf bodyOf i) (brAt brOf i) (scAt H coins₀ hdrOf bodyOf i)
        (ctxOf i) (hdrOf i) (bodyOf i) (brOf i)) :
    ∀ i, i < len → (hdrOf i).height = (i : Int) + 1 := by
  intro i
  induction i with
  | zero =>
      intro h0
      have hv := (ev 0 h0).valid.height
      rw [(ev 0 h0).par] at hv
      have hp : prevHdrAt g hdrOf 0 = g := rfl
      rw [hp, hg] at hv
      rw [hv]
      norm_num
  | succ m ih =>
      intro hm1
      have hm : m < len := by omega
      have hv := (ev (m + 1) hm1).valid.height
      rw [(ev (m + 1) hm1).par] at hv
      have hp : prevHdrAt g hdrOf (m + 1) = hdrOf m := rfl
      rw [hp, ih hm] at hv
      rw [hv]
      push_cast
      ring

def PositionCollision (V : ProofSystem) (cfg : Config) (w : StepWitness V)
    (hdr : Protocol.Header) : Prop :=
  ∃ (h : Specie.Machines.PowSpec.RawHeader) (pn pe : List Nat),
    Specie.Machines.PowSpec.decodeHeader w.powWords = some h
      ∧ Specie.Machines.PowSpec.powPreimage h = some pe
      ∧ Specie.Machines.PowSpec.powPreimage (rawOf hdr) = some pn
      ∧ pn ≠ pe
      ∧ Specie.Machines.Blake3.blake3Chunk pn = Specie.Machines.Blake3.blake3Chunk pe

def TwoPositionCollision (V : ProofSystem) (w₁ w₂ : StepWitness V) : Prop :=
  ∃ (h₁ h₂ : Specie.Machines.PowSpec.RawHeader) (p₁ p₂ : List Nat),
    Specie.Machines.PowSpec.decodeHeader w₁.powWords = some h₁
      ∧ Specie.Machines.PowSpec.decodeHeader w₂.powWords = some h₂
      ∧ Specie.Machines.PowSpec.powPreimage h₁ = some p₁ ∧ Specie.Machines.PowSpec.powPreimage h₂ = some p₂
      ∧ p₁ ≠ p₂ ∧ Specie.Machines.Blake3.blake3Chunk p₁ = Specie.Machines.Blake3.blake3Chunk p₂

structure ChainWitness (V : ProofSystem) (cfg : Config) (Q : Params) (H : Prim)
    (BV : Word → BurnPI → Prop) (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (Rest : BridgeM → Prop) (g : Protocol.Header) (coins₀ : RingCoins) (agg : V.Proof) : Type where
  len : Nat
  len_pos : 0 < len
  pf : Nat → V.Proof
  top : pf (len - 1) = agg
  wit : Nat → StepWitness V
  ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM
  hdrOf : Nat → Protocol.Header
  bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness
  brOf : Nat → BridgeM
  verified : ∀ i, i < len → V.InnerVerified cfg.vkTag (pf i)
  constraints : ∀ i, i < len → StepConstraints V cfg (V.pisOf (pf i)) (wit i)
  stepComps : ∀ i, i < len → StepComponents V cfg (V.pisOf (pf i)) (wit i)
  workComps : ∀ i, i < len → WorkComponents V cfg (wit i)
  blockComps : ∀ i, i < len → BlockComponents V cfg (wit i)
  nbitsComps : ∀ i, i < len → NBitsComponents V (wit i)
  powComps : ∀ i, i < len → PowWordsComponents V cfg (V.pisOf (pf i)) (wit i)
  base_cond : (wit 0).cond = 0
  link_cond : ∀ i, 0 < i → i < len → (wit i).cond = 1
  pred : ∀ i, i + 1 < len → V.pisOf (pf i) = (wit (i + 1)).inner
  enc : ∀ i, i < len →
    (wit i).nbitsLo + 65536 * (wit i).nbitsHi = (hdrOf i).nBits.toNat
  tgtOf : Nat → Nat
  tgt_decodes : ∀ i, i < len → Specie.Machines.PowSpec.targetOfNBits (hdrOf i).nBits.toNat = some (tgtOf i)
  evidence : ∀ i, i < len →
    BlockEvidence Q H BV E dec Rest (prevHdrAt g hdrOf i) (stAt H bodyOf i)
      (ringAt H ctxOf hdrOf bodyOf i) (brAt brOf i) (scAt H coins₀ hdrOf bodyOf i)
      (ctxOf i) (hdrOf i) (bodyOf i) (brOf i)
  binding : ∀ i, i < len →
    NodeBinding V H (pf i) (wit i) (prevHdrAt g hdrOf i) (stAt H bodyOf i)
      (ringAt H ctxOf hdrOf bodyOf i) (hdrOf i)


def ChainWitness.SomeCollision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) : Prop :=
  ∃ i, i < CW.len ∧ PositionCollision V cfg (CW.wit i) (CW.hdrOf i)

theorem boundPath_at_position {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) :
    ∀ i, i < CW.len →
      BoundPath V cfg Q H BV E dec Rest g coins₀ (CW.pf i) (CW.pf 0)
        (prevHdrAt g CW.hdrOf (i + 1)) (stAt H CW.bodyOf (i + 1))
        (ringAt H CW.ctxOf CW.hdrOf CW.bodyOf (i + 1)) (brAt CW.brOf (i + 1))
        (scAt H coins₀ CW.hdrOf CW.bodyOf (i + 1)) (coinsAt coins₀ CW.hdrOf CW.bodyOf (i + 1))
        (bsUpTo CW.hdrOf CW.bodyOf CW.tgtOf (i + 1)) := by
  intro i
  induction i with
  | zero =>
      intro h0
      rw [show bsUpTo CW.hdrOf CW.bodyOf CW.tgtOf 1
            = [(CW.hdrOf 0, CW.bodyOf 0, Specie.Block.NBitsGadget.beValue (CW.wit 0).targetBits)] from by
          rw [show (1 : Nat) = 0 + 1 from rfl, bsUpTo_succ]
          simp [bsUpTo, witness_target_is_header_decode (CW.nbitsComps 0 h0) (CW.enc 0 h0)
            (CW.tgt_decodes 0 h0)]]
      exact BoundPath.base (CW.verified 0 h0) (CW.constraints 0 h0) (CW.stepComps 0 h0)
        (CW.workComps 0 h0) (CW.blockComps 0 h0) (CW.nbitsComps 0 h0) (CW.powComps 0 h0) CW.base_cond
        (CW.enc 0 h0) (CW.evidence 0 h0) (CW.binding 0 h0)
  | succ i ih =>
      intro hlt
      have hi : i < CW.len := by omega
      rw [bsUpTo_succ, witness_target_is_header_decode (CW.nbitsComps (i + 1) hlt)
        (CW.enc (i + 1) hlt) (CW.tgt_decodes (i + 1) hlt) |>.symm]
      exact BoundPath.link (CW.verified (i + 1) hlt) (CW.constraints (i + 1) hlt)
        (CW.stepComps (i + 1) hlt) (CW.workComps (i + 1) hlt) (CW.blockComps (i + 1) hlt)
        (CW.nbitsComps (i + 1) hlt) (CW.powComps (i + 1) hlt)
        (CW.link_cond (i + 1) (by omega) hlt)
        (CW.pred i hlt) (CW.verified i hi) (CW.enc (i + 1) hlt) (CW.evidence (i + 1) hlt)
        (CW.binding (i + 1) hlt) (ih hi)

theorem boundPath_of_chainWitness {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) :
    BoundPath V cfg Q H BV E dec Rest g coins₀ agg (CW.pf 0)
      (prevHdrAt g CW.hdrOf CW.len) (stAt H CW.bodyOf CW.len)
      (ringAt H CW.ctxOf CW.hdrOf CW.bodyOf CW.len) (brAt CW.brOf CW.len)
      (scAt H coins₀ CW.hdrOf CW.bodyOf CW.len) (coinsAt coins₀ CW.hdrOf CW.bodyOf CW.len)
      (bsUpTo CW.hdrOf CW.bodyOf CW.tgtOf CW.len) := by
  have hlen : CW.len - 1 + 1 = CW.len := by have := CW.len_pos; omega
  have h := boundPath_at_position CW (CW.len - 1) (by have := CW.len_pos; omega)
  rw [hlen, CW.top] at h
  exact h

theorem full_history_of_chainWitness {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (WF : WorkFieldTraceOf V cfg)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop}
    {g : Protocol.Header} (hg : g.height = 0)
    {coins₀ : RingCoins} (hring0 : ∀ k, coins₀ k = [])
    (rinv : RingInv H coins₀ genesisRing)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) :
    HistoryFacts cfg Q H BV E dec g coins₀ tip agg (CW.pf 0)
      (prevHdrAt g CW.hdrOf CW.len) (stAt H CW.bodyOf CW.len)
      (ringAt H CW.ctxOf CW.hdrOf CW.bodyOf CW.len) (brAt CW.brOf CW.len)
      (scAt H coins₀ CW.hdrOf CW.bodyOf CW.len) (coinsAt coins₀ CW.hdrOf CW.bodyOf CW.len)
      (bsUpTo CW.hdrOf CW.bodyOf CW.tgtOf CW.len) :=
  full_history_of_bound_path S WF hg hring0 rinv tip agg hacc (boundPath_of_chainWitness CW)


theorem chainWitness_decodes {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < CW.len) :
    Specie.Machines.PowSpec.DomainOk (CW.wit i).powWords
      ∧ (∃ h, Specie.Machines.PowSpec.decodeHeader (CW.wit i).powWords = some h
          ∧ Specie.Machines.PowSpec.HeaderWF h ∧ Specie.Machines.PowSpec.powLimbs h = (CW.wit i).powWords)
      ∧ cfg.powIdOf (CW.wit i).powWords = (V.pisOf (CW.pf i)).idLatest :=
  ⟨Specie.Block.AggInterface.domainOk_of_powWords (CW.powComps i hi) R,
   Specie.Block.AggInterface.powWords_decodes (CW.powComps i hi) R,
   (CW.powComps i hi).id_combined⟩

theorem chainWitness_same_or_blake3_collision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) {i j : Nat}
    (hi : i < CW.len) (hj : j < CW.len)
    (hid : (V.pisOf (CW.pf i)).idLatest = (V.pisOf (CW.pf j)).idLatest) :
    (CW.wit i).powWords = (CW.wit j).powWords
      ∨ TwoPositionCollision V (CW.wit i) (CW.wit j) := by
  by_cases he : (CW.wit i).powWords = (CW.wit j).powWords
  · exact Or.inl he
  · refine Or.inr (Specie.Block.AggInterface.blake3_collision_of_powId_eq_prov I
      (Specie.Block.AggInterface.domainOk_of_powWords (CW.powComps i hi) R)
      (Specie.Block.AggInterface.domainOk_of_powWords (CW.powComps j hj) R) he ?_)
    rw [(CW.powComps i hi).id_combined, (CW.powComps j hj).id_combined]
    exact hid

theorem chainWitness_decoded_nBits {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < CW.len) :
    (Specie.Machines.PowSpec.decodedHeader (CW.wit i).powWords).nBits
      = (CW.wit i).nbitsLo + 65536 * (CW.wit i).nbitsHi :=
  Specie.Block.AggInterface.decoded_nBits (CW.powComps i hi) R O

theorem chainWitness_decoded_roots {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < CW.len)
    (k : Nat) (hk : k < 12) :
    (Specie.Machines.PowSpec.rootLimbs (Specie.Machines.PowSpec.decodedHeader (CW.wit i).powWords).stateRoot).getD k 0
        = (V.pisOf (CW.pf i)).rLatest.getD k 0
      ∧ (Specie.Machines.PowSpec.rootLimbs (Specie.Machines.PowSpec.decodedHeader (CW.wit i).powWords).ringRoot).getD k 0
        = (V.pisOf (CW.pf i)).qLatest.getD k 0 :=
  ⟨Specie.Block.AggInterface.decoded_stateRoot_at (CW.powComps i hi) R O k hk,
   Specie.Block.AggInterface.decoded_ringRoot_at (CW.powComps i hi) R O k hk⟩

theorem chainWitness_headers_eq_of_powWords_eq {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) {i j : Nat}
    (he : (CW.wit i).powWords = (CW.wit j).powWords) :
    Specie.Machines.PowSpec.decodeHeader (CW.wit i).powWords = Specie.Machines.PowSpec.decodeHeader (CW.wit j).powWords :=
  congrArg Specie.Machines.PowSpec.decodeHeader he


theorem bytes32OfLimbs16_eq_unbytes16 {l : List Nat} (h : l.length = 16) :
    bytes32OfLimbs16 l = Specie.Machines.PowSpec.unbytes16 l := by
  refine List.ext_getElem (by simp [bytes32OfLimbs16, Specie.Machines.PowSpec.unbytes16_length, h]) ?_
  intro k h1 h2
  have hk : k < 32 := by simpa [bytes32OfLimbs16] using h1
  rw [← Specie.GetD.eq_getElem _ 0 h1, ← Specie.GetD.eq_getElem _ 0 h2,
    Specie.Machines.PowSpec.unbytes16_getD l k (by rw [h]; omega)]
  simp only [bytes32OfLimbs16]
  exact getD_range_map 32 _ k hk

theorem bytes32OfLimbs16_bytes16 {b : List Nat} (hlen : b.length = 32) (hb : Specie.Machines.PowSpec.Bytes b) :
    bytes32OfLimbs16 (Specie.Machines.PowSpec.bytes16 b) = b := by
  rw [bytes32OfLimbs16_eq_unbytes16 (Specie.Machines.PowSpec.bytes16_length 16 b (by rw [hlen]))]
  exact Specie.Machines.PowSpec.unbytes16_bytes16 16 b (by rw [hlen]) hb

theorem bytes32OfLimbs16_congr {l l' : List Nat} (h : ∀ j, j < 16 → l.getD j 0 = l'.getD j 0) :
    bytes32OfLimbs16 l = bytes32OfLimbs16 l' := by
  simp only [bytes32OfLimbs16]
  refine List.map_congr_left ?_
  intro k hk
  have hk32 : k < 32 := by simpa using hk
  rw [h (k / 2) (by omega)]

theorem chainWitness_idLimbs16 {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < CW.len) :
    IdLimbs16 (V.pisOf (CW.pf i)).idLatest :=
  ⟨(Specie.Block.AggInterface.powId_len_and_bounded (CW.powComps i hi) R I).1,
   (Specie.Block.AggInterface.powId_len_and_bounded (CW.powComps i hi) R I).2⟩

theorem chainWitness_id_faithful {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < CW.len) :
    limbs16OfBytes32 (digestBytes32 (headerIdOf (CW.hdrOf i))) = (V.pisOf (CW.pf i)).idLatest :=
  id_limbs_recovered (chainWitness_idLimbs16 R I CW i hi) (CW.binding i hi).id_latest

theorem decoded_hashPrev_bytes {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (P : PowWordsComponents V cfg cur w) :
    (Specie.Machines.PowSpec.decodedHeader w.powWords).hashPrev = bytes32OfLimbs16 w.hashPrev := by
  obtain ⟨hsplit, hlen16, hlimbs⟩ := Specie.Block.AggInterface.decoded_hashPrev_split P R O
  rw [hsplit, ← bytes32OfLimbs16_eq_unbytes16 hlen16]
  exact bytes32OfLimbs16_congr hlimbs

theorem chainWitness_decoded_hashPrev {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < CW.len) :
    (Specie.Machines.PowSpec.decodedHeader (CW.wit i).powWords).hashPrev
      = digestBytes32 (headerIdOf (prevHdrAt g CW.hdrOf i)) := by
  rw [decoded_hashPrev_bytes R O (CW.powComps i hi)]
  exact ((CW.binding i hi).hash_prev).symm

theorem chainWitness_parent_pointer_agrees {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < CW.len) :
    (Specie.Machines.PowSpec.decodedHeader (CW.wit i).powWords).hashPrev = (rawOf (CW.hdrOf i)).hashPrev := by
  rw [chainWitness_decoded_hashPrev R O CW i hi]
  show _ = digestBytes32 (CW.hdrOf i).prevId
  rw [(CW.evidence i hi).valid.prev, (CW.evidence i hi).par]

theorem chainWitness_link_backward {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i + 1 < CW.len) :
    (Specie.Machines.PowSpec.decodedHeader (CW.wit (i + 1)).powWords).hashPrev
      = bytes32OfLimbs16 (V.pisOf (CW.pf i)).idLatest := by
  rw [chainWitness_decoded_hashPrev R O CW (i + 1) hi]
  show digestBytes32 (headerIdOf (CW.hdrOf i)) = _
  exact (CW.binding i (by omega)).id_latest

theorem match_of_id_agreement {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    {hdr : Protocol.Header}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (P : PowWordsComponents V cfg cur w)
    (hpow : Specie.Machines.PowSpec.powValid Specie.Machines.PowSpec.realBlake3 (rawOf hdr))
    (hid : digestBytes32 (headerIdOf hdr) = bytes32OfLimbs16 cur.idLatest) :
    Specie.Machines.PowSpec.decodeHeader w.powWords = some (rawOf hdr)
      ∨ PositionCollision V cfg w hdr := by
  obtain ⟨hx, hd, hwf, -⟩ := Specie.Block.AggInterface.powWords_decodes P R
  obtain ⟨pe, hpe⟩ := Specie.Machines.PowSpec.powPreimage_isSome_of_decode hd
  obtain ⟨wn, pn, tn, hpn, -, -⟩ := hpow
  have hcomb : cur.idLatest = Specie.Machines.PowSpec.bytes16 (Specie.Machines.Blake3.blake3Chunk pe) := by
    rw [← P.id_combined]
    exact I.agrees _ _ _ hd hpe
  have hnat : headerIdOf hdr = digestWord (Specie.Machines.Blake3.blake3Chunk pn) := by
    unfold headerIdOf
    rw [hpn]
  have hdig : Specie.Machines.Blake3.blake3Chunk pn = Specie.Machines.Blake3.blake3Chunk pe := by
    have hb := hid
    rw [hnat, digestBytes32_digestWord _ (Specie.Machines.Blake3.blake3Chunk_length pn)
        (Specie.Machines.Blake3.blake3Chunk_bytes pn), hcomb,
      bytes32OfLimbs16_bytes16 (b := Specie.Machines.Blake3.blake3Chunk pe)
        (Specie.Machines.Blake3.blake3Chunk_length pe) (Specie.Machines.Blake3.blake3Chunk_bytes pe)] at hb
    exact hb
  by_cases hp : pn = pe
  · refine Or.inl ?_
    have hh : rawOf hdr = hx := Specie.Machines.PowSpec.rawHeader_eq_of_preimage_eq wn hwf hpn hpe hp
    rw [hd, hh]
  ·
    exact Or.inr ⟨hx, pn, pe, hd, hpe, hpn, hp, hdig⟩

theorem chainWitness_matches_or_collision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < CW.len) :
    Specie.Machines.PowSpec.decodeHeader (CW.wit i).powWords = some (rawOf (CW.hdrOf i))
      ∨ CW.SomeCollision :=
  Or.imp_right (fun hc => ⟨i, hi, hc⟩)
    (match_of_id_agreement R I (CW.powComps i hi) ((CW.evidence i hi).valid.pow)
      ((CW.binding i hi).id_latest))

theorem chainWitness_tip_matches_or_collision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg)
    (tip : TipValues) (hacc : Accepted V cfg tip agg) :
    (Specie.Machines.PowSpec.decodeHeader (CW.wit (CW.len - 1)).powWords
          = some (rawOf (CW.hdrOf (CW.len - 1)))
        ∧ cfg.powIdOf (CW.wit (CW.len - 1)).powWords = tip.id
        ∧ digestBytes32 (headerIdOf (CW.hdrOf (CW.len - 1))) = bytes32OfLimbs16 tip.id)
      ∨ CW.SomeCollision := by
  have hi : CW.len - 1 < CW.len := by have := CW.len_pos; omega
  have hid : (V.pisOf (CW.pf (CW.len - 1))).idLatest = tip.id := by
    rw [CW.top]
    exact hacc.2.2.2.1.2.2.2.1
  rcases chainWitness_matches_or_collision R I CW (CW.len - 1) hi with hm | hcoll
  · refine Or.inl ⟨hm, ?_, ?_⟩
    · rw [(CW.powComps (CW.len - 1) hi).id_combined]
      exact hid
    · rw [← hid]
      exact (CW.binding (CW.len - 1) hi).id_latest
  · exact Or.inr hcoll

theorem chainWitness_native_height {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (hg : g.height = 0) (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) :
    ∀ i, i < CW.len → (CW.hdrOf i).height = (i : Int) + 1 :=
  native_height_of_evidence hg CW.evidence

theorem chainWitness_fold_height {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (hg : g.height = 0) (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg)
    (i : Nat) (hi : i < CW.len) :
    ((V.pisOf (CW.pf i)).height : Int) = (i : Int) + 1 := by
  rw [(CW.binding i hi).height]
  exact chainWitness_native_height hg CW i hi

theorem chainWitness_position_identified {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg) (hg : g.height = 0)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < CW.len) :
    (Specie.Machines.PowSpec.decodeHeader (CW.wit i).powWords = some (rawOf (CW.hdrOf i))
        ∧ (CW.hdrOf i).height = (i : Int) + 1
        ∧ ((V.pisOf (CW.pf i)).height : Int) = (i : Int) + 1
        ∧ (Specie.Machines.PowSpec.decodedHeader (CW.wit i).powWords).hashPrev
            = digestBytes32 (headerIdOf (prevHdrAt g CW.hdrOf i)))
      ∨ CW.SomeCollision := by
  rcases chainWitness_matches_or_collision R I CW i hi with hm | hcoll
  · exact Or.inl ⟨hm, chainWitness_native_height hg CW i hi, chainWitness_fold_height hg CW i hi,
      chainWitness_decoded_hashPrev R O CW i hi⟩
  · exact Or.inr hcoll


structure AnchoredWitness (V : ProofSystem) (cfg : Config) (Q : Params) (H : Prim)
    (BV : Word → BurnPI → Prop) (E : Word → Specie.Machines.MsgLane.Lanes)
    (dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (Rest : BridgeM → Prop) (g : Protocol.Header) (coins₀ : RingCoins) (agg : V.Proof) : Type where
  len : Nat
  len_pos : 0 < len
  pf : Nat → V.Proof
  top : pf (len - 1) = agg
  wit : Nat → StepWitness V
  ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM
  hdrOf : Nat → Protocol.Header
  bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness
  brOf : Nat → BridgeM
  constraints : ∀ i, i < len → StepConstraints V cfg (V.pisOf (pf i)) (wit i)
  powComps : ∀ i, i < len → PowWordsComponents V cfg (V.pisOf (pf i)) (wit i)
  base_cond : (wit 0).cond = 0
  link_cond : ∀ i, 0 < i → i < len → (wit i).cond = 1
  pred : ∀ i, i + 1 < len → V.pisOf (pf i) = (wit (i + 1)).inner
  evidence : ∀ i, i < len →
    BlockEvidence Q H BV E dec Rest (prevHdrAt g hdrOf i) (stAt H bodyOf i)
      (ringAt H ctxOf hdrOf bodyOf i) (brAt brOf i) (scAt H coins₀ hdrOf bodyOf i)
      (ctxOf i) (hdrOf i) (bodyOf i) (brOf i)
  tip_id : digestBytes32 (headerIdOf (hdrOf (len - 1)))
    = bytes32OfLimbs16 (V.pisOf (pf (len - 1))).idLatest

def AnchoredWitness.SomeCollision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) : Prop :=
  ∃ i, i < AW.len ∧ PositionCollision V cfg (AW.wit i) (AW.hdrOf i)

def ChainWitness.toAnchored {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) :
    AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg where
  len := CW.len
  len_pos := CW.len_pos
  pf := CW.pf
  top := CW.top
  wit := CW.wit
  ctxOf := CW.ctxOf
  hdrOf := CW.hdrOf
  bodyOf := CW.bodyOf
  brOf := CW.brOf
  constraints := CW.constraints
  powComps := CW.powComps
  base_cond := CW.base_cond
  link_cond := CW.link_cond
  pred := CW.pred
  evidence := CW.evidence
  tip_id := (CW.binding (CW.len - 1) (by have := CW.len_pos; omega)).id_latest

theorem anchored_id_agrees_step {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (j : Nat)
    (hj : 0 < j) (hjl : j < AW.len)
    (hid : digestBytes32 (headerIdOf (AW.hdrOf j))
      = bytes32OfLimbs16 (V.pisOf (AW.pf j)).idLatest) :
    (digestBytes32 (headerIdOf (AW.hdrOf (j - 1)))
        = bytes32OfLimbs16 (V.pisOf (AW.pf (j - 1))).idLatest)
      ∨ AW.SomeCollision := by
  rcases match_of_id_agreement R I (AW.powComps j hjl) ((AW.evidence j hjl).valid.pow) hid with
    hm | hc
  · refine Or.inl ?_
    have hdec : Specie.Machines.PowSpec.decodedHeader (AW.wit j).powWords = rawOf (AW.hdrOf j) :=
      Specie.Machines.PowSpec.decodedHeader_eq_of_decode hm
    have hsel := Specie.Block.AggDescent.id_continuity (AW.constraints j hjl) (AW.link_cond j hj hjl)
    have hpred := AW.pred (j - 1) (by omega)
    rw [show j - 1 + 1 = j from by omega] at hpred
    have hpa : prevHdrAt g AW.hdrOf j = AW.hdrOf (j - 1) := by
      obtain ⟨m, hm'⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      subst hm'
      simp [prevHdrAt]
    have hprev : (rawOf (AW.hdrOf j)).hashPrev
        = digestBytes32 (headerIdOf (AW.hdrOf (j - 1))) := by
      show digestBytes32 (AW.hdrOf j).prevId = _
      rw [(AW.evidence j hjl).valid.prev, (AW.evidence j hjl).par, hpa]
    rw [← hprev, ← hdec, decoded_hashPrev_bytes R O (AW.powComps j hjl), hsel, hpred]
  · exact Or.inr ⟨j, hjl, hc⟩

theorem anchored_id_agrees {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < AW.len) :
    (digestBytes32 (headerIdOf (AW.hdrOf i))
        = bytes32OfLimbs16 (V.pisOf (AW.pf i)).idLatest)
      ∨ AW.SomeCollision := by
  have key : ∀ k i, i + k = AW.len - 1 →
      (digestBytes32 (headerIdOf (AW.hdrOf i))
          = bytes32OfLimbs16 (V.pisOf (AW.pf i)).idLatest)
        ∨ AW.SomeCollision := by
    intro k
    induction k with
    | zero =>
        intro i hik
        have : i = AW.len - 1 := by omega
        subst this
        exact Or.inl AW.tip_id
    | succ m ih =>
        intro i hik
        have hup : i + 1 + m = AW.len - 1 := by omega
        rcases ih (i + 1) hup with hag | hc
        · have hlt : i + 1 < AW.len := by have := AW.len_pos; omega
          have h := anchored_id_agrees_step R O I AW (i + 1) (by omega) hlt hag
          simpa using h
        · exact Or.inr hc
  exact key (AW.len - 1 - i) i (by have := AW.len_pos; omega)

theorem anchored_matches_or_collision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < AW.len) :
    Specie.Machines.PowSpec.decodeHeader (AW.wit i).powWords = some (rawOf (AW.hdrOf i))
      ∨ AW.SomeCollision := by
  rcases anchored_id_agrees R O I AW i hi with hag | hc
  · exact Or.imp_right (fun hcp => ⟨i, hi, hcp⟩)
      (match_of_id_agreement R I (AW.powComps i hi) ((AW.evidence i hi).valid.pow) hag)
  · exact Or.inr hc

theorem anchored_tip_is_accepted {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg)
    (tip : TipValues) (hacc : Accepted V cfg tip agg) :
    digestBytes32 (headerIdOf (AW.hdrOf (AW.len - 1))) = bytes32OfLimbs16 tip.id := by
  have hid : (V.pisOf (AW.pf (AW.len - 1))).idLatest = tip.id := by
    rw [AW.top]
    exact hacc.2.2.2.1.2.2.2.1
  rw [AW.tip_id, hid]


theorem anchoredWitness_of_foldAligned {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (F : Specie.Block.AggDescent.FoldAligned V cfg agg len pf wit)
    (ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
    (hdrOf : Nat → Protocol.Header) (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness)
    (brOf : Nat → BridgeM)
    (ev : ∀ i, i < len →
      BlockEvidence Q H BV E dec Rest (prevHdrAt g hdrOf i) (stAt H bodyOf i)
        (ringAt H ctxOf hdrOf bodyOf i) (brAt brOf i) (scAt H coins₀ hdrOf bodyOf i)
        (ctxOf i) (hdrOf i) (bodyOf i) (brOf i))
    (htip : digestBytes32 (headerIdOf (hdrOf (len - 1)))
      = bytes32OfLimbs16 (V.pisOf (pf (len - 1))).idLatest) :
    ∃ AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg,
      Specie.Block.AggDescent.FoldAligned V cfg agg AW.len AW.pf AW.wit
        ∧ AW.len = len ∧ AW.pf = pf ∧ AW.wit = wit
        ∧ AW.ctxOf = ctxOf ∧ AW.hdrOf = hdrOf ∧ AW.bodyOf = bodyOf ∧ AW.brOf = brOf :=
  ⟨{ len := len
     len_pos := F.len_pos
     pf := pf
     top := F.top
     wit := wit
     ctxOf := ctxOf
     hdrOf := hdrOf
     bodyOf := bodyOf
     brOf := brOf
     constraints := F.constraints
     powComps := F.powComps
     base_cond := F.base_cond
     link_cond := F.link_cond
     pred := F.pred
     evidence := ev
     tip_id := htip },
   F, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem anchoredWitness_of_accepted {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ len pf wit, Specie.Block.AggDescent.FoldAligned V cfg agg len pf wit
      ∧ ∀ (ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
          (hdrOf : Nat → Protocol.Header) (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness)
          (brOf : Nat → BridgeM),
          (∀ i, i < len →
            BlockEvidence Q H BV E dec Rest (prevHdrAt g hdrOf i) (stAt H bodyOf i)
              (ringAt H ctxOf hdrOf bodyOf i) (brAt brOf i) (scAt H coins₀ hdrOf bodyOf i)
              (ctxOf i) (hdrOf i) (bodyOf i) (brOf i)) →
          digestBytes32 (headerIdOf (hdrOf (len - 1)))
              = bytes32OfLimbs16 (V.pisOf (pf (len - 1))).idLatest →
          ∃ AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg,
            Specie.Block.AggDescent.FoldAligned V cfg agg AW.len AW.pf AW.wit
              ∧ AW.len = len ∧ AW.pf = pf ∧ AW.wit = wit
              ∧ AW.ctxOf = ctxOf ∧ AW.hdrOf = hdrOf ∧ AW.bodyOf = bodyOf ∧ AW.brOf = brOf := by
  obtain ⟨len, pf, wit, F⟩ := Specie.Block.AggDescent.foldAligned_of_accepted S hist tip agg hacc
  exact ⟨len, pf, wit, F, fun ctxOf hdrOf bodyOf brOf ev htip =>
    anchoredWitness_of_foldAligned F ctxOf hdrOf bodyOf brOf ev htip⟩

theorem anchoredWitness_of_accepted_at_tip_height {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg)
    (ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
    (hdrOf : Nat → Protocol.Header) (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness)
    (brOf : Nat → BridgeM)
    (ev : ∀ i, i < tip.height →
      BlockEvidence Q H BV E dec Rest (prevHdrAt g hdrOf i) (stAt H bodyOf i)
        (ringAt H ctxOf hdrOf bodyOf i) (brAt brOf i) (scAt H coins₀ hdrOf bodyOf i)
        (ctxOf i) (hdrOf i) (bodyOf i) (brOf i))
    (htip : digestBytes32 (headerIdOf (hdrOf (tip.height - 1))) = bytes32OfLimbs16 tip.id) :
    ∃ AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg,
      Specie.Block.AggDescent.FoldAligned V cfg agg AW.len AW.pf AW.wit
        ∧ AW.len = tip.height ∧ AW.ctxOf = ctxOf ∧ AW.hdrOf = hdrOf
        ∧ AW.bodyOf = bodyOf ∧ AW.brOf = brOf := by
  obtain ⟨len, pf, wit, F⟩ := Specie.Block.AggDescent.foldAligned_of_accepted S hist tip agg hacc
  have hlen : len = tip.height := Specie.Block.AggDescent.foldAligned_len_eq_tip_height S hist hacc F
  subst hlen
  have hid : (V.pisOf (pf (tip.height - 1))).idLatest = tip.id := by
    rw [F.top]
    exact hacc.2.2.2.1.2.2.2.1
  obtain ⟨AW, hF, h1, -, -, h4, h5, h6, h7⟩ :=
    anchoredWitness_of_foldAligned F ctxOf hdrOf bodyOf brOf ev (by rw [hid]; exact htip)
  exact ⟨AW, hF, h1, h4, h5, h6, h7⟩


theorem anchored_fold_height {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg)
    (HB : ∀ i, i < AW.len → Specie.Block.AggInterface.HeightBounded (V.pisOf (AW.pf i))) :
    ∀ i, i < AW.len → (V.pisOf (AW.pf i)).height = i + 1 := by
  intro i
  induction i with
  | zero =>
      intro h0
      have h := (AW.constraints 0 h0).height_field
      rw [AW.base_cond] at h
      have hp1 : (1 : Nat) % Specie.Block.AggInterface.p = 1 :=
        Nat.mod_eq_of_lt (by unfold Specie.Block.AggInterface.p Specie.Poseidon2.p; norm_num)
      rw [h]
      simp [hp1]
  | succ m ih =>
      intro hm1
      have hm : m < AW.len := by omega
      have hb : Specie.Block.AggInterface.HeightBounded (AW.wit (m + 1)).inner := by
        rw [← AW.pred m hm1]
        exact HB m hm
      have h := Specie.Block.AggDescent.height_succ_of_enabled (AW.constraints (m + 1) hm1)
        (AW.link_cond (m + 1) (by omega) hm1) hb
      rw [h, ← AW.pred m hm1, ih hm]

theorem anchored_native_height {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (hg : g.height = 0) (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) :
    ∀ i, i < AW.len → (AW.hdrOf i).height = (i : Int) + 1 :=
  native_height_of_evidence hg AW.evidence

theorem anchored_height_agrees {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (hg : g.height = 0) (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg)
    (HB : ∀ i, i < AW.len → Specie.Block.AggInterface.HeightBounded (V.pisOf (AW.pf i)))
    (i : Nat) (hi : i < AW.len) :
    ((V.pisOf (AW.pf i)).height : Int) = (AW.hdrOf i).height := by
  rw [anchored_fold_height AW HB i hi, anchored_native_height hg AW i hi]
  push_cast
  ring

theorem heightBounded_of_chainWitness {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    (CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg) :
    ∀ i, i < CW.len → Specie.Block.AggInterface.HeightBounded (V.pisOf (CW.pf i)) :=
  fun i hi => S.height_bounded_of_verified hist (CW.pf i) (CW.verified i hi)


theorem anchored_stateRoot_binding {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < AW.len)
    (CR : Specie.Block.PowHeaderRel.RootCanonical (AW.hdrOf i).stateRoot) (k : Fin 12) :
    ((AW.hdrOf i).stateRoot k = ((V.pisOf (AW.pf i)).rLatest.getD k.val 0 : Int))
      ∨ AW.SomeCollision := by
  rcases anchored_matches_or_collision R O I AW i hi with hm | hc
  · refine Or.inl ?_
    have hdec : Specie.Machines.PowSpec.decodedHeader (AW.wit i).powWords = rawOf (AW.hdrOf i) :=
      Specie.Machines.PowSpec.decodedHeader_eq_of_decode hm
    have h := Specie.Block.AggInterface.decoded_stateRoot_at (AW.powComps i hi) R O k.val k.isLt
    rw [hdec] at h
    rw [← Specie.Block.PowHeaderRel.rootLimbs_rootBytes48 CR k]
    exact congrArg (fun n : Nat => (n : Int)) h
  · exact Or.inr hc

theorem anchored_ringRoot_binding {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < AW.len)
    (CR : Specie.Block.PowHeaderRel.RootCanonical (AW.hdrOf i).ringRoot) (k : Fin 12) :
    ((AW.hdrOf i).ringRoot k = ((V.pisOf (AW.pf i)).qLatest.getD k.val 0 : Int))
      ∨ AW.SomeCollision := by
  rcases anchored_matches_or_collision R O I AW i hi with hm | hc
  · refine Or.inl ?_
    have hdec : Specie.Machines.PowSpec.decodedHeader (AW.wit i).powWords = rawOf (AW.hdrOf i) :=
      Specie.Machines.PowSpec.decodedHeader_eq_of_decode hm
    have h := Specie.Block.AggInterface.decoded_ringRoot_at (AW.powComps i hi) R O k.val k.isLt
    rw [hdec] at h
    rw [← Specie.Block.PowHeaderRel.rootLimbs_rootBytes48 CR k]
    exact congrArg (fun n : Nat => (n : Int)) h
  · exact Or.inr hc

theorem anchored_old_root_binding {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat)
    (hpos : 0 < i) (hi : i < AW.len)
    (CR : Specie.Block.PowHeaderRel.RootCanonical (AW.hdrOf (i - 1)).stateRoot) (k : Fin 12) :
    (H.treeRoot (stAt H AW.bodyOf i) k = ((AW.wit i).oldRoot.getD k.val 0 : Int))
      ∨ AW.SomeCollision := by
  rcases anchored_stateRoot_binding R O I AW (i - 1) (by omega) CR k with hb | hc
  · refine Or.inl ?_
    have hps := (AW.evidence i hi).valid.parent_state
    rw [(AW.evidence i hi).par] at hps
    have hpa : prevHdrAt g AW.hdrOf i = AW.hdrOf (i - 1) := by
      obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      subst hm
      simp [prevHdrAt]
    rw [hpa] at hps
    have hmux := Specie.Block.AggDescent.root_continuity (AW.constraints i hi) (AW.link_cond i hpos hi)
    have hpred := AW.pred (i - 1) (by omega)
    rw [show i - 1 + 1 = i from by omega] at hpred
    rw [hmux, ← hpred, ← hb, ← hps]
  · exact Or.inr hc

theorem anchored_entering_q_binding {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat)
    (hpos : 0 < i) (hi : i < AW.len)
    (CR : Specie.Block.PowHeaderRel.RootCanonical (AW.hdrOf (i - 1)).ringRoot) (k : Fin 12) :
    (RingModel.ringRootM 7 PZ (ringAt H AW.ctxOf AW.hdrOf AW.bodyOf i) k
        = ((AW.wit i).enteringQ.getD k.val 0 : Int))
      ∨ AW.SomeCollision := by
  rcases anchored_ringRoot_binding R O I AW (i - 1) (by omega) CR k with hb | hc
  · refine Or.inl ?_
    have hpr := (AW.evidence i hi).valid.parent_ring
    rw [(AW.evidence i hi).ring_eq, (AW.evidence i hi).par] at hpr
    have hpa : prevHdrAt g AW.hdrOf i = AW.hdrOf (i - 1) := by
      obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      subst hm
      simp [prevHdrAt]
    rw [hpa] at hpr
    have hmux := Specie.Block.AggDescent.q_continuity (AW.constraints i hi) (AW.link_cond i hpos hi)
    have hpred := AW.pred (i - 1) (by omega)
    rw [show i - 1 + 1 = i from by omega] at hpred
    rw [hmux, ← hpred, ← hb, ← hpr]
  · exact Or.inr hc


theorem anchored_stateRoot_binding_of_mapped {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < AW.len)
    (hm : Specie.Block.PowHeaderRel.HeaderIsMapped (AW.hdrOf i) (rawOf (AW.hdrOf i))) (k : Fin 12) :
    ((AW.hdrOf i).stateRoot k = ((V.pisOf (AW.pf i)).rLatest.getD k.val 0 : Int))
      ∨ AW.SomeCollision := by
  have hpow : Specie.Machines.PowSpec.powValid Specie.Machines.PowSpec.realBlake3 (rawOf (AW.hdrOf i)) :=
    (AW.evidence i hi).valid.pow
  exact anchored_stateRoot_binding R O I AW i hi
    (Specie.Block.PowHeaderRel.rootCanonical_of_mapped_wf hpow.1 hm).1 k

theorem anchored_ringRoot_binding_of_mapped {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < AW.len)
    (hm : Specie.Block.PowHeaderRel.HeaderIsMapped (AW.hdrOf i) (rawOf (AW.hdrOf i))) (k : Fin 12) :
    ((AW.hdrOf i).ringRoot k = ((V.pisOf (AW.pf i)).qLatest.getD k.val 0 : Int))
      ∨ AW.SomeCollision := by
  have hpow : Specie.Machines.PowSpec.powValid Specie.Machines.PowSpec.realBlake3 (rawOf (AW.hdrOf i)) :=
    (AW.evidence i hi).valid.pow
  exact anchored_ringRoot_binding R O I AW i hi
    (Specie.Block.PowHeaderRel.rootCanonical_of_mapped_wf hpow.1 hm).2 k

theorem anchored_old_root_binding_of_mapped {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat)
    (hpos : 0 < i) (hi : i < AW.len)
    (hm : Specie.Block.PowHeaderRel.HeaderIsMapped (AW.hdrOf (i - 1)) (rawOf (AW.hdrOf (i - 1)))) (k : Fin 12) :
    (H.treeRoot (stAt H AW.bodyOf i) k = ((AW.wit i).oldRoot.getD k.val 0 : Int))
      ∨ AW.SomeCollision := by
  have hpow : Specie.Machines.PowSpec.powValid Specie.Machines.PowSpec.realBlake3 (rawOf (AW.hdrOf (i - 1))) :=
    (AW.evidence (i - 1) (by omega)).valid.pow
  exact anchored_old_root_binding R O I AW i hpos hi
    (Specie.Block.PowHeaderRel.rootCanonical_of_mapped_wf hpow.1 hm).1 k

theorem anchored_entering_q_binding_of_mapped {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat)
    (hpos : 0 < i) (hi : i < AW.len)
    (hm : Specie.Block.PowHeaderRel.HeaderIsMapped (AW.hdrOf (i - 1)) (rawOf (AW.hdrOf (i - 1)))) (k : Fin 12) :
    (RingModel.ringRootM 7 PZ (ringAt H AW.ctxOf AW.hdrOf AW.bodyOf i) k
        = ((AW.wit i).enteringQ.getD k.val 0 : Int))
      ∨ AW.SomeCollision := by
  have hpow : Specie.Machines.PowSpec.powValid Specie.Machines.PowSpec.realBlake3 (rawOf (AW.hdrOf (i - 1))) :=
    (AW.evidence (i - 1) (by omega)).valid.pow
  exact anchored_entering_q_binding R O I AW i hpos hi
    (Specie.Block.PowHeaderRel.rootCanonical_of_mapped_wf hpow.1 hm).2 k

theorem all_or_collision {n : Nat} {P : Nat → Prop} {C : Prop}
    (h : ∀ i, i < n → P i ∨ C) : (∀ i, i < n → P i) ∨ C := by
  by_cases hc : C
  · exact Or.inr hc
  · exact Or.inl (fun i hi => (h i hi).resolve_right hc)

theorem matching_endpoint_of_accepted {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg) (hg : g.height = 0)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg)
    (ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
    (hdrOf : Nat → Protocol.Header) (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness)
    (brOf : Nat → BridgeM)
    (ev : ∀ i, i < tip.height →
      BlockEvidence Q H BV E dec Rest (prevHdrAt g hdrOf i) (stAt H bodyOf i)
        (ringAt H ctxOf hdrOf bodyOf i) (brAt brOf i) (scAt H coins₀ hdrOf bodyOf i)
        (ctxOf i) (hdrOf i) (bodyOf i) (brOf i))
    (htip : digestBytes32 (headerIdOf (hdrOf (tip.height - 1))) = bytes32OfLimbs16 tip.id)
    (hmap : ∀ i, i < tip.height → Specie.Block.PowHeaderRel.HeaderIsMapped (hdrOf i) (rawOf (hdrOf i))) :
    ∃ AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg,
      Specie.Block.AggDescent.FoldAligned V cfg agg AW.len AW.pf AW.wit
        ∧ AW.len = tip.height ∧ AW.ctxOf = ctxOf ∧ AW.hdrOf = hdrOf
        ∧ AW.bodyOf = bodyOf ∧ AW.brOf = brOf
        ∧ (∀ i, i < AW.len → ((V.pisOf (AW.pf i)).height : Int) = (AW.hdrOf i).height)
        ∧ ((∀ i, i < AW.len →
              Specie.Machines.PowSpec.decodeHeader (AW.wit i).powWords = some (rawOf (AW.hdrOf i))
              ∧ (∀ k : Fin 12,
                  (AW.hdrOf i).stateRoot k = ((V.pisOf (AW.pf i)).rLatest.getD k.val 0 : Int))
              ∧ (∀ k : Fin 12,
                  (AW.hdrOf i).ringRoot k = ((V.pisOf (AW.pf i)).qLatest.getD k.val 0 : Int)))
            ∨ AW.SomeCollision) := by
  obtain ⟨AW, hF, hlen, hctx, hhdr, hbody, hbr⟩ :=
    anchoredWitness_of_accepted_at_tip_height S hist tip agg hacc ctxOf hdrOf bodyOf brOf ev htip
  have HB : ∀ i, i < AW.len → Specie.Block.AggInterface.HeightBounded (V.pisOf (AW.pf i)) :=
    Specie.Block.AggDescent.heightBounded_of_foldAligned S hist hF
  have hmap' : ∀ i, i < AW.len →
      Specie.Block.PowHeaderRel.HeaderIsMapped (AW.hdrOf i) (rawOf (AW.hdrOf i)) := by
    intro i hi
    rw [hlen] at hi
    rw [hhdr]
    exact hmap i hi
  refine ⟨AW, hF, hlen, hctx, hhdr, hbody, hbr, ?_, ?_⟩
  · intro i hi
    exact anchored_height_agrees hg AW HB i hi
  · refine all_or_collision (fun i hi => ?_)
    by_cases hc : AW.SomeCollision
    · exact Or.inr hc
    · exact Or.inl
        ⟨(anchored_matches_or_collision R O I AW i hi).resolve_right hc,
         fun k => (anchored_stateRoot_binding_of_mapped R O I AW i hi (hmap' i hi) k).resolve_right hc,
         fun k => (anchored_ringRoot_binding_of_mapped R O I AW i hi (hmap' i hi) k).resolve_right hc⟩


theorem anchored_enc_or_collision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < AW.len) :
    ((AW.wit i).nbitsLo + 65536 * (AW.wit i).nbitsHi = (AW.hdrOf i).nBits.toNat)
      ∨ AW.SomeCollision := by
  rcases anchored_matches_or_collision R O I AW i hi with hm | hc
  · refine Or.inl ?_
    have hdec : Specie.Machines.PowSpec.decodedHeader (AW.wit i).powWords = rawOf (AW.hdrOf i) :=
      Specie.Machines.PowSpec.decodedHeader_eq_of_decode hm
    have h := Specie.Block.AggInterface.decoded_nBits (AW.powComps i hi) R O
    rw [hdec] at h
    exact h.symm
  · exact Or.inr hc

theorem anchored_target_or_collision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg)
    (F : Specie.Block.AggDescent.FoldAligned V cfg agg AW.len AW.pf AW.wit) (i : Nat) (hi : i < AW.len) :
    (Specie.Machines.PowSpec.targetOfNBits (AW.hdrOf i).nBits.toNat
        = some (Specie.Block.NBitsGadget.beValue (AW.wit i).targetBits))
      ∨ AW.SomeCollision := by
  rcases anchored_enc_or_collision R O I AW i hi with he | hc
  · refine Or.inl ?_
    have h := Specie.Block.AggInterface.step_target_bits_decode (F.nbitsComps i hi)
    rw [he] at h
    exact h
  · exact Or.inr hc

structure GenesisAnchors (V : ProofSystem) (H : Prim)
    (ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
    (hdrOf : Nat → Protocol.Header) (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness)
    (wit : Nat → StepWitness V) : Prop where
  state_root : ∀ k : Fin 12,
    H.treeRoot (stAt H bodyOf 0) k = ((wit 0).oldRoot.getD k.val 0 : Int)
  ring_root : ∀ k : Fin 12,
    RingModel.ringRootM 7 PZ (ringAt H ctxOf hdrOf bodyOf 0) k
      = ((wit 0).enteringQ.getD k.val 0 : Int)

structure GenesisConfigAnchors (V : ProofSystem) (cfg : Config) (H : Prim)
    (ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
    (hdrOf : Nat → Protocol.Header) (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop where
  state_root : ∀ k : Fin 12,
    H.treeRoot (stAt H bodyOf 0) k = (cfg.genesisRoot.getD k.val 0 : Int)
  ring_root : ∀ k : Fin 12,
    RingModel.ringRootM 7 PZ (ringAt H ctxOf hdrOf bodyOf 0) k
      = (cfg.qGenesis.getD k.val 0 : Int)

theorem genesisAnchors_of_config {V : ProofSystem} {cfg : Config} {H : Prim}
    {ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM}
    {hdrOf : Nat → Protocol.Header} {bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness}
    {tip : TipValues} {agg : V.Proof} (hacc : Accepted V cfg tip agg)
    {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (F : Specie.Block.AggDescent.FoldAligned V cfg agg len pf wit)
    (GA : GenesisConfigAnchors V cfg H ctxOf hdrOf bodyOf) :
    GenesisAnchors V H ctxOf hdrOf bodyOf wit where
  state_root := by
    intro k
    rw [GA.state_root k, Specie.Block.AggDescent.foldAligned_base_oldRoot_eq_genesis hacc F]
  ring_root := by
    intro k
    rw [GA.ring_root k, Specie.Block.AggDescent.foldAligned_base_enteringQ_eq_qGenesis F]

theorem anchored_hash_prev_or_collision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg) (i : Nat) (hi : i < AW.len) :
    (digestBytes32 (headerIdOf (prevHdrAt g AW.hdrOf i))
        = bytes32OfLimbs16 (AW.wit i).hashPrev)
      ∨ AW.SomeCollision := by
  rcases anchored_matches_or_collision R O I AW i hi with hm | hc
  · refine Or.inl ?_
    have hdec : Specie.Machines.PowSpec.decodedHeader (AW.wit i).powWords = rawOf (AW.hdrOf i) :=
      Specie.Machines.PowSpec.decodedHeader_eq_of_decode hm
    have hb := decoded_hashPrev_bytes R O (AW.powComps i hi)
    rw [hdec] at hb
    have hp : (rawOf (AW.hdrOf i)).hashPrev
        = digestBytes32 (headerIdOf (prevHdrAt g AW.hdrOf i)) := by
      show digestBytes32 (AW.hdrOf i).prevId = _
      rw [(AW.evidence i hi).valid.prev, (AW.evidence i hi).par]
    rw [← hp]
    exact hb
  · exact Or.inr hc

theorem anchored_nodeBinding_or_collision {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins} {agg : V.Proof}
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg) (hg : g.height = 0)
    (AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg)
    (HB : ∀ i, i < AW.len → Specie.Block.AggInterface.HeightBounded (V.pisOf (AW.pf i)))
    (GA : GenesisAnchors V H AW.ctxOf AW.hdrOf AW.bodyOf AW.wit)
    (hmap : ∀ i, i < AW.len →
      Specie.Block.PowHeaderRel.HeaderIsMapped (AW.hdrOf i) (rawOf (AW.hdrOf i)))
    (i : Nat) (hi : i < AW.len) :
    NodeBinding V H (AW.pf i) (AW.wit i) (prevHdrAt g AW.hdrOf i) (stAt H AW.bodyOf i)
        (ringAt H AW.ctxOf AW.hdrOf AW.bodyOf i) (AW.hdrOf i)
      ∨ AW.SomeCollision := by
  by_cases hc : AW.SomeCollision
  · exact Or.inr hc
  · refine Or.inl
      { height := anchored_height_agrees hg AW HB i hi
        hash_prev := (anchored_hash_prev_or_collision R O I AW i hi).resolve_right hc
        id_latest := (anchored_id_agrees R O I AW i hi).resolve_right hc
        r_latest := fun k =>
          (anchored_stateRoot_binding_of_mapped R O I AW i hi (hmap i hi) k).resolve_right hc
        q_latest := fun k =>
          (anchored_ringRoot_binding_of_mapped R O I AW i hi (hmap i hi) k).resolve_right hc
        old_root := ?_
        entering_q := ?_ }
    · intro k
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; exact GA.state_root k
      · exact (anchored_old_root_binding_of_mapped R O I AW i hpos hi
          (hmap (i - 1) (by omega)) k).resolve_right hc
    · intro k
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; exact GA.ring_root k
      · exact (anchored_entering_q_binding_of_mapped R O I AW i hpos hi
          (hmap (i - 1) (by omega)) k).resolve_right hc

theorem history_of_accepted_and_native {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true) (WF : WorkFieldTraceOf V cfg)
    (R : Specie.Block.AggInterface.ProductionPowLayout cfg) (O : Specie.Block.AggInterface.ProductionPowOffsets cfg)
    (I : Specie.Block.AggInterface.PowIdIdentified cfg)
    (hg : g.height = 0) (hring0 : ∀ k, coins₀ k = []) (rinv : RingInv H coins₀ genesisRing)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg)
    (ctxOf : Nat → Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM)
    (hdrOf : Nat → Protocol.Header) (bodyOf : Nat → Body Specie.Protocol.SigVerifyInst.SigWitness)
    (brOf : Nat → BridgeM)
    (ev : ∀ i, i < tip.height →
      BlockEvidence Q H BV E dec Rest (prevHdrAt g hdrOf i) (stAt H bodyOf i)
        (ringAt H ctxOf hdrOf bodyOf i) (brAt brOf i) (scAt H coins₀ hdrOf bodyOf i)
        (ctxOf i) (hdrOf i) (bodyOf i) (brOf i))
    (htip : digestBytes32 (headerIdOf (hdrOf (tip.height - 1))) = bytes32OfLimbs16 tip.id)
    (hmap : ∀ i, i < tip.height → Specie.Block.PowHeaderRel.HeaderIsMapped (hdrOf i) (rawOf (hdrOf i)))
    (GC : GenesisConfigAnchors V cfg H ctxOf hdrOf bodyOf) :
    ∃ AW : AnchoredWitness V cfg Q H BV E dec Rest g coins₀ agg,
      Specie.Block.AggDescent.FoldAligned V cfg agg AW.len AW.pf AW.wit
        ∧ AW.len = tip.height ∧ AW.ctxOf = ctxOf ∧ AW.hdrOf = hdrOf
        ∧ AW.bodyOf = bodyOf ∧ AW.brOf = brOf
        ∧ ((∃ CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg,
              CW.len = AW.len ∧ CW.pf = AW.pf ∧ CW.wit = AW.wit ∧ CW.ctxOf = AW.ctxOf
                ∧ CW.hdrOf = AW.hdrOf ∧ CW.bodyOf = AW.bodyOf ∧ CW.brOf = AW.brOf
                ∧ HistoryFacts cfg Q H BV E dec g coins₀ tip agg (CW.pf 0)
                    (prevHdrAt g CW.hdrOf CW.len) (stAt H CW.bodyOf CW.len)
                    (ringAt H CW.ctxOf CW.hdrOf CW.bodyOf CW.len) (brAt CW.brOf CW.len)
                    (scAt H coins₀ CW.hdrOf CW.bodyOf CW.len)
                    (coinsAt coins₀ CW.hdrOf CW.bodyOf CW.len)
                    (bsUpTo CW.hdrOf CW.bodyOf CW.tgtOf CW.len))
            ∨ AW.SomeCollision) := by
  obtain ⟨AW, hF, hlen, hctx, hhdr, hbody, hbr⟩ :=
    anchoredWitness_of_accepted_at_tip_height S hist tip agg hacc ctxOf hdrOf bodyOf brOf ev htip
  have HB : ∀ i, i < AW.len → Specie.Block.AggInterface.HeightBounded (V.pisOf (AW.pf i)) :=
    Specie.Block.AggDescent.heightBounded_of_foldAligned S hist hF
  have hmap' : ∀ i, i < AW.len →
      Specie.Block.PowHeaderRel.HeaderIsMapped (AW.hdrOf i) (rawOf (AW.hdrOf i)) := by
    intro i hi
    rw [hlen] at hi
    rw [hhdr]
    exact hmap i hi
  have GC' : GenesisConfigAnchors V cfg H AW.ctxOf AW.hdrOf AW.bodyOf := by
    rw [hctx, hhdr, hbody]
    exact GC
  have GA : GenesisAnchors V H AW.ctxOf AW.hdrOf AW.bodyOf AW.wit :=
    genesisAnchors_of_config hacc hF GC'
  refine ⟨AW, hF, hlen, hctx, hhdr, hbody, hbr, ?_⟩
  by_cases hc : AW.SomeCollision
  · exact Or.inr hc
  ·
    let CW : ChainWitness V cfg Q H BV E dec Rest g coins₀ agg :=
      { len := AW.len
        len_pos := AW.len_pos
        pf := AW.pf
        top := AW.top
        wit := AW.wit
        ctxOf := AW.ctxOf
        hdrOf := AW.hdrOf
        bodyOf := AW.bodyOf
        brOf := AW.brOf
        verified := hF.verified
        constraints := AW.constraints
        stepComps := hF.stepComps
        workComps := hF.workComps
        blockComps := hF.blockComps
        nbitsComps := hF.nbitsComps
        powComps := AW.powComps
        base_cond := AW.base_cond
        link_cond := AW.link_cond
        pred := AW.pred
        enc := fun i hi =>
          (anchored_enc_or_collision R O I AW i hi).resolve_right hc
        tgtOf := fun j => Specie.Block.NBitsGadget.beValue (AW.wit j).targetBits
        tgt_decodes := fun i hi =>
          (anchored_target_or_collision R O I AW hF i hi).resolve_right hc
        evidence := AW.evidence
        binding := fun i hi =>
          (anchored_nodeBinding_or_collision R O I hg AW HB GA hmap' i hi).resolve_right hc }
    exact Or.inl ⟨CW, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      full_history_of_chainWitness S WF hg hring0 rinv tip agg hacc CW⟩



theorem chained_two_blocks {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (WF : WorkFieldTraceOf V cfg)
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {g : Protocol.Header} {coins₀ : RingCoins}
    {a a' : V.Proof} {w wb : StepWitness V}
    {ctx₁ ctx₂ : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM}
    {hdr₁ hdr₂ : Protocol.Header} {body₁ body₂ : Body Specie.Protocol.SigVerifyInst.SigWitness}
    {bridge₁ bridge₂ : BridgeM}
    (hvb : V.InnerVerified cfg.vkTag a')
    (SCb : StepConstraints V cfg (V.pisOf a') wb) (SKb : StepComponents V cfg (V.pisOf a') wb)
    (SWb : WorkComponents V cfg wb) (SBb : BlockComponents V cfg wb)
    (SNb : NBitsComponents V wb) (SPb : PowWordsComponents V cfg (V.pisOf a') wb)
    (hc0 : wb.cond = 0)
    (encb : wb.nbitsLo + 65536 * wb.nbitsHi = hdr₁.nBits.toNat)
    (NBb : BlockEvidence Q H BV E dec Rest g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge
            Specie.Protocol.SupplyLedger.genesisLedger ctx₁ hdr₁ body₁ bridge₁)
    (NBdb : NodeBinding V H a' wb g Specie.Protocol.SupplyLedger.emptyState genesisRing hdr₁)
    (hv : V.InnerVerified cfg.vkTag a)
    (SC : StepConstraints V cfg (V.pisOf a) w) (SK : StepComponents V cfg (V.pisOf a) w)
    (SW : WorkComponents V cfg w) (SB : BlockComponents V cfg w)
    (SN : NBitsComponents V w) (SP : PowWordsComponents V cfg (V.pisOf a) w)
    (hc : w.cond = 1)
    (hpis : V.pisOf a' = w.inner)
    (enc : w.nbitsLo + 65536 * w.nbitsHi = hdr₂.nBits.toNat)
    (NB : BlockEvidence Q H BV E dec Rest
            hdr₁ (Specie.Protocol.ExecLink.nextState H Specie.Protocol.SupplyLedger.emptyState body₁)
            (ringNext 7 ctx₁.ring hdr₁.height (body₁.coinbase.map (fun c => commit H c))) bridge₁
            (Specie.Protocol.SupplyLedger.nextLedger H Specie.Protocol.SupplyLedger.genesisLedger body₁
              (mpsOf coins₀ (RingModel.slotOf 7 hdr₁.height) body₁.matured))
            ctx₂ hdr₂ body₂ bridge₂)
    (NBd : NodeBinding V H a w
            hdr₁ (Specie.Protocol.ExecLink.nextState H Specie.Protocol.SupplyLedger.emptyState body₁)
            (ringNext 7 ctx₁.ring hdr₁.height (body₁.coinbase.map (fun c => commit H c))) hdr₂) :
    CH Q H BV E dec g Specie.Protocol.SupplyLedger.emptyState genesisRing genesisBridge
      Specie.Protocol.SupplyLedger.genesisLedger coins₀ zeroGroups
      hdr₂ (Specie.Protocol.ExecLink.nextState H (Specie.Protocol.ExecLink.nextState H Specie.Protocol.SupplyLedger.emptyState body₁) body₂)
      (ringNext 7 ctx₂.ring hdr₂.height (body₂.coinbase.map (fun c => commit H c))) bridge₂
      (Specie.Protocol.SupplyLedger.nextLedger H
        (Specie.Protocol.SupplyLedger.nextLedger H Specie.Protocol.SupplyLedger.genesisLedger body₁
          (mpsOf coins₀ (RingModel.slotOf 7 hdr₁.height) body₁.matured)) body₂
        (mpsOf (coinsNext 7 coins₀ hdr₁.height body₁.coinbase)
          (RingModel.slotOf 7 hdr₂.height) body₂.matured))
      (coinsNext 7 (coinsNext 7 coins₀ hdr₁.height body₁.coinbase) hdr₂.height body₂.coinbase)
      (V.pisOf a).cum
      [(hdr₁, body₁, Specie.Block.NBitsGadget.beValue wb.targetBits),
       (hdr₂, body₂, Specie.Block.NBitsGadget.beValue w.targetBits)] := by
  have BP := BoundPath.link (coins₀ := coins₀) hv SC SK SW SB SN SP hc hpis hvb enc NB NBd
    (BoundPath.base (coins₀ := coins₀) hvb SCb SKb SWb SBb SNb SPb hc0 encb NBb NBdb)
  simpa using chained_of_boundPath S WF BP


theorem control_parent_must_match {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop}
    {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {prevHdr st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN : _}
    {b₁ b₂ : Protocol.Header} {body₁ body₂ : Body Specie.Protocol.SigVerifyInst.SigWitness} {T₁ T₂ : Nat}
    (hbad : b₂.prevId ≠ headerIdOf b₁)
    (Hh : CH Q H BV E dec prevHdr st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN
      [(b₁, body₁, T₁), (b₂, body₂, T₂)]) : False :=
  hbad (chainHistory_linked 7 Hh).2.2.1

theorem control_target_must_decode {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop}
    {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {prevHdr st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN : _}
    {b₁ b₂ : Protocol.Header} {body₁ body₂ : Body Specie.Protocol.SigVerifyInst.SigWitness} {T₁ T₂ : Nat}
    (hbad : Specie.Machines.PowSpec.targetOfNBits b₁.nBits.toNat ≠ some T₁)
    (Hh : CH Q H BV E dec prevHdr st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN
      [(b₁, body₁, T₁), (b₂, body₂, T₂)]) : False :=
  hbad (chainHistory_targets 7 Hh (b₁, body₁, T₁) (by simp)).2

theorem control_unguarded_supply_forces_constant_bridge_root {V : ProofSystem}
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {dec : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {Rest : BridgeM → Prop} {w : StepWitness V}
    {prevHdr : Protocol.Header} {st : State} {ring : RingModel.RingM}
    {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : RingCoins}
    (u : ∀ br : BridgeM, OneMoreBlock Q H BV E dec Rest w prevHdr st ring br sc coins) :
    ∀ br : BridgeM, bridgeRootM Q H br = prevHdr.bridgeRoot := by
  intro br
  obtain ⟨ctx, hdr, body, hpar, hring, hbr, -, -, ⟨bridge', -, -, Vb, -⟩, -⟩ := u br
  rw [← hbr, ← hpar]
  exact Vb.parent_bridge

end Specie.Block.AggFullHistory
