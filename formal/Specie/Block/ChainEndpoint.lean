import Specie.Block.ConcreteBlock
import Specie.Machines.ChainHistory

/-!
Consumer of the concrete endpoint: turns its result into one step of a block history.
The endpoint's premises are not restated and its proof is not re-run. The wrapper takes two
sub-formulas of the endpoint's conclusion, the existential carrying ValidBlock and the work
conjunction, exactly as stated there. It adds what the endpoint does not cover: the
parent, ring and bridge linkage, the supply-side suppliers and the two fold obligations.
It lives apart from ChainHistory so the history stays about any model-valid blocks.
This connects two statements; it does not discharge what either assumes, so a caller must
already hold the endpoint's conclusion.
-/

set_option autoImplicit false

namespace Specie.Block.ChainEndpoint

open Specie Specie.Protocol Specie.Block.BlockComposition Specie.Machines.BridgeModel
open Specie.Block.ConcreteBlock Specie.Protocol.ChainHistory Specie.Protocol.SupplyBlock
open Specie.Poseidon2 Specie.Block.PowHeaderRel Specie.Block.RegisterEnvelopeLink Specie.Block.BridgeInv Specie.Block.BridgeEnvelope
open Specie.Machines.LockAuth (Word ZERO)

/-- One-block history at a caller-named outgoing bridge state; the existential form derives from it. -/
theorem chained_one_block_of_endpoint_at
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM}
    {st : State} {hdr : Protocol.Header} {body : Body Specie.Protocol.SigVerifyInst.SigWitness}
    {prevHdr : Protocol.Header} {ring : RingModel.RingM} {br : BridgeM}
    {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : RingCoins} {is ws os : List Nat} {Tgt : Nat}
    {wt : Specie.Trace.Trace}
    (bridge' : BridgeM)
    (hmain :
      BridgeInv Q H bridge' ∧ BodyEnvelopeOk launchEnvelope body ∧
      ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
        (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel (RingModel.ringPopM 7)
        (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H)
        (ReleaseAcceptedM Q H BV)
        ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body)
        (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge')
    (hwork : 0 < Tgt ∧ ((hdr.nBits.toNat : Int) = hdr.nBits)
      ∧ Specie.Machines.PowSpec.targetOfNBits hdr.nBits.toNat = some Tgt
      ∧ (Specie.Machines.WorkUnique.workPiInt wt.pub_).toNat = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (work_weld : Specie.Machines.WorkSpec.ofGroups ws = (Specie.Machines.WorkUnique.workPiInt wt.pub_).toNat)
    (A : Specie.Machines.WorkSpec.AccChain 1 is ws os 0 0)
    (hpar : ctx.parent = prevHdr) (hring : ctx.ring = ring) (hbr : ctx.bridge = br)
    (hmaxcb : Q.MAXCB = 2)
    (hinz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (hrelnz : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (hsa : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree H (Specie.Protocol.SupplyLedger.runLedger sc body.txs k) tx) :
    Chained 7 Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel
      (RingModel.ringRootM 7 PZ) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
      prevHdr st ring br sc coins is
      hdr (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
      (Specie.Protocol.SupplyLedger.nextLedger H sc body
        (mpsOf coins (RingModel.slotOf 7 hdr.height) body.matured))
      (coinsNext 7 coins hdr.height body.coinbase) os
      [(hdr, body, Tgt)] :=
  Chained.step hpar hring hbr hmain.2.2 hmaxcb hinz hrelnz hsa
    (stepWork_of_endpoint hwork work_weld A)
    (Chained.nil hdr (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
      (Specie.Protocol.SupplyLedger.nextLedger H sc body (mpsOf coins (RingModel.slotOf 7 hdr.height) body.matured))
      (coinsNext 7 coins hdr.height body.coinbase) os)

/-- One-block Chained history from the endpoint's output, keeping the outgoing bridge state existential. -/
theorem chained_one_block_of_endpoint
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM}
    {st : State} {hdr : Protocol.Header} {body : Body Specie.Protocol.SigVerifyInst.SigWitness}
    {prevHdr : Protocol.Header} {ring : RingModel.RingM} {br : BridgeM}
    {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : RingCoins} {is ws os : List Nat} {Tgt : Nat}
    {wt : Specie.Trace.Trace}
    {Rest : BridgeM → Prop}
    (hmain : ∃ bridge' : BridgeM,
      BridgeInv Q H bridge' ∧ BodyEnvelopeOk launchEnvelope body ∧
      ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
        (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel (RingModel.ringPopM 7) (RingModel.ringStepM 7)
        (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
        ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body)
        (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
      ∧ Rest bridge')
    (hwork : 0 < Tgt ∧ ((hdr.nBits.toNat : Int) = hdr.nBits)
      ∧ Specie.Machines.PowSpec.targetOfNBits hdr.nBits.toNat = some Tgt
      ∧ (Specie.Machines.WorkUnique.workPiInt wt.pub_).toNat = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (work_weld : Specie.Machines.WorkSpec.ofGroups ws = (Specie.Machines.WorkUnique.workPiInt wt.pub_).toNat)
    (A : Specie.Machines.WorkSpec.AccChain 1 is ws os 0 0)
    (hpar : ctx.parent = prevHdr) (hring : ctx.ring = ring) (hbr : ctx.bridge = br)
    (hmaxcb : Q.MAXCB = 2)
    (hinz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (hrelnz : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (hsa : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree H (Specie.Protocol.SupplyLedger.runLedger sc body.txs k) tx) :
    ∃ bridge' : BridgeM,
      Chained 7 Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
        (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel
        (RingModel.ringRootM 7 PZ) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
        prevHdr st ring br sc coins is
        hdr (Specie.Protocol.ExecLink.nextState H st body)
        (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
        (Specie.Protocol.SupplyLedger.nextLedger H sc body
          (mpsOf coins (RingModel.slotOf 7 hdr.height) body.matured))
        (coinsNext 7 coins hdr.height body.coinbase) os
        [(hdr, body, Tgt)] := by
  obtain ⟨bridge', hrest⟩ := hmain
  exact ⟨bridge', chained_one_block_of_endpoint_at bridge'
    ⟨hrest.1, hrest.2.1, hrest.2.2.1⟩ hwork work_weld A hpar hring hbr hmaxcb hinz hrelnz hsa⟩


/-- Block 1's one-block history as the adapter concludes it, at outgoing bridge state b. -/
abbrev FirstHistory (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (E : Word → Specie.Machines.MsgLane.Lanes)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (ctx₁ : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM) (st : State)
    (hdr₁ : Protocol.Header) (body₁ : Body Specie.Protocol.SigVerifyInst.SigWitness) (prevHdr : Protocol.Header)
    (ring : RingModel.RingM) (br : BridgeM) (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : RingCoins)
    (is os₁ : List Nat) (Tgt₁ : Nat) (b : BridgeM) : Prop :=
  Chained 7 Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
    (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel
    (RingModel.ringRootM 7 PZ) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
    prevHdr st ring br sc coins is
    hdr₁ (Specie.Protocol.ExecLink.nextState H st body₁)
    (ringNext 7 ctx₁.ring hdr₁.height (body₁.coinbase.map (fun c => commit H c))) b
    (Specie.Protocol.SupplyLedger.nextLedger H sc body₁ (mpsOf coins (RingModel.slotOf 7 hdr₁.height) body₁.matured))
    (coinsNext 7 coins hdr₁.height body₁.coinbase) os₁
    [(hdr₁, body₁, Tgt₁)]

/-- Block 2's one-block history, from block 1's exit state to its own exit state. -/
abbrev SecondHistory (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (E : Word → Specie.Machines.MsgLane.Lanes)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (ctx₁ : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM) (st : State)
    (hdr₁ hdr₂ : Protocol.Header) (body₁ body₂ : Body Specie.Protocol.SigVerifyInst.SigWitness)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : RingCoins) (os₁ os₂ : List Nat) (Tgt₂ : Nat)
    (st₂ : State) (ring₂ : RingModel.RingM) (sc₂ : Specie.Protocol.SupplyLedger.StateCoins) (coins₂ : RingCoins)
    (b₁ b₂ : BridgeM) : Prop :=
  Chained 7 Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
    (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel
    (RingModel.ringRootM 7 PZ) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
    hdr₁ (Specie.Protocol.ExecLink.nextState H st body₁)
    (ringNext 7 ctx₁.ring hdr₁.height (body₁.coinbase.map (fun c => commit H c))) b₁
    (Specie.Protocol.SupplyLedger.nextLedger H sc body₁ (mpsOf coins (RingModel.slotOf 7 hdr₁.height) body₁.matured))
    (coinsNext 7 coins hdr₁.height body₁.coinbase) os₁
    hdr₂ st₂ ring₂ b₂ sc₂ coins₂ os₂
    [(hdr₂, body₂, Tgt₂)]

/-- Two adapter outputs compose into a two-block history, with block 2 guarded by block 1's history. -/
theorem chained_two_adapter_outputs
    {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {E : Word → Specie.Machines.MsgLane.Lanes}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {ctx₁ : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM}
    {st : State} {hdr₁ hdr₂ : Protocol.Header}
    {body₁ body₂ : Body Specie.Protocol.SigVerifyInst.SigWitness}
    {prevHdr : Protocol.Header} {ring : RingModel.RingM} {br : BridgeM}
    {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : RingCoins} {is os₁ os₂ : List Nat} {Tgt₁ Tgt₂ : Nat}
    {st₂ : State} {ring₂ : RingModel.RingM} {sc₂ : Specie.Protocol.SupplyLedger.StateCoins} {coins₂ : RingCoins}
    (h₁ : ∃ b₁ : BridgeM,
      FirstHistory Q H BV E base ctx₁ st hdr₁ body₁ prevHdr ring br sc coins is os₁ Tgt₁ b₁)
    (h₂ : ∀ b₁ : BridgeM,
      FirstHistory Q H BV E base ctx₁ st hdr₁ body₁ prevHdr ring br sc coins is os₁ Tgt₁ b₁ →
      ∃ b₂ : BridgeM,
        SecondHistory Q H BV E base ctx₁ st hdr₁ hdr₂ body₁ body₂ sc coins os₁ os₂ Tgt₂
          st₂ ring₂ sc₂ coins₂ b₁ b₂) :
    ∃ b₂ : BridgeM,
      Chained 7 Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
        (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel
        (RingModel.ringRootM 7 PZ) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
        prevHdr st ring br sc coins is
        hdr₂ st₂ ring₂ b₂ sc₂ coins₂ os₂
        [(hdr₁, body₁, Tgt₁), (hdr₂, body₂, Tgt₂)] := by
  obtain ⟨b₁, H1⟩ := h₁
  obtain ⟨b₂, H2⟩ := h₂ b₁ H1
  exact ⟨b₂, by simpa using Specie.Protocol.ChainHistory.chained_append 7 H1 H2⟩

end Specie.Block.ChainEndpoint
