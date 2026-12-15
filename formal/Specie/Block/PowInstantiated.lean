import Specie.Block.BridgeDispatch
import Specie.Block.PowHeaderRel
import Mathlib.Tactic

/-!
Applies the block scaffold at the concrete PoW rule and block identifier.
`validBlock_scaffold_bridge` takes `headerId` and `PoWValid` as parameters; `PowHeaderRel` supplies
both as functions, so the resulting `ValidBlock` has a PoW conjunct that is the specified rule
`powValid realBlake3 (rawOf hdr)` rather than a supplied predicate.
`ValidBlock` itself is unchanged. This does not prove the PoW rule about production: the native
checks still supply `PoWValid hdr` as a hypothesis, now a concrete computation on header bytes.
The block id is the PoW hash encoded by `digestWord`; production's id is the raw 32 bytes, and
the encoding is lossless, so the two determine each other.
The model-only `height` field is dropped by `rawOf`, so nothing here concerns it.
-/

set_option linter.unusedVariables false

namespace Specie.Block.PowInstantiated

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Machines.BridgeModel Specie.Block.BlockComposition
open Specie.Block.BridgeDispatch Specie.Block.BridgeInv Specie.Block.RegisterEnvelopeLink Specie.Block.BridgeEnvelope
open Specie.Block.PowHeaderRel Specie.Machines.PowSpec

variable {Sig : Type}

/-- The block scaffold with `headerIdOf` and `powValidOfModel` substituted for its parameters. -/
theorem validBlock_at_concrete_pow {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (SigVerify : Word → Word → Sig → Prop)
    (sigAt : Nat → Sig)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (ctx : Context Sig RingModel.RingM BridgeM) (st : State) (hdr : Header) (body : Body Sig)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerIdOf decode powValidOfModel (RingModel.ringPopM 7)
      (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) (BridgeStepM Q H) (bridgeRootM Q H)
      (ReleaseAcceptedM Q H BV) ctx hdr body)
    (I : BridgeInv Q H ctx.bridge)
    (BE : BridgeEvidence Q H BV P t hdr body ctx.bridge)
    (V : ValidParent Q H headerIdOf decode (RingModel.ringRootM 7 P) (bridgeRootM Q H) ctx st hdr)
    (F : ProtocolFormulas H)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (Rc : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body)
    (Rn : RunAssumptions t P H h segs body st)
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hregfee : Q.REGISTRATION_FEE = 210000)
    (hmaxcb : Q.MAXCB = 2) (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (coins : RingCoins) (Rm : MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (inv : RingInv H coins ctx.ring)
    (hffee : Q.F_FEE = 2)
    :
    ∃ bridge' : BridgeM,
      ValidBlock Q H SigVerify headerIdOf decode powValidOfModel (RingModel.ringPopM 7)
        (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) (BridgeStepM Q H) (bridgeRootM Q H)
        (ReleaseAcceptedM Q H BV) ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body)
        (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
      ∧ BridgeInv Q H bridge'
      ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase)
          (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
      ∧ BodyEnvelopeOk launchEnvelope body :=
  validBlock_scaffold_bridge (hlast := hlast) (hda := hda) Q H BV SigVerify sigAt headerIdOf decode powValidOfModel ctx st hdr body
    C K N I BE V F RW Rc Rn hsegs hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb hmint coins Rm inv hffee

-- spec: rule:bridgeposition
/-- The same endpoint, also giving that a lock or register transaction is last in the body. -/
theorem validBlock_at_concrete_pow_with_position {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (SigVerify : Word → Word → Sig → Prop)
    (sigAt : Nat → Sig)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (ctx : Context Sig RingModel.RingM BridgeM) (st : State) (hdr : Header) (body : Body Sig)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerIdOf decode powValidOfModel (RingModel.ringPopM 7)
      (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) (BridgeStepM Q H) (bridgeRootM Q H)
      (ReleaseAcceptedM Q H BV) ctx hdr body)
    (I : BridgeInv Q H ctx.bridge)
    (BE : BridgeEvidence Q H BV P t hdr body ctx.bridge)
    (V : ValidParent Q H headerIdOf decode (RingModel.ringRootM 7 P) (bridgeRootM Q H) ctx st hdr)
    (F : ProtocolFormulas H)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (Rc : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body)
    (Rn : RunAssumptions t P H h segs body st)
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hregfee : Q.REGISTRATION_FEE = 210000)
    (hmaxcb : Q.MAXCB = 2) (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (coins : RingCoins) (Rm : MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (inv : RingInv H coins ctx.ring)
    (hffee : Q.F_FEE = 2)
    :
    ∃ bridge' : BridgeM,
      ValidBlock Q H SigVerify headerIdOf decode powValidOfModel (RingModel.ringPopM 7)
        (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) (BridgeStepM Q H) (bridgeRootM Q H)
        (ReleaseAcceptedM Q H BV) ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body)
        (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
      ∧ BridgeInv Q H bridge'
      ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase)
          (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
      ∧ BodyEnvelopeOk launchEnvelope body
      ∧ Specie.Machines.BridgeTxPosition.BridgeTxSuffix body := by
  obtain ⟨bridge', hvb, hbi, hri, henv⟩ :=
    validBlock_at_concrete_pow (hlast := hlast) (hda := hda) Q H BV SigVerify sigAt decode ctx st hdr body C K N I BE V F RW Rc Rn
      hsegs hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb hmint coins Rm inv hffee
  refine ⟨bridge', hvb, hbi, hri, henv, ?_⟩
  exact Specie.Block.BlockComposition.bridge_tx_suffix_derived Q H SigVerify sigAt headerIdOf decode powValidOfModel
    (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) (BridgeStepM Q H) (bridgeRootM Q H)
    (ReleaseAcceptedM Q H BV) ctx st hdr body bridge' C K.toStructAssumptions N

/-- The PoW conjunct of the resulting `ValidBlock` is the concrete rule on the raw header. -/
theorem pow_conjunct_is_the_concrete_rule {hdr : Header} (hp : powValidOfModel hdr) :
    powValid realBlake3 (rawOf hdr) := hp

end Specie.Block.PowInstantiated
