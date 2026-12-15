import Specie.Machines.ModPremisesOf
import Specie.Block.RingPathWitness
import Specie.Block.BlockComposition

/-!
The summit: the completeness work plugged into the top-level theorem.
`Specie.Block.BlockComposition.validBlock_scaffold` proves `ValidBlock` from `ComponentProofs`, the
named cryptographic assumptions, the assumed native checks and parent context, and `RingWelds`.
That runs the soundness direction: a trace yields a valid block.
Here two of its inputs are supplied instead of assumed: `ComponentProofs.block` is built from the
gate ledger by `ModPremisesOf`, and `RingWelds` is proved from the ring model by `RingPathWitness`.
The obligations are split into `Discharged`, `Residuals` (named gates) and `Owed` (non-gate fields).
This is not 'every valid block has a satisfying trace'; that needs a construction driven by the
block's own data, which the residual gates still block.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Specie.Block.Summit

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Block.BlockComposition

/-- Builds `ComponentProofs` from the gate ledger; its AIR field comes from `ModPremisesOf`. -/
theorem componentProofs_of
    {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {hdr : Header} {parentRoot : Word}
    {fr : Nat → Specie.Machines.ColBuilder.Row}
    (Dg : Specie.Machines.GateLedger.Discharged fr t) (R : Specie.Machines.GateLedger.Residuals t)
    (O : Specie.Machines.ModPremisesOf.Owed t segs h E P)
    (hh : h = 32)
    (BL : Specie.Machines.SigState.BatchLayout t n) (AL : Specie.Machines.SigState.AuthLayout t n)
    (FW : Premises.FoldWelds t bhdr segs h)
    (SW : Specie.Machines.TxToState.StateWelds t hdr parentRoot) :
    ComponentProofs t segs h n E P bhdr hdr parentRoot where
  block := Specie.Machines.ModPremisesOf.modPremises_of t segs h E P (fr := fr) Dg R O
  hh := hh
  batchLayout := BL
  authLayout := AL
  foldWelds := FW
  stateWelds := SW

/-- ValidBlock with the AIR and ring premises supplied from the ledger and ring model. -/
theorem validBlock_of_ledger
    {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {fr : Nat → Specie.Machines.ColBuilder.Row}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig)
    (bridge' : Bridge)
    (Dg : Specie.Machines.GateLedger.Discharged fr t) (R₀ : Specie.Machines.GateLedger.Residuals t)
    (O : Specie.Machines.ModPremisesOf.Owed t segs h E P)
    (hh : h = 32)
    (BL : Specie.Machines.SigState.BatchLayout t n) (AL : Specie.Machines.SigState.AuthLayout t n)
    (FW : Premises.FoldWelds t bhdr segs h)
    (SW : Specie.Machines.TxToState.StateWelds t hdr ctx.parent.stateRoot)
    (hold : Specie.Machines.CoinbaseLink.leafOld t P
      = RingModel.leafOf P (RingModel.ringPopM 7 ctx.ring hdr.height))
    (hnew : Specie.Machines.CoinbaseLink.leafNew t P
      = RingModel.leafOf P (body.coinbase.map (fun c => commit H c)))
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge')
    (V : ValidParent Q H headerId decode (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
    (F : ProtocolFormulas H)
    (Rg : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body) (Rn : RunAssumptions t P H h segs body st)
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588)
    (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hregfee : Q.REGISTRATION_FEE = 210000)
    (hmaxcb : Q.MAXCB = 2) (coins : RingCoins)
    (Rm : MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (inv : RingInv H coins ctx.ring)
    (hsecsum : Specie.Machines.SecFeeSum.feeTotal t h segs
      = (body.txs.map (fun tx => H.secFee hdr.height (sumIn tx))).sum)
    (hffee : Q.F_FEE = 2) :
    ValidBlock Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted
      ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
  have C := componentProofs_of (n := n) (bhdr := bhdr) Dg R₀ O hh BL AL FW SW
  have hpar : ctx.parent.ringRoot = RingModel.ringRootM 7 P ctx.ring := V.parent_ring.symm
  have hpush : ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))
      = Specie.Block.RingPathWitness.pushAt ctx.ring hdr.height
        (body.coinbase.map (fun c => commit H c)) := rfl
  have hring : hdr.ringRoot = RingModel.ringRootM 7 P
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
    obtain ⟨r, hstep, hroot⟩ := N.ring_root
    have hstep' : r = ringNext 7 ctx.ring hdr.height
        (body.coinbase.map (fun c => commit H c)) := hstep
    rw [hroot, hstep']
  have RW := Specie.Block.RingPathWitness.ringWelds_of_model t P hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
      (body.coinbase.map (fun c => commit H c)) hpar hold hnew hpush hring
  exact validBlock_scaffold Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C K N NB V F RW Rg Rn hsegs hsegs2 hcap hamax hmaxio
    hfloor hdom hlast hda hregfee hmaxcb coins Rm inv hsecsum hffee

end Specie.Block.Summit
