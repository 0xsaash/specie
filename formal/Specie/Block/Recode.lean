import Specie.Block.HeaderRanges

/-!
Block validity is stable under swapping the decoder for one that agrees on the words read.
A `ValidBlock` over one decoder is a `ValidBlock` over another decoder that returns the same
result on the block body's words and on the parent body's words. The decoder occurs in
`ValidBlock` only in the `parses` and `parent_parses` fields, so no other field changes.
-/

set_option linter.unusedVariables false

namespace Specie.Protocol

open Specie.Machines.LockAuth

/-- Re-targets a valid block to a decoder that agrees on the body and parent-body words. -/
theorem ValidBlock.recode {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word} {d : Nat}
    {decode decode' : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (hb : decode' hdr.rulesVersion body.words = decode hdr.rulesVersion body.words)
    (hp : decode' ctx.parent.rulesVersion ctx.parentBody.words = decode ctx.parent.rulesVersion ctx.parentBody.words) :
    ValidBlock Q H SigVerify headerId decode' PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge' :=
  { V with parses := by rw [hb]; exact V.parses, parent_parses := by rw [hp]; exact V.parent_parses }

end Specie.Protocol
