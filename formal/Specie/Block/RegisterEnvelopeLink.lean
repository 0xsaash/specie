import Specie.Block.BridgeRegisterLink
import Specie.Block.ChainIdO13Lift
import Mathlib.Tactic

/-!
Envelope conformance for the registration a block describes.
Carries the proof that the chain-id pins imply `EnvelopeOk` from the parameters read off the
`chain_id_fold24` public inputs to the aggregate's register parameters and then to the register
transaction's wire parameters. `RegisterEnvelopeWelds` supplies three facts (the parameters are
those public inputs, they are canonical, the 35 pins hold); `EnvelopeOk` is derived from them.
Scope: source AIR, only these 35 gates. `ValidBlock` does not yet consume this conclusion.
-/

set_option linter.unusedVariables false

namespace Specie.Block.RegisterEnvelopeLink

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Machines.BridgeModel Specie.Block.BlockComposition
open Specie.Block.BridgeRegisterLink Specie.Block.BridgeEnvelope Specie.Block.ChainIdO13Lift Specie.Block.IndexedSplice

variable {Sig : Type}

/-- Premise: which public inputs the params were read from, that they are canonical, and the pins. -/
structure RegisterEnvelopeWelds {Q : Params} {H : Prim} {bridge : BridgeM} {hdr : Header} {t : Trace}
    (R : RegisterWelds Q H bridge hdr t) where
  cfPub : Row
  params_read : R.params = paramsAt cfPub
  canon : O13Canon cfPub
  o13 : O13SatPub cfPub

/-- The aggregate's registered parameters satisfy the launch envelope. -/
theorem envelopeOk_of_welds {Q : Params} {H : Prim} {bridge : BridgeM} {hdr : Header} {t : Trace}
    {R : RegisterWelds Q H bridge hdr t} (RE : RegisterEnvelopeWelds R) :
    EnvelopeOk launchEnvelope R.params := by
  rw [RE.params_read]
  exact envelopeOk_of_o13SatPub RE.cfPub RE.canon RE.o13

/-- The register tx's wire params are envelope-conformant, or a named collision holds. -/
theorem wire_params_envelopeOk {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P' : Word → Word → Word}
    {bhdr : Premises.Header} {Ring Bridge : Type}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig) (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (ringPop : Ring → Int → List Word) (RingStep : Ring → Int → List Word → Ring → Prop)
    (ringRoot : Ring → Word) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig Ring Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P' bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P' Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
    (hshape : body.releases = [] ∧ ∀ k' tx', body.txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend)
    (bridge : BridgeM) (hp : Prefix bridge.reg) (R : RegisterWelds Q H bridge hdr t)
    (hs : Sorted (regOps Q H R.params.anchorGenesis) bridge.reg)
    (RE : RegisterEnvelopeWelds R) :
    EnvelopeOk launchEnvelope p
    ∨ RegisterFoldCollision H R cid (k + 1)
    ∨ ChainIdFoldCollision Q H R.params p
    ∨ (∃ e', bridge.reg R.S.low = some e' ∧ regLeaf Q H R.S.l = regLeaf Q H e' ∧ R.S.l ≠ e')
    ∨ (bridge.reg R.S.low = none ∧ regLeaf Q H R.S.l = ZERO)
    ∨ (regLeaf Q H ((regOps Q H R.params.anchorGenesis).repoint R.S.l R.S.j R.cid) = ZERO)
    ∨ (∃ e'', bridge.reg R.S.j = some e'' ∧ regLeaf Q H e'' = ZERO) := by
  rcases register_block_bridge_derived Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep
      ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N k tx htx cid p hk
      hshape bridge hp R hs with
    ⟨_, hpp, _⟩ | h | h | h | h | h | h
  · exact Or.inl (hpp ▸ envelopeOk_of_welds RE)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- Every register transaction in the body has envelope-conformant parameters. -/
def BodyEnvelopeOk (E : EnvelopeParams) (body : Body Sig) : Prop :=
  ∀ (k : Nat) (tx : Tx Sig) (cid : Word) (p : RegParams),
    body.txs[k]? = some tx → tx.kind = .register cid p → EnvelopeOk E p

/-- A body made only of spends has no registration to violate the envelope. -/
theorem bodyEnvelopeOk_of_all_spend (E : EnvelopeParams) (body : Body Sig)
    (hspend : ∀ (k : Nat) (tx : Tx Sig), body.txs[k]? = some tx → tx.kind = .spend) :
    BodyEnvelopeOk E body := by
  intro k tx cid p htx hk
  have hs := hspend k tx htx
  rw [hk] at hs
  simp at hs

end Specie.Block.RegisterEnvelopeLink
