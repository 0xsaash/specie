import Specie.Block.ClassComplete
import Specie.Machines.ChainHistory
import Specie.Machines.BaseFeeNextRelation
import Specie.Block.ExtractedBaseFeeNextProof
import Mathlib.Tactic

/-!
Header range facts derived from a block's history.

Shows that `0 <= hdr.height` (the parent's height counts its ancestors, since the chain ends at
height 0) and that the base fee stays in [2, 2^32 - 1] along a history. The base-fee update clamps
to exactly that interval and a header's fee is the update of its parent's, so the interval is an
invariant once the history's first header lies in it (the genesis pin `hgen`).
Not derived here: the 2^32 block-height horizon, which is a pin rather than a consequence of
validity, and the load and payload fields of `PubRangePremises`, whose block-load formula and
parent occupancy facts are not available from the tip block alone.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.HeaderRanges

open Specie.Protocol Specie.Protocol.ChainHistory Specie.Machines.LockAuth

/-- The base-fee update always lands in [fFee, bMax] when that interval is non-empty. -/
theorem baseFeeNext_range (p : Specie.BaseFeeNext.Params) (hp : p.fFee ≤ p.bMax) (b pl ld : Nat) :
    p.fFee ≤ Specie.BaseFeeNext.baseFeeNext p b pl ld ∧ Specie.BaseFeeNext.baseFeeNext p b pl ld ≤ p.bMax := by
  have key : ∀ X : Nat, p.fFee ≤ min (max X p.fFee) p.bMax ∧ min (max X p.fFee) p.bMax ≤ p.bMax := by
    intro X; omega
  unfold Specie.BaseFeeNext.baseFeeNext
  exact key _

/-- The base-fee parameters used here are the production ones. -/
theorem bfParams_are_the_extracted_ones :
    (⟨8, 16744448, 256, 2, 4294967295⟩ : Specie.BaseFeeNext.Params) = Specie.Extracted.BaseFeeNext.P := rfl

/-- The header's base fee lies in the valid range. -/
def BFOk (h : Header) : Prop := 2 ≤ h.baseFee ∧ h.baseFee ≤ 4294967295

/-- A valid block whose parent's fee is in range has its own fee in range. -/
theorem bfOk_step {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop} {d : Nat}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (hform : Specie.Block.BlockComposition.ProtocolFormulas H)
    (V : ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (hp : BFOk ctx.parent) : BFOk hdr := by
  rw [BFOk, V.base_fee, hform.baseFeeNext_def _ _ _ hp.1 (hform.payloadLen_nonneg _) (hform.blockLoad_nonneg _ _ _ _ _ _)]
  obtain ⟨h1, h2⟩ := baseFeeNext_range ⟨8, 16744448, 256, 2, 4294967295⟩ (by decide) ctx.parent.baseFee.toNat
    (H.payloadLen ctx.parentBody.words).toNat
    (H.blockLoad ctx.parentBody.coinbase.length (totalInputs ctx.parentBody) (totalOutputs ctx.parentBody)
      (countKind ctx.parentBody 2) (countKind ctx.parentBody 3) ctx.parentBody.releases.length).toNat
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The base-fee range holds along a chained history from an in-range first header. -/
theorem bfOk_of_chained {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    (hform : Specie.Block.BlockComposition.ProtocolFormulas H)
    {h0 : Header} {st0 : State} {ring0 : Specie.RingModel.RingM} {br0 : Specie.Machines.BridgeModel.BridgeM}
    {sc0 : Specie.Protocol.SupplyLedger.StateCoins} {coins0 : Specie.Block.BlockComposition.RingCoins} {g0 : List Nat}
    {hN : Header} {stN : State} {ringN : Specie.RingModel.RingM} {brN : Specie.Machines.BridgeModel.BridgeM}
    {scN : Specie.Protocol.SupplyLedger.StateCoins} {coinsN : Specie.Block.BlockComposition.RingCoins} {gN : List Nat}
    {bs : List (Header × Body Sig × Nat)} {d : Nat}
    (ch : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      h0 st0 ring0 br0 sc0 coins0 g0 hN stN ringN brN scN coinsN gN bs)
    (hgen : BFOk h0) : BFOk hN := by
  induction ch with
  | nil => exact hgen
  | step hpar hring hbr V hmaxcb hinz hrelnz hsa W tail ih =>
    exact ih (bfOk_step hform V (by rw [hpar]; exact hgen))

/-- Heights of a linked ancestor chain ending at height 0 are non-negative. -/
theorem chain_height_nonneg (headerId : Header → Word) :
    ∀ (l : List Header) (a : Header), Chain headerId (a :: l) →
      ((a :: l).getLast?).map Header.height = some 0 → 0 ≤ a.height := by
  intro l
  induction l with
  | nil =>
    intro a _ h
    simp [List.getLast?] at h
    omega
  | cons b rest ih =>
    intro a hc h
    have h' : ((b :: rest).getLast?).map Header.height = some 0 := by
      rw [List.getLast?_cons_cons] at h; exact h
    have := ih b hc.2 h'
    have hlink := hc.1.2
    omega

/-- A valid block's header height is non-negative. -/
theorem height_nonneg_of_valid {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop} {d : Nat}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge') :
    0 ≤ hdr.height := by
  have := chain_height_nonneg headerId ctx.older ctx.parent V.chain V.covered
  have := V.height
  omega

/-- The parts of `PubRangePremises` not derived here: parent and own payload and load bounds. -/
structure PubRangeRest {Sig : Type} (H : Prim) (pb b : Body Sig) (A0 : Specie.Gen.PubOfBlock.PubAux) : Prop where
  parent_pl : H.payloadLen pb.words < 2130706433
  parent_ld : H.blockLoad pb.coinbase.length (totalInputs pb) (totalOutputs pb) (countKind pb 2) (countKind pb 3) pb.releases.length < 2130706433
  own_ld : H.blockLoad b.coinbase.length (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3) b.releases.length < 2130706433
  aux_fee : Specie.Block.PubCanonProof.CW A0.feeDigest

/-- `PubRangePremises` follows from the parent's base-fee bound and the remaining facts. -/
theorem pubRange_of_rest {Sig : Type} {H : Prim} {parent : Header} {pb b : Body Sig} {A0 : Specie.Gen.PubOfBlock.PubAux}
    (hbf : parent.baseFee ≤ 4294967295) (R : PubRangeRest H pb b A0) :
    Specie.Block.ClassComplete.PubRangePremises H parent pb b A0 :=
  ⟨hbf, R.parent_pl, R.parent_ld, R.own_ld, R.aux_fee⟩

end Specie.Block.HeaderRanges
