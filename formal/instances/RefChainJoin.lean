-- the tip JOIN, at the real chain. `Specie.Block.AggTipJoin.tip_joined_of_accepted` instantiated against
-- `chained_to_tip`'s OWN terms — the 131-block native run this file set builds, not an abstract history.
--
-- WHY THIS FILE EXISTS SEPARATELY. `AggTipJoin` is generic over `Chained`'s parameters, which is what lets
-- the corpus build check it. The INSTANTIATION needs `chained_to_tip`, which lives in the splice and not
-- in the library, so it cannot be stated there. Splitting it is not tidiness: the generic half is checked
-- by every corpus build in minutes, and only this half needs the tip lane.
--
-- THE SIGNATURE IS NOT HAND-RETYPED. It is sliced out of `RefChainUniform.lean` by
-- `ci/lean/gen_refchain_join.py` and the forwarded argument list is parsed from that same slice, so the
-- application cannot disagree with the signature it forwards. A retyped binder whose type differs
-- subtly still elaborates, and the instantiation would then be about a neighbouring statement.
--
-- WHAT IS SUPPLIED HERE, beyond the run's own hypotheses: `Accepted` (the ABI's verdict on some aggregate)
-- and `TipMatch` (the tip join at the exit, against THESE terms). Neither is derived. What the run buys is conjunct
-- 4 — the exit header's committed state root — and nothing else; `AggTipJoin`'s header says which conjunct
-- each hypothesis earns.

namespace Specie.RefChainUniform
open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.PermEval Specie.DigEval Specie.BridgeEval Specie.PowEval
open Specie.RingModel (RingM leafOf ringRootM ringStepM ringPopM slotOf)

-- the join's own scope, on top of the prologue sliced above
open Specie.Block.BlockComposition Specie.Machines.BridgeModel
open Specie.Protocol.ChainHistory Specie.Protocol.SupplyBlock
open Specie.Block.AggInterface Specie.Block.AggFullHistory Specie.Block.AggTipJoin

/-- **THE JOIN AT HEIGHT 130.** From the 131-block run's own hypotheses, external acceptance of an
    aggregate, and the exit identification: that aggregate's tip public inputs are about THIS run's exit.

    The exit terms are the run's, not restatements: `hdrOf 130`, the tip's `tipStateNextOf` state, and
    `accGroups 130`. `bs ≠ []` is discharged by `simp` — the recorded list is a concrete append ending in
    the tip block. -/
theorem tip_join_at_130 {V : ProofSystem} {cfg : Config}
    {tip : TipValues} {agg : V.Proof}
    (Tgt : Nat)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (hrun : runOkB Tgt 0 128 = true) (hs : slotsOkB = true)
    -- height 129
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainTip.parentDecoded = some d)
    (hgp : Specie.RefChainBlock129.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainBlock129.powOkBAt 129 = true)
    (hst : powDigestBytesA Specie.RefChainBlock129.st129RootA
             = Specie.RefChainBlock129.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainBlock129.ring129RootA
             = Specie.RefChainBlock129.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainBlock129.exec129A Specie.RefChainTip.tipInSlot
             (toA12 Specie.RefChainTip.tipInCommit)) = Specie.RefChainBlock129.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainBlock129.raw129.bridgeRoot)
    (hrb : ringAt129_eq_ring129B = true)
    (hnb : 0 ≤ Specie.RefChainBlock129.hdr129.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainBlock129.hdr129.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 128) workGroups (accGroups 129) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    -- the maturation block's own body shape, which the ledger argument reads
    (c1 : Coin) (hcb1 : (bodyAtD 1).coinbase = [c1])
    (htx129 : (Specie.RefChainBlock129.body129 d).txs = [])
    (hrel129 : (Specie.RefChainBlock129.body129 d).releases = [])
    (hmat129 : (Specie.RefChainBlock129.body129 d).matured
                 = [(Specie.RefChainTip.tipInCommit, Specie.RefChainTip.tipInSlot)])
    -- the tip
    (dT : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hdT : Specie.RefChainTip.tipDecoded = some dT)
    (htxT : dT.txs = [tx]) (hrelT : dT.releases = [])
    (hinT : tx.inputs = [i0]) (houtT : tx.outputs = [o1, o2])
    (hmatT : (Specie.RefChainTip.tipBodyOf dT).matured = [(mc, ms)])
    (hspendT : tx.kind = Kind.spend) (hislotT : i0.slot = Specie.RefChainTip.tipInSlot)
    (FT : facts130 dT d) (TT : txFacts130 tx i0)
    (hpowT : Specie.RefChainTip.powOkB = true)
    (hrrT : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA dT)
              = (Specie.RefChainChain.rawAt 130).ringRoot)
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
    (hnbT : 0 ≤ Specie.RefChainTip.tipHdr.nBits)
    (hdecT : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainTip.tipHdr.nBits.toNat = some Tgt)
    (haccT : accOkB (accGroups 129) workGroups (accGroups 130) 0 0 = true)
    -- the ONE arithmetic fact `SpendsAgree` reduces to
    (hamt : c1.amount = i0.coin.amount)
    -- the production decoder's gate on the three bodies the heights 129 and 130 read
    (hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.gpBodyOf gpd) = true)
    (hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.body129 d) = true)
    (hg130 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainTip.tipBodyOf dT) = true)
    (haggAccepted : Accepted V cfg tip agg)
    (M : TipMatch V (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) tip agg (Specie.RefChainChain.hdrOf 130)
          (Specie.RefChainTip.tipStateNextOf o1.slot o2.slot ms
          (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc) (accGroups 130)) :
    TipJoined V (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) agg (Specie.RefChainChain.hdrOf 130)
      (Specie.RefChainTip.tipStateNextOf o1.slot o2.slot ms
          (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc) (accGroups 130) :=
  tip_joined_of_accepted haggAccepted M
    (chained_to_tip Tgt ReleaseAccepted hrun hs d gpd hd hgp htx hrel F hpow hst hrg hsr hrr hex hbr hrb hnb hdec hwork hacc hmaxcb c1 hcb1 htx129 hrel129 hmat129 dT tx i0 o1 o2 mc ms hdT htxT hrelT hinT houtT hmatT hspendT hislotT FT TT hpowT hrrT hsrT hexT hbrT hnzT hnbT hdecT haccT hamt hggp hg129 hg130)
    (by simp)

end Specie.RefChainUniform
