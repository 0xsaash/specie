-- the tip JOIN, at the real chain. `Specie.Block.AggTipJoin.tip_joined_of_accepted` instantiated against
-- `chained_to_tip`'s OWN terms — the 11-block native run this file set builds, not an abstract history.
--
-- WHY THIS FILE EXISTS SEPARATELY. `AggTipJoin` is generic over `Chained`'s parameters, which is what lets
-- the corpus build check it. The INSTANTIATION needs `chained_to_tip`, which lives in the splice and not
-- in the library, so it cannot be stated there. Splitting it is not tidiness: the generic half is checked
-- by every corpus build in minutes, and only this half needs the tip lane.
--
-- THE SIGNATURE IS NOT HAND-RETYPED. It is sliced out of `RefChainRegtestUniform.lean` by
-- `ci/lean/gen_refchain_join.py` and the forwarded argument list is parsed from that same slice, so the
-- application cannot disagree with the signature it forwards. A retyped binder whose type differs
-- subtly still elaborates, and the instantiation would then be about a neighbouring statement.
--
-- WHAT IS SUPPLIED HERE, beyond the run's own hypotheses: `Accepted` (the ABI's verdict on some aggregate)
-- and `TipMatch` (the tip join at the exit, against THESE terms). Neither is derived. What the run buys is conjunct
-- 4 — the exit header's committed state root — and nothing else; `AggTipJoin`'s header says which conjunct
-- each hypothesis earns.

namespace Specie.RefChainRegtestUniform
open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.PermEval Specie.DigEval Specie.BridgeEval Specie.PowEval
open Specie.RingModel (RingM leafOf ringRootM ringStepM ringPopM slotOf)

-- the join's own scope, on top of the prologue sliced above
open Specie.Block.BlockComposition Specie.Machines.BridgeModel
open Specie.Protocol.ChainHistory Specie.Protocol.SupplyBlock
open Specie.Block.AggInterface Specie.Block.AggFullHistory Specie.Block.AggTipJoin

/-- **THE JOIN AT HEIGHT 10.** From the 11-block run's own hypotheses, external acceptance of an
    aggregate, and the exit identification: that aggregate's tip public inputs are about THIS run's exit.

    The exit terms are the run's, not restatements: `hdrOf 10`, the tip's `tipStateNextOf` state, and
    `accGroups 10`. `bs ≠ []` is discharged by `simp` — the recorded list is a concrete append ending in
    the tip block. -/
theorem tip_join_at_10 {V : ProofSystem} {cfg : Config}
    {tip : TipValues} {agg : V.Proof}
    (Tgt : Nat)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (hrun : runOkB Tgt 0 8 = true) (hs : slotsOkB = true)
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainRegtestTip.parentDecoded = some d)
    (hgp : Specie.RefChainRegtestBlock9.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainRegtestBlock9.powOkBAt 9 = true)
    (hst : powDigestBytesA Specie.RefChainRegtestBlock9.st129RootA
             = Specie.RefChainRegtestBlock9.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainRegtestBlock9.ring129RootA
             = Specie.RefChainRegtestBlock9.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA = Specie.RefChainRegtestTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA = Specie.RefChainRegtestTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainRegtestBlock9.exec129A Specie.RefChainRegtestTip.tipInSlot
             (toA12 Specie.RefChainRegtestTip.tipInCommit)) = Specie.RefChainRegtestBlock9.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainRegtestBlock9.raw129.bridgeRoot)
    (hrb : ringAt129_eq_ring129B = true)
    (hnb : 0 ≤ Specie.RefChainRegtestBlock9.hdr129.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainRegtestBlock9.hdr129.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 8) workGroups (accGroups 9) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (c1 : Coin) (hcb1 : (bodyAtD 1).coinbase = [c1])
    (htx129 : (Specie.RefChainRegtestBlock9.body129 d).txs = [])
    (hrel129 : (Specie.RefChainRegtestBlock9.body129 d).releases = [])
    (hmat129 : (Specie.RefChainRegtestBlock9.body129 d).matured
                 = [(Specie.RefChainRegtestTip.tipInCommit, Specie.RefChainRegtestTip.tipInSlot)])
    (dT : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hdT : Specie.RefChainRegtestTip.tipDecoded = some dT)
    (htxT : dT.txs = [tx]) (hrelT : dT.releases = [])
    (hinT : tx.inputs = [i0]) (houtT : tx.outputs = [o1, o2])
    (hmatT : (Specie.RefChainRegtestTip.tipBodyOf dT).matured = [(mc, ms)])
    (hspendT : tx.kind = Kind.spend) (hislotT : i0.slot = Specie.RefChainRegtestTip.tipInSlot)
    (FT : facts130 dT d) (TT : txFacts130 tx i0)
    (hpowT : Specie.RefChainRegtestTip.powOkB = true)
    (hrrT : powDigestBytesA (Specie.RefChainRegtestTip.tipRingNextRootA dT)
              = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot)
    (hsrT : powDigestBytesA (Specie.RefChainRegtestTip.tipStateNextRootA o1.slot o2.slot ms
              (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
            = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot)
    (hexT : powDigestBytesA (Specie.RefChainRegtestTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
              (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
              (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot)
    (hbrT : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
              (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
            = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot)
    (hnzT : Specie.RefChainRegtestTip.tipInCommit ≠ ZERO)
    (hnbT : 0 ≤ Specie.RefChainRegtestTip.tipHdr.nBits)
    (hdecT : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainRegtestTip.tipHdr.nBits.toNat = some Tgt)
    (haccT : accOkB (accGroups 9) workGroups (accGroups 10) 0 0 = true)
    (hamt : c1.amount = i0.coin.amount)
    (hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.gpBodyOf gpd) = true)
    (hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.body129 d) = true)
    (hg130 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestTip.tipBodyOf dT) = true)
    (haggAccepted : Accepted V cfg tip agg)
    (M : TipMatch V (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) tip agg (Specie.RefChainRegtestHistory.hdrOf 10)
          (Specie.RefChainRegtestTip.tipStateNextOf o1.slot o2.slot ms
          (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc) (accGroups 10)) :
    TipJoined V (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) agg (Specie.RefChainRegtestHistory.hdrOf 10)
      (Specie.RefChainRegtestTip.tipStateNextOf o1.slot o2.slot ms
          (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc) (accGroups 10) :=
  tip_joined_of_accepted haggAccepted M
    (chained_to_tip Tgt ReleaseAccepted hrun hs d gpd hd hgp htx hrel F hpow hst hrg hsr hrr hex hbr hrb hnb hdec hwork hacc hmaxcb c1 hcb1 htx129 hrel129 hmat129 dT tx i0 o1 o2 mc ms hdT htxT hrelT hinT houtT hmatT hspendT hislotT FT TT hpowT hrrT hsrT hexT hbrT hnzT hnbT hdecT haccT hamt hggp hg129 hg130)
    (by simp)

end Specie.RefChainRegtestUniform
