import Specie.Block.PowHeaderRel
import Specie.Block.BlockComposition
import Specie.Machines.Merkle
import Specie.Machines.CoinbaseLink
import Specie.Machines.BridgeModel
import Specie.Block.BridgeFinite
import Specie.Block.ExtractedBaseFeeNextProof
import Specie.Machines.Poseidon2Spec
import Specie.Machines.FieldCollision
import Specie.Protocol.ValidBlock
import Specie.Block.BodyWireDecode
import Specie.Block.CV2PayloadInst
import Specie.Block.AsertSpec
import Specie.Machines.DecodeRefinement
import Specie.Protocol.SigVerifyInst
import Specie.Machines.MsgLane
import Specie.Machines.ExpandLiftRaw
import Mathlib.Tactic

/-!
Import header for the fixture's ring-root comparison.
The files are concatenated in this order; BridgeEval is spliced like the other evaluators with
its import lines removed, and it needs PermEval and DigEval before it:
  RefChainRingPre  PermEval  DigEval  PowEval  BridgeEval[29-36]+[100-172]
    RefChainChainFixture  RefChainNative  RefChainPrim  RefChainFields
    RefChainDecode  RefChainRingTwin
-/

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
