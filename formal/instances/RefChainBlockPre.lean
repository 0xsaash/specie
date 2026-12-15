import Specie.Block.PowHeaderRel
import Specie.Block.BlockComposition
import Specie.Protocol.ExecLink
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
Import header for the `ValidBlock` instance of the reference chain's block 2.
The parent-block file's imports are reused unchanged; the instance only composes existing lemmas.
The files are concatenated, not built by `lake`, in this order:
  RefChainBlockPre  PermEval  DigEval  PowEval  BridgeEval[29-36]+[100-172]
  RefChainChainFixture  RefChainNative  RefChainPowStage  RefChainPrim  RefChainFields
  RefChainDecode  RefChainStateTwin  RefChainRingTwin  RefChainParent  RefChainBlock
RefChainPowStage adds `Specie.Protocol.ValidBlock.pow` and carries three BLAKE3 kernel decides of
about 29 s each, so this splice is the slowest of the family. The twins' root-level `def main`
and its docstring are removed; nothing here is executed.
-/

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
