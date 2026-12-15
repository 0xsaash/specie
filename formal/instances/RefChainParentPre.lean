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
Import header and options shared by the parent-context lane of the reference-chain fixture.
It takes the imports of the ring lane's header and adds `Specie.Protocol.ExecLink`, which the parent
file names directly for the state transition.
The lane's files are concatenated in this order:
  RefChainParentPre  PermEval  DigEval  PowEval  BridgeEval[29-36]+[100-172]
  RefChainChainFixture  RefChainNative  RefChainPrim  RefChainFields  RefChainDecode
  RefChainStateTwin  RefChainRingTwin  RefChainParent
The two twin files each end in a root-level `def main`; the splice removes both and the lane checks
that exactly two were removed. Nothing is executed: the parent-context fields take the executed
comparisons as named premises, so the file is run with `lean` and no `--run`.
-/

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
