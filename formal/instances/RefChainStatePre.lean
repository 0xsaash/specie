import Specie.Block.PowHeaderRel
import Specie.Block.BlockComposition
import Specie.Machines.Merkle
import Specie.Machines.CoinbaseLink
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
Import header for the fixture's state-root comparison.

It is the union of what `RefChainPrim` needs (the model `H`, the Merkle collapse) and what the
spliced evaluators need. Concatenation order: RefChainStatePre, PermEval, DigEval, PowEval,
RefChainChainFixture, RefChainPrim, RefChainStateTwin. It also sets the recursion-depth and
heartbeat limits the evaluated comparisons need.
-/

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
