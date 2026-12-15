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
import Specie.Block.NativeBlock
import Specie.Machines.ExpandLiftRaw
import Specie.Machines.AuthPathFold
import Specie.Machines.MsgConnection
import Specie.Machines.DigitExtraction
import Specie.Machines.MsgLane
import Mathlib.Tactic

/-!
Import header for the transaction family of reference-chain checks.

Concatenation order; the four evaluators are spliced whole with their import lines removed, and
BridgeEval needs PermEval and DigEval before it:
    RefChainTxPre, PermEval, DigEval, PowEval, BridgeEval, SigEval, RefChainPrim, RefChainTx

The fixture and the native header module are not spliced, since nothing in RefChainTx reads an
exported header. The import list must still be the union of what every spliced evaluator needs (for
example PowEval needs RawHeader and powWords from PowHeaderRel), not only what the last file reads.
-/

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
