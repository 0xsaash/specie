import Specie.Block.PowHeaderRel
import Specie.Machines.Poseidon2Spec
import Specie.Machines.FieldCollision
import Specie.Protocol.ValidBlock
import Mathlib.Tactic

/-!
Import header for the fixture's fold-value comparison.

The evaluators in formal/kat/ are hand-written sources, not modules the build compiles, so they are
spliced into one file with their import lines removed. Reusing PermEval, DigEval and PowEval, rather
than restating pzA or the fold lemmas, matters: a restatement could repeat a transcription error and
still match the vectors, while a proved equality cannot.

Concatenation order: RefChainTwinPre, PermEval, DigEval, PowEval, RefChainChainFixture,
RefChainNative, RefChainPowTwin.
-/

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
