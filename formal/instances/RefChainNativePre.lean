import Specie.Block.PowHeaderRel

/-!
Import header for the fixture's native-side check.
Concatenated before the generated fixture file and RefChainNative.lean, because Lean needs imports
at the top of a file and the generated fixture is pure definitions with none. Keeping the data file
import-free lets the same bytes be read by the lightweight no-Mathlib check and by this one.

    cat RefChainNativePre.lean RefChainChainFixture.lean RefChainNative.lean > /tmp/refchainn.lean
    lake env lean /tmp/refchainn.lean
-/

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
