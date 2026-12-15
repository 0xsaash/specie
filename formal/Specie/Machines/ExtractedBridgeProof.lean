
import Specie.Gen.ExtractedBridge
import Specie.Gen.AirColumnSymbols

/-!
Hand-written proof over the extracted bridge lock weld of the block AIR.
Specie.Gen.ExtractedBridge is generated from BlockAir::eval; bridgeLockWeld is the last-row weld
binding the tx-side lock digest (LKD[0], column 1762) to the lock-segment digest
(LK2D[0], column 1989).
The Poseidon2 lock folds are not unfolded: they are consumers of an external hash premise, so only
the final digest-equality weld is proved here.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.Bridge

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

-- Equal digests give equal a_lock values only via Poseidon2 fold injectivity,
-- which is an external hash premise and is not proved here.
/-- On the last row, the tx-side lock digest equals the lock-segment digest. -/
theorem extracted_bridge_lock_weld
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hlast : LAST = 1)
    (h : bridgeLockWeld l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_LKD = l c_LK2D := by
  unfold bridgeLockWeld ogc24 at h
  rw [hlast] at h
  omega

end Specie.Extracted.Bridge
