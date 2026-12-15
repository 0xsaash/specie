
import Specie.Gen.ExtractedBridgeRelease
import Specie.Gen.AirColumnSymbols

/-!
Proves which right input the block AIR feeds to the execution leaf, from the extracted mux equation.
On a bridge-release (op-4) row the right input is RELPAIR, the hash of the inserted coin commitment
(the output of PO) and the nullifier; on an ordinary row it is the output of PO itself.
The wide AIR also computes RCFOLD from PO and the bridge-coin domain word, but nothing consumes it.
Reserve accounting and nullifier freshness are enforced by the aggregate, not here.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.BridgeRelease

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- On a release row the extracted mux selects the first output limb of RELPAIR. -/
theorem release_leaf_right_is_pair
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hrel : l c_SRELW = 1) (hlock : l c_SLOCKW = 0) (hreg : l c_SREGW = 0)
    (h : releaseRightIsPair l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_RIGHTB = l c_RELPAIR_191 := by
  unfold releaseRightIsPair ogc0 at h
  rw [hrel, hlock, hreg] at h
  omega

/-- On an ordinary row the same mux selects the first output limb of PO. -/
theorem nonrelease_right_is_plain
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hrel : l c_SRELW = 0) (hlock : l c_SLOCKW = 0) (hreg : l c_SREGW = 0)
    (h : releaseRightIsPair l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_RIGHTB = l c_PO_OUT_COL := by
  unfold releaseRightIsPair ogc0 at h
  rw [hrel, hlock, hreg] at h
  omega

end Specie.Extracted.BridgeRelease
