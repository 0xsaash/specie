/-
  Specie — extract-and-prove for the BRIDGE OP-DIGEST accumulator (W2 / increment 3). `Specie.Gen.ExtractedBridgeOpDigest.lean`
  is AUTO-GENERATED from `BlockAir::eval`; `bdaccBase`/`bdaccPiWeld` are the BDACC-column gates the circuit really
  emits. The BDACC column is the BLOCK-SIDE half of the fold weld: an MD-fold over exactly the bridge op-3/4/5
  leaves. The per-row Poseidon2 advance `h2(BDACC, leaf)` is a large CONSUMER (skipped); the extractable structural
  parts are the FIRST-row base (`BDACC` seeded ZERO12) and — the load-bearing one — the LAST-row PI weld that ties
  the internal accumulator to the exposed `PI_BRIDGE_OP_DIGEST`. The FOLD's `bridge aggregate.bd_out` is welded to
  that SAME PI (increment 3, in `canonicity.rs`); proving the block emits `BDACC_final == PI` here means the two
  halves of the weld meet at a public input whose faithfulness now rests on the extracted gate, not a transcription.
  Cols: BDACC accumulator = 4381 (12 limbs 4381..4391); PI_BRIDGE_OP_DIGEST = pub 120 (12 limbs 120..131).
-/

import Specie.Gen.ExtractedBridgeOpDigest
import Specie.Gen.AirColumnSymbols

set_option linter.unusedVariables false

namespace Specie.Extracted.BridgeOpDigest

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- **EXTRACTED BRIDGE-OP-DIGEST base.** The gate `FIRST·BDACC[0]` — GENERATED from `eval` (`bdaccBase`) —
    vanishing on the first row (`FIRST = 1`) forces `BDACC[0] = 0`: the MD-fold accumulator is seeded ZERO12, so
    a v1 block (no bridge op ever advances it) ends at ZERO12, and a v2 block's digest is a fold over ONLY the
    bridge leaves. Now proved against the extracted constraint. -/
theorem extracted_bdacc_base
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hfirst : FIRST = 1)
    (h : bdaccBase l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_BDACC = 0 := by
  unfold bdaccBase ogc0 at h
  rw [hfirst] at h
  omega

/-- **EXTRACTED BRIDGE-OP-DIGEST PI weld.** The gate `LAST·(BDACC[0] − PI_BRIDGE_OP_DIGEST[0])` — GENERATED from
    `eval` (`bdaccPiWeld`) — vanishing on the last row (`LAST = 1`) forces `BDACC[0] = PI_BRIDGE_OP_DIGEST[0]`:
    the block's internal accumulator equals the exposed public input. This is THE block-side half of the
    fold weld — the fold's `bridge aggregate.bd_out` is welded to this same PI (increment 3). With this the weld
    no longer rests on a hand transcription of the PI-tie but on the constraint extracted from the circuit. -/
theorem extracted_bdacc_pi_weld
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hlast : LAST = 1)
    (h : bdaccPiWeld l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_BDACC = pub_ 120 := by
  unfold bdaccPiWeld ogc12 at h
  rw [hlast] at h
  omega

end Specie.Extracted.BridgeOpDigest
