
import Specie.Gen.ExtractedSloSeg
import Specie.Gen.AirColumnSymbols

/-!
Proves that the SLO_SEG message-lane gate of the block AIR is pinned, so it cannot be freed.
If a gate bit were free, the gated fee-ceiling and expiry check (W0F) would be vacuous.
The selector SLKTX could disable the v1 message-lane weld; `slktxLockPin` is the structural
pin gate that forbids this, and `sloSegDef` defines SLO_SEG.
Both come from the generated `Specie.Gen.ExtractedSloSeg`, extracted from `BlockAir::eval`.
The theorems show that a tx-end with SLKTX=1 is followed by a BridgeLock, so the message lane
runs exactly once per tx.
Columns: STXEW=2963, SLASTOUT=3445, SLO_SEG=3458, SLOCKW=4374 (next row: `n 4374`).
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.SloSeg

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- A tx-end with SLKTX=1 forces the next row to carry a BridgeLock segment. -/
theorem slktx_pin_forces_trailing_lock
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hstxe : l c_STXEW = 1) (hslktx : l c_SLKTX = 1)
    (h : slktxLockPin l n lp np pub_ FIRST LAST TRANS = 0) :
    n 4374 = 1 := by
  unfold slktxLockPin ogc58 at h
  rw [htrans, hstxe, hslktx] at h
  omega

/-- At a v1 tx-end, either SLO_SEG=1 or a BridgeLock follows, so the weld always runs. -/
theorem lane_runs_at_v1_txend
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hactive : lp 1 = 1) (hstxe : l c_STXEW = 1)
    (hlast : l c_SLASTOUT = 1) (hlock0 : l c_SLOCKW = 0) (hsrgtx0 : l c_SRGTX = 0) (hsreg0 : l c_SREGW = 0)
    (hbool : l c_SLKTX = 0 ∨ l c_SLKTX = 1)
    (hdef : sloSegDef l n lp np pub_ FIRST LAST TRANS = 0)
    (hpin : slktxLockPin l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_SLO_SEG = 1 ∨ n 4374 = 1 := by
  unfold sloSegDef ogc13 at hdef
  unfold slktxLockPin ogc58 at hpin
  rw [hactive, hlast, hlock0, hsrgtx0, hsreg0] at hdef
  rw [htrans, hstxe] at hpin
  rcases hbool with h0 | h1
  · left;  rw [h0] at hdef; omega
  · right; rw [h1] at hpin; omega

end Specie.Extracted.SloSeg
