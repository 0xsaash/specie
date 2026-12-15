import Specie.Machines.LayoutInstance
import Specie.Machines.BatchMsgFold
import Specie.Machines.AuthPathFold

/-!
The three preprocessed layouts (block, batch message fold, auth path) hold of one trace together.
LayoutInstance witnesses Layout, the block AIR's preprocessed rows.
BlockComposition.ComponentProofs also assumes BatchLayout and AuthLayout, the signature AIRs'
preprocessed rows, which occur only as hypotheses. A real trace carries one pp and must satisfy
all three at once; separate witnesses would leave open two layouts demanding different values of
the same cell, making every theorem over ComponentProofs vacuous with no build error.
They do not collide: Layout owns columns {0,1,2,3,6,7,8} and {32..42}, BatchLayout
{53,54,55,58,62}, AuthLayout {56,59,60,61}. The sets are disjoint, so one pp serves all three
(layouts_satisfiable). Overlapping column assignments would stop this module compiling. ppAll
delegates to Layout.ppOf below column 43, so the block layout's closed forms keep a single source.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.LayoutJoint

open Specie.Trace

/-- Joint preprocessed trace: block layout columns, both signature layouts' columns, zero elsewhere. -/
def ppAll (segs h n : Nat) : Nat → Row := fun r c =>
  if c ≤ 42 then Specie.Layout.ppOf segs h r c
  else if c = 43 then (if r < n * 256 ∧ r % 256 < 133 then ((r % 256 : Nat) : Int) else 0)
  else if c = 44 then (if r < n * 256 ∧ r % 256 = 0 then 1 else 0)
  else if c = 45 then (if r < n * 256 ∧ 1 ≤ r % 256 ∧ r % 256 ≤ 131 then 1 else 0)
  else if c = 46 then (if r < n * 256 ∧ r % 256 = 132 then 1 else 0)
  else if c = 47 then (if r = (n - 1) * 256 + 132 then 1 else 0)
  else if c = 48 then (if r < n * 256 ∧ r % 256 < 128 ∧ r % 256 % 8 = 0 then 1 else 0)
  else if c = 49 then (if r < n * 256 ∧ r % 256 < 128 ∧ r % 256 % 8 ≠ 7 then 1 else 0)
  else if c = 50 then (if r < n * 256 ∧ r % 256 < 128 then ((4 ^ (r % 256 % 8) : Nat) : Int) else 0)
  else if c = 51 then
    (if r < n * 256 ∧ r % 256 < 128 then 1
     else if r < n * 256 ∧ 128 ≤ r % 256 ∧ r % 256 < 133 then ((4 ^ (r % 256 - 128) : Nat) : Int) else 0)
  else if c = 52 then (if r < n * 256 ∧ r % 256 < 128 ∧ r % 256 % 8 = 7 then 1 else 0)
  else if c = 53 then (if r < n * 256 ∧ r % 256 = 127 then 1 else 0)
  else if c = 54 then (if r = (n - 1) * 256 + 127 then 1 else 0)
  else if c = 55 then (if r < n * 256 ∧ r % 256 ≠ 255 then 1 else 0)
  else if c = 56 then (if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 ≤ 148 then 1 else 0)
  else if c = 58 then (if r < n * 256 ∧ r % 256 = 148 then 1 else 0)
  else if c = 59 then (if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 < 148 then 1 else 0)
  else if c = 60 then
    (if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 ≤ 148 then ((r % 256 - 133 : Nat) : Int) else 0)
  else if c = 61 then (if r < n * 256 ∧ r % 256 = 132 then 1 else 0)
  else if c = 62 then (if r = (n - 1) * 256 + 148 then 1 else 0)
  else 0

/-- The block layout still holds of the joint trace, since below column 43 it equals ppOf. -/
theorem layout_ppAll (segs h n : Nat) (h2 : 2 ≤ h) :
    Specie.Layout.Layout segs h (ppAll segs h n) :=
  let L := Specie.Layout.layout_ppOf segs h h2
  { two_le := h2
    sc0 := L.sc0, sc1 := L.sc1, sm := L.sm, scb := L.scb
    plo := L.plo, phi := L.phi, fmid := L.fmid, smlast := L.smlast
    sgen := L.sgen, sfin := L.sfin, lexp := L.lexp, lfold := L.lfold
    lcmp := L.lcmp, p2 := L.p2, p3 := L.p3, p4 := L.p4
    scbc1 := L.scbc1, is_seg1 := L.is_seg1 }

/-- A trace with the joint preprocessed half, unconstrained main half, and rows covering both AIRs. -/
def traceOf (segs h n : Nat) : Trace :=
  { T := max (segs * h) (n * 256)
    main := fun _ _ => 0
    pp := ppAll segs h n
    pub_ := fun _ => 0 }

/-- All three preprocessed layouts hold of a single trace. -/
theorem layouts_satisfiable (segs h n : Nat) (h2 : 2 ≤ h) (hn : 0 < n) :
    ∃ t : Trace, Specie.Layout.Layout segs h t.pp
      ∧ Specie.Machines.SigState.BatchLayout t n
      ∧ Specie.Machines.SigState.AuthLayout t n := by
  refine ⟨traceOf segs h n, layout_ppAll segs h n h2, ?_, ?_⟩
  · exact { n_pos := hn
            rows := le_max_right _ _
            msgdone := fun r => rfl
            last := fun r => rfl
            glink := fun r => rfl
            msdbind := fun r => rfl
            rsdbind := fun r => rfl }
  · exact { row := fun r => rfl
            link := fun r => rfl
            ht := fun r => rfl
            seam := fun r => rfl }

end Specie.Machines.LayoutJoint
