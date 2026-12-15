import Specie.Machines.CanonicalLayout

/-!
The canonical preprocessed layout is inhabited: ppOf builds a trace satisfying Layout.
Layout states the row structure the extract theorems consume, and appears in them only as a
hypothesis (L : Layout segs h t.pp). A premise with no model makes every theorem over it vacuously
true without any build error, so ppOf is the witness and layout_ppOf the proof that the set of
such traces is non-empty.
A completeness argument ('a valid block has a satisfying trace') needs this first: the
preprocessed half is fixed per class, so it is produced once for every shape (segs, h) with 2 <=
h. Each ppOf branch restates one Layout field's closed form and layout_ppOf fails to elaborate if
any branch disagrees, so a mistranscribed cell breaks the build. That the closed forms match the
generator is checked separately, by an executable twin of BlockAir::preprocessed_trace.
-/

set_option linter.unusedVariables false

namespace Specie.Layout
open Specie.Trace

/-- Preprocessed trace of the (segs, h) class: Layout's closed forms, zero on all other columns. -/
def ppOf (segs h : Nat) : Nat → Row := fun r c =>
  if c = 0 then (if r < segs * h ∧ r % h = 0 then 1 else 0)
  else if c = 1 then (if r < segs * h ∧ r % h = 1 then 1 else 0)
  else if c = 2 then (if r < segs * h ∧ 2 ≤ r % h then 1 else 0)
  else if c = 3 then (if r < segs * h ∧ r % h = h - 1 then 1 else 0)
  else if c = 6 then (if r < h then 1 else 0)
  else if c = 7 then (if r = 0 then 1 else 0)
  else if c = 8 then (if r + 1 = segs * h then 1 else 0)
  else if c = 32 then (if r = 1 ∧ r < segs * h then 1 else 0)
  else if c = 33 then (if 19 ≤ h ∧ r < segs * h ∧ r % h = 2 then 1 else 0)
  else if c = 34 then (if 19 ≤ h ∧ r < segs * h ∧ 2 ≤ r % h ∧ r % h < 18 then 1 else 0)
  else if c = 35 then (if 19 ≤ h ∧ r < segs * h ∧ r % h = 18 then 1 else 0)
  else if c = 36 then (if h ≤ r ∧ r < 2 * h ∧ r < segs * h then 1 else 0)
  else if c = 37 then (if r < segs * h ∧ 2 ≤ r % h ∧ r % h < 18 then 2 ^ (r % h - 2) else 0)
  else if c = 38 then (if r < segs * h ∧ 18 ≤ r % h then 2 ^ (r % h - 18) else 0)
  else if c = 39 then (if r < segs * h ∧ 2 ≤ r % h ∧ r % h + 1 < h then 1 else 0)
  else if c = 40 then (if 5 ≤ h ∧ r < segs * h ∧ r % h = 2 then 1 else 0)
  else if c = 41 then (if 5 ≤ h ∧ r < segs * h ∧ r % h = 3 then 1 else 0)
  else if c = 42 then (if 5 ≤ h ∧ r < segs * h ∧ r % h = 4 then 1 else 0)
  else 0

/-- ppOf satisfies Layout for every shape with 2 <= h, by computation. -/
theorem layout_ppOf (segs h : Nat) (h2 : 2 ≤ h) : Layout segs h (ppOf segs h) where
  two_le  := h2
  sc0     := fun r => rfl
  sc1     := fun r => rfl
  sm      := fun r => rfl
  scb     := fun r => rfl
  plo     := fun r => rfl
  phi     := fun r => rfl
  fmid    := fun r => rfl
  smlast  := fun r => rfl
  sgen    := fun r => rfl
  sfin    := fun r => rfl
  lexp    := fun r => rfl
  lfold   := fun r => rfl
  lcmp    := fun r => rfl
  p2      := fun r => rfl
  p3      := fun r => rfl
  p4      := fun r => rfl
  scbc1   := fun r => rfl
  is_seg1 := fun r => rfl

/-- Layout is satisfiable, witnessed at four segments of eight rows. -/
theorem layout_satisfiable : ∃ pp : Nat → Row, Layout 4 8 pp :=
  ⟨ppOf 4 8, layout_ppOf 4 8 (by decide)⟩

/-- The witness also carries derived facts: ppOf at row 0, column 7 is 1. -/
theorem ppOf_sgen_zero (segs h : Nat) (h2 : 2 ≤ h) : ppOf segs h 0 7 = 1 :=
  (layout_ppOf segs h h2).sgen_zero

theorem ppOf_smlast_padding (segs h : Nat) (h2 : 2 ≤ h) (r : Nat) (hr : segs * h ≤ r) :
    ppOf segs h r 3 = 0 :=
  (layout_ppOf segs h h2).smlast_padding r hr

end Specie.Layout
