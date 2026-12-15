import Specie.Gen.ExtractedWorkIndex
import Specie.Machines.WorkNth
import Specie.Machines.TraceSemantics
import Mathlib.Tactic

/-!
Connection from the extracted work-proof gate set to family-indexed gate accessors.

`Specie.Extracted.Work` holds the work circuit's 2740 gates as a flat list whose positions are
unstable, and `Specie.Extracted.WorkIndex` (generated) maps the AIR's own indices to positions.
This module proves that satisfaction of the full extracted set transfers to every indexed accessor
(`sat_at`), generically from list membership. The premise `SatAll t allGates` itself, that a
verified proof makes the gates vanish on some trace, is supplied, not established here.
The default gate is the zero polynomial, so an out-of-range lookup degrades to a vacuous constraint.
-/

set_option autoImplicit false

namespace Specie.Machines.WorkGates

open Specie.Trace
open Specie.Machines.WorkNth
open Specie.Extracted.WorkIndex


/-- Satisfying the full extracted set satisfies any indexed gate. -/
theorem sat_at {t : Trace} (h : SatAll t allGates) {i : Nat} (hi : i < allGates.length) :
    Sat t (nth allGates i) :=
  h _ (nth_mem allGates i hi)

/-- A family's index resolves to a position in range. -/
theorem pos_lt {pos : List Nat} (hb : ∀ i ∈ pos, i < allGates.length) {c : Nat} (hc : c < pos.length) :
    nthN pos c < allGates.length :=
  hb _ (nthN_mem pos c hc)


/-- The booleanity gate for main column `c`. -/
def boolCol (c : Nat) : Gate := nth allGates (nthN boolColPos c)

theorem satAll_boolCol {t : Trace} (h : SatAll t allGates) {c : Nat} (hc : c < 1892) :
    Sat t (boolCol c) := by
  refine sat_at h (pos_lt boolColPos_bounded ?_)
  rw [boolColPos_length]; exact hc

/-- The booleanity gate for target public-input bit `s`. -/
def targetBit (s : Nat) : Gate := nth allGates (nthN targetBitPos s)

theorem satAll_targetBit {t : Trace} (h : SatAll t allGates) {s : Nat} (hs : s < 256) :
    Sat t (targetBit s) := by
  refine sat_at h (pos_lt targetBitPos_bounded ?_)
  rw [targetBitPos_length]; exact hs

/-- The gate tying work public-input group `g` to its 16 bit columns. -/
def workPiBind (g : Nat) : Gate := nth allGates (nthN workPiPos g)

theorem satAll_workPiBind {t : Trace} (h : SatAll t allGates) {g : Nat} (hg : g < 16) :
    Sat t (workPiBind g) := by
  refine sat_at h (pos_lt workPiPos_bounded ?_)
  rw [workPiPos_length]; exact hg

/-- Product column `k` of `work·target + work + r`. -/
def prodColumn (k : Nat) : Gate := nth allGates (nthN prodColPos k)

theorem satAll_prodColumn {t : Trace} (h : SatAll t allGates) {k : Nat} (hk : k < 63) :
    Sat t (prodColumn k) := by
  refine sat_at h (pos_lt prodColPos_bounded ?_)
  rw [prodColPos_length]; exact hk

/-- The `dec` rail's recurrence at scan step `s`. -/
def scanDec (s : Nat) : Gate := nth allGates (nthN scanDecPos s)

theorem satAll_scanDec {t : Trace} (h : SatAll t allGates) {s : Nat} (hs : s < 256) :
    Sat t (scanDec s) := by
  refine sat_at h (pos_lt scanDecPos_bounded ?_)
  rw [scanDecPos_length]; exact hs

/-- The `ltr` rail's recurrence at scan step `s`. -/
def scanLtr (s : Nat) : Gate := nth allGates (nthN scanLtrPos s)

theorem satAll_scanLtr {t : Trace} (h : SatAll t allGates) {s : Nat} (hs : s < 256) :
    Sat t (scanLtr s) := by
  refine sat_at h (pos_lt scanLtrPos_bounded ?_)
  rw [scanLtrPos_length]; exact hs

/-- The scan's terminal constraint at step 255. -/
def scanBoundary : Gate := nth allGates scanBoundaryPos

theorem satAll_scanBoundary {t : Trace} (h : SatAll t allGates) : Sat t scanBoundary :=
  sat_at h scanBoundaryPos_bounded


/-- Each gate family vanishes on the trace: what a consumer needs from the work circuit. -/
structure WorkSatZ (t : Trace) : Prop where
  bools : ∀ c, c < 1892 → Sat t (boolCol c)
  tbits : ∀ s, s < 256 → Sat t (targetBit s)
  piw : ∀ g, g < 16 → Sat t (workPiBind g)
  prods : ∀ k, k < 63 → Sat t (prodColumn k)
  dec : ∀ s, s < 256 → Sat t (scanDec s)
  ltr : ∀ s, s < 256 → Sat t (scanLtr s)
  bdy : Sat t scanBoundary

theorem WorkSatZ.of_satAll {t : Trace} (h : SatAll t allGates) : WorkSatZ t where
  bools := fun _ hc => satAll_boolCol h hc
  tbits := fun _ hs => satAll_targetBit h hs
  piw := fun _ hg => satAll_workPiBind h hg
  prods := fun _ hk => satAll_prodColumn h hk
  dec := fun _ hs => satAll_scanDec h hs
  ltr := fun _ hs => satAll_scanLtr h hs
  bdy := satAll_scanBoundary h


theorem sat_boolCol {t : Trace} (h : WorkSatZ t) {c : Nat} (hc : c < 1892) : Sat t (boolCol c) := h.bools c hc
theorem sat_targetBit {t : Trace} (h : WorkSatZ t) {s : Nat} (hs : s < 256) : Sat t (targetBit s) := h.tbits s hs
theorem sat_workPiBind {t : Trace} (h : WorkSatZ t) {g : Nat} (hg : g < 16) : Sat t (workPiBind g) := h.piw g hg
theorem sat_prodColumn {t : Trace} (h : WorkSatZ t) {k : Nat} (hk : k < 63) : Sat t (prodColumn k) := h.prods k hk
theorem sat_scanDec {t : Trace} (h : WorkSatZ t) {s : Nat} (hs : s < 256) : Sat t (scanDec s) := h.dec s hs
theorem sat_scanLtr {t : Trace} (h : WorkSatZ t) {s : Nat} (hs : s < 256) : Sat t (scanLtr s) := h.ltr s hs
theorem sat_scanBoundary {t : Trace} (h : WorkSatZ t) : Sat t scanBoundary := h.bdy

end Specie.Machines.WorkGates
