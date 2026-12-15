import Specie.Gen.ExtractedGrouping
import Specie.Machines.LayoutInstance
import Specie.Machines.KoalaLift
import Mathlib.Tactic

/-!
Completeness for the grouping region: its gates are satisfiable, by construction.

Other results over this AIR run in the soundness direction: a trace satisfying the gates has a
property. This module runs the other way. From the columns the grouping region reads and the facts a
valid block supplies about them, it builds the 21 columns the region owns (STXSW, TXIDX, the twelve
TXMSG lanes, SDIGRST, FEEG, NOUT and four IAMT accumulators) and proves all 41 extracted gates
vanish.
The built cells make each gate vanish over the integers, so no field lift is needed.
`mainOf` overrides only owned columns and passes the rest through, so per-region builders compose.
Four gates constrain read columns; they are the fields of `Facts`, the per-region debt a whole-block
argument pays from block validity. `allGates` lists every gate; its length pin detects drift.
-/

set_option linter.unusedVariables false

namespace Specie.Block.GroupingComplete

open Specie.Trace
open Specie.Extracted.Grouping (ogc0 ogc1 ogc2 ogc3 ogc4 ogc5 ogc6 ogc7 ogc8 ogc9 ogc10 ogc11 ogc12 ogc13 ogc14 ogc15
  ogc16 ogc17 ogc18 ogc19 ogc20 ogc21 ogc22 ogc23 ogc24 ogc25 ogc26 ogc27 ogc28 ogc29 ogc30 ogc31 ogc32 ogc33 ogc34 ogc35
  ogc36 ogc37 ogc38 ogc39 ogc40)


/-- Derived tx-start flag STXSW = DEL * (1 - PREVDEL), a function of the op stream. -/
def stxswOf (base : Nat → Row) (r : Nat) : Int := base r 2954 * (1 - base r 2960)

/-- Tx-message load flag: 1 exactly on a tx start's commit row 0. -/
def loadOf (base pp : Nat → Row) (r : Nat) : Int := stxswOf base r * pp r 0

/-- TXIDX column: zero on row 0, bumped by the next row's tx-start flag at each segment end. -/
def txidxOf (base pp : Nat → Row) : Nat → Int
  | 0 => 0
  | r + 1 => txidxOf base pp r + pp r 3 * stxswOf base (r + 1)

/-- A TXMSG lane: loaded from its MSG source on a tx start, held otherwise. -/
def latchOf (base pp : Nat → Row) (msgcol : Nat) : Nat → Int
  | 0 => base 0 msgcol
  | r + 1 =>
      loadOf base pp (r + 1) * base (r + 1) msgcol
        + (1 - loadOf base pp (r + 1)) * latchOf base pp msgcol r

/-- Per-tx output count: reset at a tx start, bumped by each non-coinbase, non-bridge insert. -/
def noutOf (base pp : Nat → Row) : Nat → Int
  | 0 => 0
  | r + 1 =>
      noutOf base pp r * (1 - pp (r + 1) 0 * stxswOf base (r + 1))
        + pp (r + 1) 0 * (base (r + 1) 2955 - pp (r + 1) 6 - base (r + 1) 4608 - base (r + 1) 4375)

/-- FEEG: the per-tx delete count, reset at a tx start. -/
def feegOf (base pp : Nat → Row) : Nat → Int
  | 0 => base 0 2954
  | r + 1 =>
      feegOf base pp r + pp (r + 1) 0 * base (r + 1) 2954
        - pp (r + 1) 0 * stxswOf base (r + 1) * feegOf base pp r

/-- Input-amount accumulator lane: delete-side sum weighted by the lane's INO word. -/
def iamtDelOf (base pp : Nat → Row) (inocol : Nat) : Nat → Int
  | 0 => base 0 2954 * base 0 inocol
  | r + 1 =>
      iamtDelOf base pp inocol r + pp (r + 1) 0 * base (r + 1) 2954 * base (r + 1) inocol
        - pp (r + 1) 0 * stxswOf base (r + 1) * iamtDelOf base pp inocol r

/-- Output-amount accumulator lane: insert-side sum weighted by the lane's INO word. -/
def iamtInsOf (base pp : Nat → Row) (inocol : Nat) : Nat → Int
  | 0 => (base 0 2955 - pp 0 6 - base 0 4608 - base 0 4375) * base 0 inocol
  | r + 1 =>
      iamtInsOf base pp inocol r * (1 - pp (r + 1) 0 * stxswOf base (r + 1))
        + pp (r + 1) 0 * (base (r + 1) 2955 - pp (r + 1) 6 - base (r + 1) 4608 - base (r + 1) 4375)
            * base (r + 1) inocol

/-- Overrides the 21 owned columns on `base`, leaving every other column as read. -/
def mainOf (base pp : Nat → Row) : Nat → Row := fun r c =>
  if c = 2962 then stxswOf base r
  else if c = 4373 then txidxOf base pp r
  else if c = 3444 then pp r 1 * stxswOf base r
  else if c = 4827 then feegOf base pp r
  else if c = 4828 then noutOf base pp r
  else if c = 538 then iamtDelOf base pp 0 r
  else if c = 539 then iamtDelOf base pp 1 r
  else if c = 540 then iamtInsOf base pp 0 r
  else if c = 541 then iamtInsOf base pp 1 r
  else if c = 3948 then latchOf base pp 1520 r
  else if c = 3949 then latchOf base pp 1521 r
  else if c = 3950 then latchOf base pp 1522 r
  else if c = 3951 then latchOf base pp 1523 r
  else if c = 3952 then latchOf base pp 1524 r
  else if c = 3953 then latchOf base pp 1525 r
  else if c = 3954 then latchOf base pp 1526 r
  else if c = 3955 then latchOf base pp 1527 r
  else if c = 3956 then latchOf base pp 1528 r
  else if c = 3957 then latchOf base pp 1529 r
  else if c = 3958 then latchOf base pp 1530 r
  else if c = 3959 then latchOf base pp 1531 r
  else base r c

/-- The assembled trace: built main columns, preprocessed rows and public inputs. -/
def traceOf (base pp : Nat → Row) (pub : Row) (T : Nat) : Trace :=
  { T := T, main := mainOf base pp, pp := pp, pub_ := pub }


structure Facts (base pp : Nat → Row) (T : Nat) : Prop where
  del01 : ∀ r, base r 2954 = 0 ∨ base r 2954 = 1
  prevdel01 : ∀ r, base r 2960 = 0 ∨ base r 2960 = 1
  start_has_output : ∀ r, stxswOf base r * base r 2961 * ((1 - base r 2965) - base r 6053) = 0
  slktx_hold : ∀ r, r + 1 < T →
    pp r 3 * (base (r + 1) 2959 + base (r + 1) 2954 - stxswOf base (r + 1))
      * (base (r + 1) 4378 - base r 4378) = 0
  srgtx_hold : ∀ r, r + 1 < T →
    pp r 3 * (base (r + 1) 2959 + base (r + 1) 2954 - stxswOf base (r + 1))
      * (base (r + 1) 4380 - base r 4380) = 0
  txend_weld : ∀ r, pp r 8 * (txidxOf base pp r - base r 5024 - base r 2963) = 0


theorem sat_trans {t : Trace} {g : Gate}
    (hform : ∀ l n lp np pub F L, g l n lp np pub F L 0 = 0)
    (hint : ∀ r, r + 1 < t.T →
      g (t.main r) (t.main (r + 1)) (t.pp r) (t.pp (r + 1)) t.pub_ (first r) 0 1 = 0) :
    Sat t g := by
  intro r hr
  rcases Nat.lt_or_ge (r + 1) t.T with h | h
  · rw [nextRow_of_lt h, last_of_lt h, trans_of_lt h]; exact hint r h
  · have he : r + 1 = t.T := by omega
    rw [last_of_eq he, trans_of_eq he]; exact hform _ _ _ _ _ _ _

theorem sat_local {t : Trace} {g : Gate}
    (h : ∀ r, r < t.T →
      g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_
        (first r) (last t.T r) (trans t.T r) = 0) : Sat t g := h



variable {base pp : Nat → Row} {pub : Row} {T segs h : Nat}

@[local simp] theorem traceOf_main : (traceOf base pp pub T).main = mainOf base pp := rfl
@[local simp] theorem traceOf_pp : (traceOf base pp pub T).pp = pp := rfl
@[local simp] theorem traceOf_T : (traceOf base pp pub T).T = T := rfl

@[local simp] theorem m2962 (r : Nat) : mainOf base pp r 2962 = stxswOf base r := rfl
@[local simp] theorem m4373 (r : Nat) : mainOf base pp r 4373 = txidxOf base pp r := rfl
@[local simp] theorem m3444 (r : Nat) : mainOf base pp r 3444 = pp r 1 * stxswOf base r := rfl
@[local simp] theorem m4827 (r : Nat) : mainOf base pp r 4827 = feegOf base pp r := rfl
@[local simp] theorem m4828 (r : Nat) : mainOf base pp r 4828 = noutOf base pp r := rfl
@[local simp] theorem m538 (r : Nat) : mainOf base pp r 538 = iamtDelOf base pp 0 r := rfl
@[local simp] theorem m539 (r : Nat) : mainOf base pp r 539 = iamtDelOf base pp 1 r := rfl
@[local simp] theorem m540 (r : Nat) : mainOf base pp r 540 = iamtInsOf base pp 0 r := rfl
@[local simp] theorem m541 (r : Nat) : mainOf base pp r 541 = iamtInsOf base pp 1 r := rfl
@[local simp] theorem m3948 (r : Nat) : mainOf base pp r 3948 = latchOf base pp 1520 r := rfl
@[local simp] theorem m3949 (r : Nat) : mainOf base pp r 3949 = latchOf base pp 1521 r := rfl
@[local simp] theorem m3950 (r : Nat) : mainOf base pp r 3950 = latchOf base pp 1522 r := rfl
@[local simp] theorem m3951 (r : Nat) : mainOf base pp r 3951 = latchOf base pp 1523 r := rfl
@[local simp] theorem m3952 (r : Nat) : mainOf base pp r 3952 = latchOf base pp 1524 r := rfl
@[local simp] theorem m3953 (r : Nat) : mainOf base pp r 3953 = latchOf base pp 1525 r := rfl
@[local simp] theorem m3954 (r : Nat) : mainOf base pp r 3954 = latchOf base pp 1526 r := rfl
@[local simp] theorem m3955 (r : Nat) : mainOf base pp r 3955 = latchOf base pp 1527 r := rfl
@[local simp] theorem m3956 (r : Nat) : mainOf base pp r 3956 = latchOf base pp 1528 r := rfl
@[local simp] theorem m3957 (r : Nat) : mainOf base pp r 3957 = latchOf base pp 1529 r := rfl
@[local simp] theorem m3958 (r : Nat) : mainOf base pp r 3958 = latchOf base pp 1530 r := rfl
@[local simp] theorem m3959 (r : Nat) : mainOf base pp r 3959 = latchOf base pp 1531 r := rfl

@[local simp] theorem m0' (r : Nat) : mainOf base pp r 0 = base r 0 := rfl
@[local simp] theorem m1' (r : Nat) : mainOf base pp r 1 = base r 1 := rfl
@[local simp] theorem m1520' (r : Nat) : mainOf base pp r 1520 = base r 1520 := rfl
@[local simp] theorem m1521' (r : Nat) : mainOf base pp r 1521 = base r 1521 := rfl
@[local simp] theorem m1522' (r : Nat) : mainOf base pp r 1522 = base r 1522 := rfl
@[local simp] theorem m1523' (r : Nat) : mainOf base pp r 1523 = base r 1523 := rfl
@[local simp] theorem m1524' (r : Nat) : mainOf base pp r 1524 = base r 1524 := rfl
@[local simp] theorem m1525' (r : Nat) : mainOf base pp r 1525 = base r 1525 := rfl
@[local simp] theorem m1526' (r : Nat) : mainOf base pp r 1526 = base r 1526 := rfl
@[local simp] theorem m1527' (r : Nat) : mainOf base pp r 1527 = base r 1527 := rfl
@[local simp] theorem m1528' (r : Nat) : mainOf base pp r 1528 = base r 1528 := rfl
@[local simp] theorem m1529' (r : Nat) : mainOf base pp r 1529 = base r 1529 := rfl
@[local simp] theorem m1530' (r : Nat) : mainOf base pp r 1530 = base r 1530 := rfl
@[local simp] theorem m1531' (r : Nat) : mainOf base pp r 1531 = base r 1531 := rfl
@[local simp] theorem m2954' (r : Nat) : mainOf base pp r 2954 = base r 2954 := rfl
@[local simp] theorem m2955' (r : Nat) : mainOf base pp r 2955 = base r 2955 := rfl
@[local simp] theorem m2959' (r : Nat) : mainOf base pp r 2959 = base r 2959 := rfl
@[local simp] theorem m2960' (r : Nat) : mainOf base pp r 2960 = base r 2960 := rfl
@[local simp] theorem m2961' (r : Nat) : mainOf base pp r 2961 = base r 2961 := rfl
@[local simp] theorem m2963' (r : Nat) : mainOf base pp r 2963 = base r 2963 := rfl
@[local simp] theorem m2965' (r : Nat) : mainOf base pp r 2965 = base r 2965 := rfl

@[local simp] theorem m6053 (r : Nat) : mainOf base pp r 6053 = base r 6053 := rfl
@[local simp] theorem m4375' (r : Nat) : mainOf base pp r 4375 = base r 4375 := rfl
@[local simp] theorem m4378' (r : Nat) : mainOf base pp r 4378 = base r 4378 := rfl
@[local simp] theorem m4380' (r : Nat) : mainOf base pp r 4380 = base r 4380 := rfl
@[local simp] theorem m4608' (r : Nat) : mainOf base pp r 4608 = base r 4608 := rfl
@[local simp] theorem m5024' (r : Nat) : mainOf base pp r 5024 = base r 5024 := rfl


theorem sc0_01 (L : Specie.Layout.Layout segs h pp) (r : Nat) : pp r 0 = 0 ∨ pp r 0 = 1 := by
  rw [L.sc0]; split <;> simp

theorem smlast_01 (L : Specie.Layout.Layout segs h pp) (r : Nat) : pp r 3 = 0 ∨ pp r 3 = 1 := by
  rw [L.smlast]; split <;> simp

theorem stxsw_01 (F : Facts base pp T) (r : Nat) : stxswOf base r = 0 ∨ stxswOf base r = 1 := by
  rcases F.del01 r with hd | hd <;> rcases F.prevdel01 r with hp | hp <;> simp [stxswOf, hd, hp]

theorem load_01 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) (r : Nat) :
    stxswOf base r * pp r 0 = 0 ∨ stxswOf base r * pp r 0 = 1 := by
  rcases stxsw_01 F r with hs | hs <;> rcases sc0_01 L r with hc | hc <;> simp [hs, hc]

/-- A TXMSG lane equals its source on the row where it is loaded. -/
theorem latch_load (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) (msgcol r : Nat) :
    stxswOf base r * pp r 0 * (latchOf base pp msgcol r - base r msgcol) = 0 := by
  cases r with
  | zero => simp only [latchOf]; ring
  | succ r =>
      simp only [latchOf, loadOf]
      rcases load_01 L F (r + 1) with hk | hk <;> rw [hk] <;> ring

/-- A TXMSG lane is unchanged on every row where it is not loaded. -/
theorem latch_hold (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) (msgcol r : Nat) :
    (1 - stxswOf base (r + 1) * pp (r + 1) 0)
      * (latchOf base pp msgcol (r + 1) - latchOf base pp msgcol r) = 0 := by
  simp only [latchOf, loadOf]
  rcases load_01 L F (r + 1) with hk | hk <;> rw [hk] <;> ring



theorem sat_ogc0 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc0 := by
  intro r hr; simp only [ogc0, traceOf_main, m2962, m2961', m2965', m6053]
  linear_combination F.start_has_output r

theorem sat_ogc13 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc13 := by
  intro r hr
  cases r with
  | zero => simp only [ogc13, traceOf_main, m4373, txidxOf]; ring
  | succ r => simp only [ogc13, traceOf_main, m4373, first_succ]; ring

theorem sat_ogc1 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc1 := by
  intro r hr; simp only [ogc1, traceOf_main, traceOf_pp, m2962, m3948, m1520']
  linear_combination latch_load L F 1520 r

theorem sat_ogc2 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc2 := by
  intro r hr; simp only [ogc2, traceOf_main, traceOf_pp, m2962, m3949, m1521']
  linear_combination latch_load L F 1521 r

theorem sat_ogc3 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc3 := by
  intro r hr; simp only [ogc3, traceOf_main, traceOf_pp, m2962, m3950, m1522']
  linear_combination latch_load L F 1522 r

theorem sat_ogc4 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc4 := by
  intro r hr; simp only [ogc4, traceOf_main, traceOf_pp, m2962, m3951, m1523']
  linear_combination latch_load L F 1523 r

theorem sat_ogc5 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc5 := by
  intro r hr; simp only [ogc5, traceOf_main, traceOf_pp, m2962, m3952, m1524']
  linear_combination latch_load L F 1524 r

theorem sat_ogc6 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc6 := by
  intro r hr; simp only [ogc6, traceOf_main, traceOf_pp, m2962, m3953, m1525']
  linear_combination latch_load L F 1525 r

theorem sat_ogc7 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc7 := by
  intro r hr; simp only [ogc7, traceOf_main, traceOf_pp, m2962, m3954, m1526']
  linear_combination latch_load L F 1526 r

theorem sat_ogc8 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc8 := by
  intro r hr; simp only [ogc8, traceOf_main, traceOf_pp, m2962, m3955, m1527']
  linear_combination latch_load L F 1527 r

theorem sat_ogc9 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc9 := by
  intro r hr; simp only [ogc9, traceOf_main, traceOf_pp, m2962, m3956, m1528']
  linear_combination latch_load L F 1528 r

theorem sat_ogc10 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc10 := by
  intro r hr; simp only [ogc10, traceOf_main, traceOf_pp, m2962, m3957, m1529']
  linear_combination latch_load L F 1529 r

theorem sat_ogc11 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc11 := by
  intro r hr; simp only [ogc11, traceOf_main, traceOf_pp, m2962, m3958, m1530']
  linear_combination latch_load L F 1530 r

theorem sat_ogc12 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc12 := by
  intro r hr; simp only [ogc12, traceOf_main, traceOf_pp, m2962, m3959, m1531']
  linear_combination latch_load L F 1531 r

theorem sat_ogc14 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc14 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc14]; ring) (fun r hr => ?_)
  simp only [ogc14, traceOf_main, traceOf_pp, m2962, m3948]
  linear_combination latch_hold L F 1520 r

theorem sat_ogc15 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc15 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc15]; ring) (fun r hr => ?_)
  simp only [ogc15, traceOf_main, traceOf_pp, m2962, m3949]
  linear_combination latch_hold L F 1521 r

theorem sat_ogc16 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc16 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc16]; ring) (fun r hr => ?_)
  simp only [ogc16, traceOf_main, traceOf_pp, m2962, m3950]
  linear_combination latch_hold L F 1522 r

theorem sat_ogc17 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc17 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc17]; ring) (fun r hr => ?_)
  simp only [ogc17, traceOf_main, traceOf_pp, m2962, m3951]
  linear_combination latch_hold L F 1523 r

theorem sat_ogc18 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc18 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc18]; ring) (fun r hr => ?_)
  simp only [ogc18, traceOf_main, traceOf_pp, m2962, m3952]
  linear_combination latch_hold L F 1524 r

theorem sat_ogc19 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc19 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc19]; ring) (fun r hr => ?_)
  simp only [ogc19, traceOf_main, traceOf_pp, m2962, m3953]
  linear_combination latch_hold L F 1525 r

theorem sat_ogc20 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc20 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc20]; ring) (fun r hr => ?_)
  simp only [ogc20, traceOf_main, traceOf_pp, m2962, m3954]
  linear_combination latch_hold L F 1526 r

theorem sat_ogc21 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc21 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc21]; ring) (fun r hr => ?_)
  simp only [ogc21, traceOf_main, traceOf_pp, m2962, m3955]
  linear_combination latch_hold L F 1527 r

theorem sat_ogc22 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc22 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc22]; ring) (fun r hr => ?_)
  simp only [ogc22, traceOf_main, traceOf_pp, m2962, m3956]
  linear_combination latch_hold L F 1528 r

theorem sat_ogc23 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc23 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc23]; ring) (fun r hr => ?_)
  simp only [ogc23, traceOf_main, traceOf_pp, m2962, m3957]
  linear_combination latch_hold L F 1529 r

theorem sat_ogc24 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc24 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc24]; ring) (fun r hr => ?_)
  simp only [ogc24, traceOf_main, traceOf_pp, m2962, m3958]
  linear_combination latch_hold L F 1530 r

theorem sat_ogc25 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) : Sat (traceOf base pp pub T) ogc25 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc25]; ring) (fun r hr => ?_)
  simp only [ogc25, traceOf_main, traceOf_pp, m2962, m3959]
  linear_combination latch_hold L F 1531 r

theorem sat_ogc26 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc26 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc26]; ring) (fun r hr => ?_)
  simp only [ogc26, traceOf_main, traceOf_pp, m4373, txidxOf]
  rcases smlast_01 L r with h | h <;> rw [h] <;> ring

theorem sat_ogc27 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc27 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc27]; ring) (fun r hr => ?_)
  simp only [ogc27, traceOf_main, traceOf_pp, m2959', m2954', m2962, m4378']
  linear_combination F.slktx_hold r hr

theorem sat_ogc28 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc28 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc28]; ring) (fun r hr => ?_)
  simp only [ogc28, traceOf_main, traceOf_pp, m2959', m2954', m2962, m4380']
  linear_combination F.srgtx_hold r hr

theorem sat_ogc29 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc29 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc29]; ring) (fun r hr => ?_)
  simp only [ogc29, traceOf_main, traceOf_pp, m4373, m2962, txidxOf]
  rcases smlast_01 L r with h | h <;> rw [h] <;> ring

theorem sat_ogc30 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc30 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc30]; ring) (fun r hr => ?_)
  simp only [ogc30, traceOf_main, traceOf_pp, m4827, m2954', m2962, feegOf]; ring

theorem sat_ogc31 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc31 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc31]; ring) (fun r hr => ?_)
  simp only [ogc31, traceOf_main, traceOf_pp, m4828, m2962, m2955', m4608', m4375', noutOf]; ring

theorem sat_ogc32 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc32 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc32]; ring) (fun r hr => ?_)
  simp only [ogc32, traceOf_main, traceOf_pp, m538, m2954', m2962, m0', iamtDelOf]; ring

theorem sat_ogc33 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc33 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc33]; ring) (fun r hr => ?_)
  simp only [ogc33, traceOf_main, traceOf_pp, m539, m2954', m2962, m1', iamtDelOf]; ring

theorem sat_ogc34 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc34 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc34]; ring) (fun r hr => ?_)
  simp only [ogc34, traceOf_main, traceOf_pp, m540, m2962, m2955', m4608', m4375', m0', iamtInsOf]
  ring

theorem sat_ogc35 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc35 := by
  refine sat_trans (fun _ _ _ _ _ _ _ => by simp only [ogc35]; ring) (fun r hr => ?_)
  simp only [ogc35, traceOf_main, traceOf_pp, m541, m2962, m2955', m4608', m4375', m1', iamtInsOf]
  ring

theorem sat_ogc36 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc36 := by
  intro r hr
  simp only [ogc36, traceOf_main, m2962, m2954', stxswOf]
  rcases F.del01 r with h | h <;> rw [h] <;> ring

theorem sat_ogc37 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc37 := by
  intro r hr
  simp only [ogc37, traceOf_main, m2962]
  rcases stxsw_01 F r with h | h <;> rw [h] <;> ring

theorem sat_ogc38 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc38 := by
  intro r hr; simp only [ogc38, traceOf_main, m2962, m2954', m2960', stxswOf]; ring

theorem sat_ogc39 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc39 := by
  intro r hr; simp only [ogc39, traceOf_main, traceOf_pp, m3444, m2962]; ring

theorem sat_ogc40 (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Sat (traceOf base pp pub T) ogc40 := by
  intro r hr
  simp only [ogc40, traceOf_main, traceOf_pp, m4373, m5024', m2963']
  linear_combination F.txend_weld r


def allGates : List Gate :=
  [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, ogc13, ogc14, ogc15, ogc16, ogc17,
   ogc18, ogc19, ogc20, ogc21, ogc22, ogc23, ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, ogc30, ogc31, ogc32, ogc33,
   ogc34, ogc35, ogc36, ogc37, ogc38, ogc39, ogc40]

theorem allGates_length : allGates.length = 41 := rfl

/-- The built columns make all 41 grouping gates vanish over the integers on every row. -/
theorem grouping_sat (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    SatAll (traceOf base pp pub T) allGates := by
  intro g hg
  simp only [allGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [sat_ogc0 L F, sat_ogc1 L F, sat_ogc2 L F, sat_ogc3 L F, sat_ogc4 L F, sat_ogc5 L F, sat_ogc6 L F,
    sat_ogc7 L F, sat_ogc8 L F, sat_ogc9 L F, sat_ogc10 L F, sat_ogc11 L F, sat_ogc12 L F, sat_ogc13 L F,
    sat_ogc14 L F, sat_ogc15 L F, sat_ogc16 L F, sat_ogc17 L F, sat_ogc18 L F, sat_ogc19 L F, sat_ogc20 L F,
    sat_ogc21 L F, sat_ogc22 L F, sat_ogc23 L F, sat_ogc24 L F, sat_ogc25 L F, sat_ogc26 L F, sat_ogc27 L F,
    sat_ogc28 L F, sat_ogc29 L F, sat_ogc30 L F, sat_ogc31 L F, sat_ogc32 L F, sat_ogc33 L F, sat_ogc34 L F,
    sat_ogc35 L F, sat_ogc36 L F, sat_ogc37 L F, sat_ogc38 L F, sat_ogc39 L F, sat_ogc40 L F]

/-- Vanishing over the integers implies vanishing modulo the prime. -/
theorem satModP_of_sat {t : Trace} {g : Gate} (hs : Sat t g) : Specie.Lift.SatModP t g :=
  fun r hr => by rw [hs r hr]; rfl

/-- The built trace satisfies the region modulo the KoalaBear prime, which the STARK checks. -/
theorem grouping_satModP (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    Specie.Lift.SatAllModP (traceOf base pp pub T) allGates :=
  fun g hg => satModP_of_sat (grouping_sat L F g hg)

/-- For any read columns meeting the facts, a trace satisfying the whole region exists. -/
theorem grouping_complete (pub : Row) (L : Specie.Layout.Layout segs h pp) (F : Facts base pp T) :
    ∃ t : Trace, t.T = T ∧ t.pp = pp ∧ Specie.Lift.SatAllModP t allGates :=
  ⟨traceOf base pp pub T, rfl, rfl, grouping_satModP L F⟩

/-! ## Non-vacuity

`grouping_sat` is conditional on `Facts`, and a `Facts` no block could satisfy would make it vacuously true
— the failure `Layout` was sitting on until this campaign, and the one this very region's determinacy
argument is about. So an instance is exhibited rather than assumed.

The witness is the EMPTY block: no deletes, no inserts, every read column zero. That is deliberately the
weakest witness there is, and it settles exactly one thing — the six hypotheses are mutually consistent, so
the theorem above is not about an empty set of traces. It settles nothing about a block that carries a
transaction. Supplying that witness means driving the read columns from a real op stream, and until it
exists the honest reading of `grouping_sat` is "conditional on facts known to be consistent", not
"demonstrated on a block". -/

/-- Every column the region reads, set to zero. -/
def zeroBase : Nat → Row := fun _ _ => 0

theorem stxsw_zeroBase (r : Nat) : stxswOf zeroBase r = 0 := by simp [stxswOf, zeroBase]

theorem txidx_zeroBase (pp : Nat → Row) (r : Nat) : txidxOf zeroBase pp r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [txidxOf, ih, stxsw_zeroBase]

theorem facts_zeroBase (pp : Nat → Row) (T : Nat) : Facts zeroBase pp T where
  del01 := fun r => Or.inl (by simp [zeroBase])
  prevdel01 := fun r => Or.inl (by simp [zeroBase])
  start_has_output := fun r => by simp [stxsw_zeroBase]
  slktx_hold := fun r hr => by simp [zeroBase]
  srgtx_hold := fun r hr => by simp [zeroBase]
  txend_weld := fun r => by simp [txidx_zeroBase, zeroBase]

/-- The hypotheses are consistent: a satisfying trace exists at the four-segment layout shape. -/
theorem grouping_satisfiable : ∃ t : Trace, Specie.Lift.SatAllModP t allGates :=
  ⟨traceOf zeroBase (Specie.Layout.ppOf 4 8) (fun _ => 0) 32,
   grouping_satModP (Specie.Layout.layout_ppOf 4 8 (by decide)) (facts_zeroBase _ _)⟩

end Specie.Block.GroupingComplete
