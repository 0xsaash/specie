import Specie.Block.SecCols
import Specie.Gen.ExtractedBridge

/-!
Arithmetic of the bridge last-weld gates (`Bridge.ogc24..35`).

The tx-side lock digest `LKD` equals the lock-segment digest `LK2D`, limb by limb, at the trace's
last row. `weld_alg` shows these twelve gates hold on the constructed trace once the two 12-limb
latch registers agree at row `T - 1`; the `col17xx` lemmas unfold derived columns by `rfl`.
This file has no ledger dependency.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.BridgeWeldAlg

open Specie.Machines.ColBuilder (col)

theorem col1762 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1762 fr pp pub r = Specie.Machines.ColBuilder.c1762 fr pp pub r := rfl

theorem col1989 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1989 fr pp pub r = Specie.Machines.ColBuilder.c1989 fr pp pub r := rfl

theorem col1763 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1763 fr pp pub r = Specie.Machines.ColBuilder.c1763 fr pp pub r := rfl

theorem col1990 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1990 fr pp pub r = Specie.Machines.ColBuilder.c1990 fr pp pub r := rfl

theorem col1764 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1764 fr pp pub r = Specie.Machines.ColBuilder.c1764 fr pp pub r := rfl

theorem col1991 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1991 fr pp pub r = Specie.Machines.ColBuilder.c1991 fr pp pub r := rfl

theorem col1765 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1765 fr pp pub r = Specie.Machines.ColBuilder.c1765 fr pp pub r := rfl

theorem col1992 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1992 fr pp pub r = Specie.Machines.ColBuilder.c1992 fr pp pub r := rfl

theorem col1766 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1766 fr pp pub r = Specie.Machines.ColBuilder.c1766 fr pp pub r := rfl

theorem col1993 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1993 fr pp pub r = Specie.Machines.ColBuilder.c1993 fr pp pub r := rfl

theorem col1767 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1767 fr pp pub r = Specie.Machines.ColBuilder.c1767 fr pp pub r := rfl

theorem col1994 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1994 fr pp pub r = Specie.Machines.ColBuilder.c1994 fr pp pub r := rfl

theorem col1768 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1768 fr pp pub r = Specie.Machines.ColBuilder.c1768 fr pp pub r := rfl

theorem col1995 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1995 fr pp pub r = Specie.Machines.ColBuilder.c1995 fr pp pub r := rfl

theorem col1769 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1769 fr pp pub r = Specie.Machines.ColBuilder.c1769 fr pp pub r := rfl

theorem col1996 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1996 fr pp pub r = Specie.Machines.ColBuilder.c1996 fr pp pub r := rfl

theorem col1770 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1770 fr pp pub r = Specie.Machines.ColBuilder.c1770 fr pp pub r := rfl

theorem col1997 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1997 fr pp pub r = Specie.Machines.ColBuilder.c1997 fr pp pub r := rfl

theorem col1771 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1771 fr pp pub r = Specie.Machines.ColBuilder.c1771 fr pp pub r := rfl

theorem col1998 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1998 fr pp pub r = Specie.Machines.ColBuilder.c1998 fr pp pub r := rfl

theorem col1772 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1772 fr pp pub r = Specie.Machines.ColBuilder.c1772 fr pp pub r := rfl

theorem col1999 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1999 fr pp pub r = Specie.Machines.ColBuilder.c1999 fr pp pub r := rfl

theorem col1773 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 1773 fr pp pub r = Specie.Machines.ColBuilder.c1773 fr pp pub r := rfl

theorem col2000 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2000 fr pp pub r = Specie.Machines.ColBuilder.c2000 fr pp pub r := rfl

/-- If the two digest latches agree on every limb at the last row, gates ogc24..35 hold. -/
theorem weld_alg {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hT : 1 ≤ T)
    (hw : Specie.Machines.ColBuilder.c1762 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1989 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1763 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1990 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1764 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1991 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1765 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1992 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1766 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1993 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1767 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1994 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1768 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1995 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1769 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1996 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1770 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1997 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1771 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1998 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1772 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c1999 fr pp pub (T - 1) ∧ Specie.Machines.ColBuilder.c1773 fr pp pub (T - 1) = Specie.Machines.ColBuilder.c2000 fr pp pub (T - 1)) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub)
      [Specie.Extracted.Bridge.ogc24, Specie.Extracted.Bridge.ogc25, Specie.Extracted.Bridge.ogc26, Specie.Extracted.Bridge.ogc27, Specie.Extracted.Bridge.ogc28, Specie.Extracted.Bridge.ogc29, Specie.Extracted.Bridge.ogc30, Specie.Extracted.Bridge.ogc31, Specie.Extracted.Bridge.ogc32, Specie.Extracted.Bridge.ogc33, Specie.Extracted.Bridge.ogc34, Specie.Extracted.Bridge.ogc35] := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := hw
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc24, mc, col1762, col1989, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w0]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc25, mc, col1763, col1990, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w1]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc26, mc, col1764, col1991, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w2]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc27, mc, col1765, col1992, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w3]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc28, mc, col1766, col1993, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w4]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc29, mc, col1767, col1994, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w5]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc30, mc, col1768, col1995, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w6]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc31, mc, col1769, col1996, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w7]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc32, mc, col1770, col1997, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w8]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc33, mc, col1771, col1998, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w9]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc34, mc, col1772, col1999, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w10]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]
  · intro r hr
    simp only [Specie.Extracted.Bridge.ogc35, mc, col1773, col2000, Specie.Trace.last]
    by_cases hrT : r + 1 = T
    · have hr' : r = T - 1 := by omega
      subst hr'
      simp [w11]
    · simp [Specie.Machines.ConstructProbe.traceOfFree, hrT]

end Specie.Block.BridgeWeldAlg
