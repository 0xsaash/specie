import Specie.Machines.ConstructProbe
import Specie.Machines.WitnessOf
import Specie.Machines.ReleaseFeeSum

/-!
Witness-side check of the release gross gates on the constructed block trace.
Proves that on the trace built from the witness, the two extracted gross gates hold on every
row: the witness record supplies the release selector for each segment and zero bits at the
start of an ordinary segment, and the column builder supplies the remaining rows. Helper
lemmas show a value carried through a segment is constant over it and zero on padding.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Specie.Machines.ReleaseGrossWitness

open Specie.Trace Specie.Layout Specie.Lift Specie.Machines.ColBuilder
open Specie.Machines.ConstructProbe Specie.Machines.WitnessInput Specie.Machines.WitnessOf

theorem segment_eq {x : Nat → Int} {segs h j : Nat} {pp : Nat → ColBuilder.Row}
    (L : Layout segs h pp)
    (carry : ∀ r, pp (r+1) 0 = 0 → pp r 3 = 0 → x (r+1) = x r)
    (i : Nat) (hi : i < h) : x (j*h+i) = x (j*h) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have modRow (k : Nat) (hk : k < h) : (j*h+k) % h = k := by
      rw [Nat.mul_comm j h, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have noLoad : pp (j*h+i+1) 0 = 0 := by
      rw [L.sc0, Nat.add_assoc, modRow (i+1) hi]; simp
    have noEnd : pp (j*h+i) 3 = 0 := by
      rw [L.smlast, modRow i (by omega), if_neg (by omega)]
    exact (carry _ noLoad noEnd).trans (ih (by omega))

theorem padding_zero {x : Nat → Int} {segs h : Nat} {pp : Nat → ColBuilder.Row}
    (L : Layout segs h pp) (positive : 0 < segs*h)
    (clear : ∀ r, pp r 3 = 1 → pp (r+1) 0 = 0 → x (r+1) = 0)
    (carry : ∀ r, pp (r+1) 0 = 0 → pp r 3 = 0 → x (r+1) = x r)
    (r : Nat) (hr : segs*h ≤ r) : x r = 0 := by
  induction r, hr using Nat.le_induction with
  | base =>
    have he := L.smlast_last_real positive
    have eq : segs*h-1+1 = segs*h := by omega
    simpa only [eq] using clear _ he (by rw [eq]; exact L.sc0_padding _ (by omega))
  | succ r hr ih =>
    exact (carry r (L.sc0_padding _ (by omega)) (L.smlast_padding r hr)).trans ih

/-- On the trace built from the witness, the two extracted gross gates hold on every row. -/
theorem off_gates (T segs h : Nat) (pp : Nat → ColBuilder.Row) (pub : ColBuilder.Row)
    (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (L : Layout segs h pp)
    (positive : 0 < segs*h) (release : Nat → Bool)
    (selector : ∀ r, w.SRELW r = if release (r/h) then 1 else 0)
    (bits : ∀ j, release j = false → ∀ i, i < 32 → w.RELG_BITS (j*h) i = 0) :
    SatAllModP (traceOfFree T (frOf w wired) pp pub)
      [Specie.Extracted.ReleaseFeeAccum.ogc5, Specie.Extracted.ReleaseFeeAccum.ogc6] := by
  let fr := frOf w wired
  have clearBits (j : Nat) (off : release j = false) (c : Nat)
      (lo : 6062 ≤ c) (hi : c < 6094) : fr (j*h) c = 0 := by
    interval_cases c <;> apply bits j off <;> decide
  have both (r : Nat) (off : release (r/h) = false) :
      c6056 fr pp pub r = 0 ∧ c6057 fr pp pub r = 0 := by
    have carryLo (k : Nat) (nl : pp (k+1) 0 = 0) (ne : pp k 3 = 0) :
        c6056 fr pp pub (k+1) = c6056 fr pp pub k := by simp [c6056, nl, ne]
    have carryHi (k : Nat) (nl : pp (k+1) 0 = 0) (ne : pp k 3 = 0) :
        c6057 fr pp pub (k+1) = c6057 fr pp pub k := by simp [c6057, nl, ne]
    by_cases real : r < segs*h
    · let j := r/h
      have hh := L.two_le
      have splitRow : j*h + r%h = r := by simpa [j, Nat.mul_comm] using Nat.div_add_mod r h
      have load : pp (j*h) 0 = 1 := by
        rw [L.sc0, if_pos ⟨by omega, by simp⟩]
      have zeroBits := clearBits j off
      have atStart : c6056 fr pp pub (j*h) = 0 ∧ c6057 fr pp pub (j*h) = 0 := by
        generalize eq : j*h = k at load zeroBits ⊢
        cases k <;> simp (disch := decide) [c6056, c6057, zeroBits, load]
      have hi := Nat.mod_lt r (by omega : 0 < h)
      simpa only [splitRow] using And.intro ((segment_eq L carryLo _ hi).trans atStart.1)
        ((segment_eq L carryHi _ hi).trans atStart.2)
    · exact ⟨padding_zero L positive (clear_c6056 (free := fr) (pub := pub)) carryLo r (by omega),
        padding_zero L positive (clear_c6057 (free := fr) (pub := pub)) carryHi r (by omega)⟩
  have rel (r : Nat) : (traceOfFree T fr pp pub).main r 4375 = w.SRELW r := by rfl
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> intro r hr
  · change ((1 - (traceOfFree T fr pp pub).main r 4375) * c6056 fr pp pub r) % _ = 0
    rw [rel, selector]
    cases he : release (r/h)
    · simp [(both r he).1]
    · simp
  · change ((1 - (traceOfFree T fr pp pub).main r 4375) * c6057 fr pp pub r) % _ = 0
    rw [rel, selector]
    cases he : release (r/h)
    · simp [(both r he).2]
    · simp

end Specie.Machines.ReleaseGrossWitness
