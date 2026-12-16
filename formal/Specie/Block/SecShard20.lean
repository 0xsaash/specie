import Specie.Block.SecCols
import Specie.Block.EmissionSat
import Specie.Gen.ExtractedSecDiv

/-!
Security-fee division gates for the era whose security-fee rate is 20 basis points.
The security fee is floor(rate * input value / 10000); each theorem shows that the trace satisfies
one of the three division constraints (secg2, secg3, secg4) that enforce this floor, using the
range checks on the quotient remainder and carry columns.
Each rate has its own file so the six rate/gate groups compile in parallel; the files depend only
on the column definitions and the extracted constraints, not on the ledger.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.SecShard20

open Specie.Machines.ColBuilder (col)

theorem secg3_20 {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (ht : Int) (hht : 0 ≤ ht)
    (h1 : pub 118 + 65536 * pub 119 = ht)
    (hf01 : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1)
    (hwin : ∀ r, fr r 2963 = 1 → (0 ≤ Specie.Machines.ColBuilder.c538 fr pp pub r ∧ Specie.Machines.ColBuilder.c538 fr pp pub r ≤ 65535 * 32)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c539 fr pp pub r ∧ Specie.Machines.ColBuilder.c539 fr pp pub r ≤ 65535 * 32))
    (hg : ∀ r, 0 + Specie.Machines.ColBuilder.c5766 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5767 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5768 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5769 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5770 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5771 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5772 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5773 fr pp pub r * 12 + Specie.Machines.ColBuilder.c5774 fr pp pub r * 16 + Specie.Machines.ColBuilder.c5775 fr pp pub r * 18 + Specie.Machines.ColBuilder.c5776 fr pp pub r * 19 + Specie.Machines.ColBuilder.c5777 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5778 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5779 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5780 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5781 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5782 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5783 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5784 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5785 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5786 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5787 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5788 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5789 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5790 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5791 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5792 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5793 fr pp pub r * 20 = 20) (hc : ∀ r, (4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) = 20) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Extracted.Emission.ogc3 := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  intro r hr
  have hf := hf01 r
  have hw := hwin r
  simp only [Specie.Extracted.Emission.ogc3, mc, hP, Specie.Block.EmissionSat.col5766, Specie.Block.EmissionSat.col5767, Specie.Block.EmissionSat.col5768, Specie.Block.EmissionSat.col5769, Specie.Block.EmissionSat.col5770, Specie.Block.EmissionSat.col5771, Specie.Block.EmissionSat.col5772, Specie.Block.EmissionSat.col5773, Specie.Block.EmissionSat.col5774, Specie.Block.EmissionSat.col5775, Specie.Block.EmissionSat.col5776, Specie.Block.EmissionSat.col5777, Specie.Block.EmissionSat.col5778, Specie.Block.EmissionSat.col5779, Specie.Block.EmissionSat.col5780, Specie.Block.EmissionSat.col5781, Specie.Block.EmissionSat.col5782, Specie.Block.EmissionSat.col5783, Specie.Block.EmissionSat.col5784, Specie.Block.EmissionSat.col5785, Specie.Block.EmissionSat.col5786, Specie.Block.EmissionSat.col5787, Specie.Block.EmissionSat.col5788, Specie.Block.EmissionSat.col5789, Specie.Block.EmissionSat.col5790, Specie.Block.EmissionSat.col5791, Specie.Block.EmissionSat.col5792, Specie.Block.EmissionSat.col5793, Specie.Block.SecCols.col5864, Specie.Block.SecCols.col5898, Specie.Block.SecCols.col5899, Specie.Block.SecCols.col5900, Specie.Block.SecCols.col5901, Specie.Block.SecCols.col5902, Specie.Block.SecCols.col5903, Specie.Block.SecCols.col5904, Specie.Block.SecCols.col5905, Specie.Block.SecCols.col5906, Specie.Block.SecCols.col5907, Specie.Block.SecCols.col5908, Specie.Block.SecCols.col5909, Specie.Block.SecCols.col5910, Specie.Block.SecCols.col5911, Specie.Block.SecCols.col5926, Specie.Block.SecCols.col5927, Specie.Block.SecCols.col5928, Specie.Block.SecCols.col5929, Specie.Block.SecCols.col5930, Specie.Block.SecCols.col5931, Specie.Block.SecCols.col5932, Specie.Block.SecCols.col5933, Specie.Block.SecCols.col5934, Specie.Block.SecCols.col5935, Specie.Block.SecCols.col5936, Specie.Block.SecCols.col5937, Specie.Block.SecCols.col5938, Specie.Block.SecCols.col5939, Specie.Block.SecCols.col5940, Specie.Block.SecCols.col538, Specie.Block.SecCols.col539, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c5864, Specie.Machines.ColBuilder.c5898, Specie.Machines.ColBuilder.c5899, Specie.Machines.ColBuilder.c5900, Specie.Machines.ColBuilder.c5901, Specie.Machines.ColBuilder.c5902, Specie.Machines.ColBuilder.c5903, Specie.Machines.ColBuilder.c5904, Specie.Machines.ColBuilder.c5905, Specie.Machines.ColBuilder.c5906, Specie.Machines.ColBuilder.c5907, Specie.Machines.ColBuilder.c5908, Specie.Machines.ColBuilder.c5909, Specie.Machines.ColBuilder.c5910, Specie.Machines.ColBuilder.c5911, Specie.Machines.ColBuilder.c5926, Specie.Machines.ColBuilder.c5927, Specie.Machines.ColBuilder.c5928, Specie.Machines.ColBuilder.c5929, Specie.Machines.ColBuilder.c5930, Specie.Machines.ColBuilder.c5931, Specie.Machines.ColBuilder.c5932, Specie.Machines.ColBuilder.c5933, Specie.Machines.ColBuilder.c5934, Specie.Machines.ColBuilder.c5935, Specie.Machines.ColBuilder.c5936, Specie.Machines.ColBuilder.c5937, Specie.Machines.ColBuilder.c5938, Specie.Machines.ColBuilder.c5939, Specie.Machines.ColBuilder.c5940]
  rw [hg r, hc r]
  generalize Specie.Machines.ColBuilder.c538 fr pp pub r = x at *
  generalize Specie.Machines.ColBuilder.c539 fr pp pub r = y at *
  generalize fr r 2963 = f at *
  rcases hf with rfl | rfl
  · simp
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hw rfl
  simp only [one_mul]
  obtain ⟨sec, hsec⟩ : ∃ sec : Int, sec = 20 * (x + 65536 * y) / 10000 := ⟨_, rfl⟩
  try rw [← hsec]
  have hs1 : sec * 10000 ≤ 20 * (x + 65536 * y) := by omega
  have hs2 : 20 * (x + 65536 * y) < sec * 10000 + 10000 := by omega
  have hs3 : 0 ≤ sec := by omega
  have hs4 : sec < 4294967296 := by omega
  obtain ⟨shi, hshi⟩ : ∃ shi : Int, shi = sec / 65536 % 65536 := ⟨_, rfl⟩
  try rw [← hshi]
  have hsh : shi = sec / 65536 := by omega
  have hsh1 : 65536 * shi ≤ sec := by omega
  have hsh2 : sec < 65536 * shi + 65536 := by omega
  have hsh3 : 0 ≤ shi := by omega
  obtain ⟨slo, hslo⟩ : ∃ slo : Int, slo = sec % 65536 := ⟨_, rfl⟩
  try rw [← hslo]
  have hsl : slo + 65536 * shi = sec := by omega
  have hsl0 : 0 ≤ slo := by omega
  have hsl1 : slo < 65536 := by omega
  clear hsec hshi hslo hsh
  have hc1 : -16384 ≤ shi * 10000 - 20 * y := by omega
  have hc2 : shi * 10000 - 20 * y < 16384 := by omega
  obtain ⟨rr, hrr⟩ : ∃ rr : Int, rr = 20 * (x + 65536 * y) - sec * 10000 := ⟨_, rfl⟩
  try rw [← hrr]
  obtain ⟨cc, hcc⟩ : ∃ cc : Int, cc = shi * 10000 - 20 * y := ⟨_, rfl⟩
  try rw [← hcc]
  have hr0 : 0 ≤ rr := by omega
  have hr1 : rr < 10000 := by omega
  have hcc1 : -16384 ≤ cc := by omega
  have hcc2 : cc < 16384 := by omega
  clear hs1 hs2 hsh1 hsh2 hc1 hc2
  have b14 := Specie.Block.SecCols.bits14 rr hr0 (by omega)
  have b15 := Specie.Block.SecCols.bits15 (cc + 16384) (by omega) (by omega)
  omega

theorem secg4_20 {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (ht : Int) (hht : 0 ≤ ht)
    (h1 : pub 118 + 65536 * pub 119 = ht)
    (hf01 : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1)
    (hwin : ∀ r, fr r 2963 = 1 → (0 ≤ Specie.Machines.ColBuilder.c538 fr pp pub r ∧ Specie.Machines.ColBuilder.c538 fr pp pub r ≤ 65535 * 32)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c539 fr pp pub r ∧ Specie.Machines.ColBuilder.c539 fr pp pub r ≤ 65535 * 32))
    (hg : ∀ r, 0 + Specie.Machines.ColBuilder.c5766 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5767 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5768 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5769 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5770 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5771 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5772 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5773 fr pp pub r * 12 + Specie.Machines.ColBuilder.c5774 fr pp pub r * 16 + Specie.Machines.ColBuilder.c5775 fr pp pub r * 18 + Specie.Machines.ColBuilder.c5776 fr pp pub r * 19 + Specie.Machines.ColBuilder.c5777 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5778 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5779 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5780 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5781 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5782 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5783 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5784 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5785 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5786 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5787 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5788 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5789 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5790 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5791 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5792 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5793 fr pp pub r * 20 = 20) (hc : ∀ r, (4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) = 20) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Extracted.Emission.ogc4 := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  intro r hr
  have hf := hf01 r
  have hw := hwin r
  simp only [Specie.Extracted.Emission.ogc4, mc, hP, Specie.Block.EmissionSat.col5766, Specie.Block.EmissionSat.col5767, Specie.Block.EmissionSat.col5768, Specie.Block.EmissionSat.col5769, Specie.Block.EmissionSat.col5770, Specie.Block.EmissionSat.col5771, Specie.Block.EmissionSat.col5772, Specie.Block.EmissionSat.col5773, Specie.Block.EmissionSat.col5774, Specie.Block.EmissionSat.col5775, Specie.Block.EmissionSat.col5776, Specie.Block.EmissionSat.col5777, Specie.Block.EmissionSat.col5778, Specie.Block.EmissionSat.col5779, Specie.Block.EmissionSat.col5780, Specie.Block.EmissionSat.col5781, Specie.Block.EmissionSat.col5782, Specie.Block.EmissionSat.col5783, Specie.Block.EmissionSat.col5784, Specie.Block.EmissionSat.col5785, Specie.Block.EmissionSat.col5786, Specie.Block.EmissionSat.col5787, Specie.Block.EmissionSat.col5788, Specie.Block.EmissionSat.col5789, Specie.Block.EmissionSat.col5790, Specie.Block.EmissionSat.col5791, Specie.Block.EmissionSat.col5792, Specie.Block.EmissionSat.col5793, Specie.Block.SecCols.col5865, Specie.Block.SecCols.col5926, Specie.Block.SecCols.col5927, Specie.Block.SecCols.col5928, Specie.Block.SecCols.col5929, Specie.Block.SecCols.col5930, Specie.Block.SecCols.col5931, Specie.Block.SecCols.col5932, Specie.Block.SecCols.col5933, Specie.Block.SecCols.col5934, Specie.Block.SecCols.col5935, Specie.Block.SecCols.col5936, Specie.Block.SecCols.col5937, Specie.Block.SecCols.col5938, Specie.Block.SecCols.col5939, Specie.Block.SecCols.col5940, Specie.Block.SecCols.col538, Specie.Block.SecCols.col539, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c5865, Specie.Machines.ColBuilder.c5926, Specie.Machines.ColBuilder.c5927, Specie.Machines.ColBuilder.c5928, Specie.Machines.ColBuilder.c5929, Specie.Machines.ColBuilder.c5930, Specie.Machines.ColBuilder.c5931, Specie.Machines.ColBuilder.c5932, Specie.Machines.ColBuilder.c5933, Specie.Machines.ColBuilder.c5934, Specie.Machines.ColBuilder.c5935, Specie.Machines.ColBuilder.c5936, Specie.Machines.ColBuilder.c5937, Specie.Machines.ColBuilder.c5938, Specie.Machines.ColBuilder.c5939, Specie.Machines.ColBuilder.c5940]
  rw [hg r, hc r]
  generalize Specie.Machines.ColBuilder.c538 fr pp pub r = x at *
  generalize Specie.Machines.ColBuilder.c539 fr pp pub r = y at *
  generalize fr r 2963 = f at *
  rcases hf with rfl | rfl
  · simp
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hw rfl
  simp only [one_mul]
  obtain ⟨sec, hsec⟩ : ∃ sec : Int, sec = 20 * (x + 65536 * y) / 10000 := ⟨_, rfl⟩
  try rw [← hsec]
  have hs1 : sec * 10000 ≤ 20 * (x + 65536 * y) := by omega
  have hs2 : 20 * (x + 65536 * y) < sec * 10000 + 10000 := by omega
  have hs3 : 0 ≤ sec := by omega
  have hs4 : sec < 4294967296 := by omega
  obtain ⟨shi, hshi⟩ : ∃ shi : Int, shi = sec / 65536 % 65536 := ⟨_, rfl⟩
  try rw [← hshi]
  have hsh : shi = sec / 65536 := by omega
  have hsh1 : 65536 * shi ≤ sec := by omega
  have hsh2 : sec < 65536 * shi + 65536 := by omega
  have hsh3 : 0 ≤ shi := by omega
  obtain ⟨slo, hslo⟩ : ∃ slo : Int, slo = sec % 65536 := ⟨_, rfl⟩
  try rw [← hslo]
  have hsl : slo + 65536 * shi = sec := by omega
  have hsl0 : 0 ≤ slo := by omega
  have hsl1 : slo < 65536 := by omega
  clear hsec hshi hslo hsh
  have hc1 : -16384 ≤ shi * 10000 - 20 * y := by omega
  have hc2 : shi * 10000 - 20 * y < 16384 := by omega
  obtain ⟨rr, hrr⟩ : ∃ rr : Int, rr = 20 * (x + 65536 * y) - sec * 10000 := ⟨_, rfl⟩
  try rw [← hrr]
  obtain ⟨cc, hcc⟩ : ∃ cc : Int, cc = shi * 10000 - 20 * y := ⟨_, rfl⟩
  try rw [← hcc]
  have hr0 : 0 ≤ rr := by omega
  have hr1 : rr < 10000 := by omega
  have hcc1 : -16384 ≤ cc := by omega
  have hcc2 : cc < 16384 := by omega
  clear hs1 hs2 hsh1 hsh2 hc1 hc2
  have b14 := Specie.Block.SecCols.bits14 rr hr0 (by omega)
  have b15 := Specie.Block.SecCols.bits15 (cc + 16384) (by omega) (by omega)
  omega

theorem secg2_20 {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (ht : Int) (hht : 0 ≤ ht)
    (h1 : pub 118 + 65536 * pub 119 = ht)
    (hf01 : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1)
    (hwin : ∀ r, fr r 2963 = 1 → (0 ≤ Specie.Machines.ColBuilder.c538 fr pp pub r ∧ Specie.Machines.ColBuilder.c538 fr pp pub r ≤ 65535 * 32)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c539 fr pp pub r ∧ Specie.Machines.ColBuilder.c539 fr pp pub r ≤ 65535 * 32))
    :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Extracted.SecDiv.ogc2 := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  intro r hr
  have hf := hf01 r
  have hw := hwin r
  simp only [Specie.Extracted.SecDiv.ogc2, Specie.Machines.ColBuilder.guardedMul_apply, mc, hP, Specie.Block.EmissionSat.col5766, Specie.Block.EmissionSat.col5767, Specie.Block.EmissionSat.col5768, Specie.Block.EmissionSat.col5769, Specie.Block.EmissionSat.col5770, Specie.Block.EmissionSat.col5771, Specie.Block.EmissionSat.col5772, Specie.Block.EmissionSat.col5773, Specie.Block.EmissionSat.col5774, Specie.Block.EmissionSat.col5775, Specie.Block.EmissionSat.col5776, Specie.Block.EmissionSat.col5777, Specie.Block.EmissionSat.col5778, Specie.Block.EmissionSat.col5779, Specie.Block.EmissionSat.col5780, Specie.Block.EmissionSat.col5781, Specie.Block.EmissionSat.col5782, Specie.Block.EmissionSat.col5783, Specie.Block.EmissionSat.col5784, Specie.Block.EmissionSat.col5785, Specie.Block.EmissionSat.col5786, Specie.Block.EmissionSat.col5787, Specie.Block.EmissionSat.col5788, Specie.Block.EmissionSat.col5789, Specie.Block.EmissionSat.col5790, Specie.Block.EmissionSat.col5791, Specie.Block.EmissionSat.col5792, Specie.Block.EmissionSat.col5793, Specie.Block.SecCols.col5898, Specie.Block.SecCols.col5899, Specie.Block.SecCols.col5900, Specie.Block.SecCols.col5901, Specie.Block.SecCols.col5902, Specie.Block.SecCols.col5903, Specie.Block.SecCols.col5904, Specie.Block.SecCols.col5905, Specie.Block.SecCols.col5906, Specie.Block.SecCols.col5907, Specie.Block.SecCols.col5908, Specie.Block.SecCols.col5909, Specie.Block.SecCols.col5910, Specie.Block.SecCols.col5911, Specie.Block.SecCols.col5912, Specie.Block.SecCols.col5913, Specie.Block.SecCols.col5914, Specie.Block.SecCols.col5915, Specie.Block.SecCols.col5916, Specie.Block.SecCols.col5917, Specie.Block.SecCols.col5918, Specie.Block.SecCols.col5919, Specie.Block.SecCols.col5920, Specie.Block.SecCols.col5921, Specie.Block.SecCols.col5922, Specie.Block.SecCols.col5923, Specie.Block.SecCols.col5924, Specie.Block.SecCols.col5925, Specie.Block.SecCols.col538, Specie.Block.SecCols.col539, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c5898, Specie.Machines.ColBuilder.c5899, Specie.Machines.ColBuilder.c5900, Specie.Machines.ColBuilder.c5901, Specie.Machines.ColBuilder.c5902, Specie.Machines.ColBuilder.c5903, Specie.Machines.ColBuilder.c5904, Specie.Machines.ColBuilder.c5905, Specie.Machines.ColBuilder.c5906, Specie.Machines.ColBuilder.c5907, Specie.Machines.ColBuilder.c5908, Specie.Machines.ColBuilder.c5909, Specie.Machines.ColBuilder.c5910, Specie.Machines.ColBuilder.c5911, Specie.Machines.ColBuilder.c5912, Specie.Machines.ColBuilder.c5913, Specie.Machines.ColBuilder.c5914, Specie.Machines.ColBuilder.c5915, Specie.Machines.ColBuilder.c5916, Specie.Machines.ColBuilder.c5917, Specie.Machines.ColBuilder.c5918, Specie.Machines.ColBuilder.c5919, Specie.Machines.ColBuilder.c5920, Specie.Machines.ColBuilder.c5921, Specie.Machines.ColBuilder.c5922, Specie.Machines.ColBuilder.c5923, Specie.Machines.ColBuilder.c5924, Specie.Machines.ColBuilder.c5925]
  generalize Specie.Machines.ColBuilder.c538 fr pp pub r = x at *
  generalize Specie.Machines.ColBuilder.c539 fr pp pub r = y at *
  generalize fr r 2963 = f at *
  rcases hf with rfl | rfl
  · simp
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hw rfl
  simp only [one_mul]
  obtain ⟨sec, hsec⟩ : ∃ sec : Int, sec = 20 * (x + 65536 * y) / 10000 := ⟨_, rfl⟩
  try rw [← hsec]
  have hs1 : sec * 10000 ≤ 20 * (x + 65536 * y) := by omega
  have hs2 : 20 * (x + 65536 * y) < sec * 10000 + 10000 := by omega
  have hs3 : 0 ≤ sec := by omega
  have hs4 : sec < 4294967296 := by omega
  obtain ⟨shi, hshi⟩ : ∃ shi : Int, shi = sec / 65536 % 65536 := ⟨_, rfl⟩
  try rw [← hshi]
  have hsh : shi = sec / 65536 := by omega
  have hsh1 : 65536 * shi ≤ sec := by omega
  have hsh2 : sec < 65536 * shi + 65536 := by omega
  have hsh3 : 0 ≤ shi := by omega
  obtain ⟨slo, hslo⟩ : ∃ slo : Int, slo = sec % 65536 := ⟨_, rfl⟩
  try rw [← hslo]
  have hsl : slo + 65536 * shi = sec := by omega
  have hsl0 : 0 ≤ slo := by omega
  have hsl1 : slo < 65536 := by omega
  clear hsec hshi hslo hsh
  have hc1 : -16384 ≤ shi * 10000 - 20 * y := by omega
  have hc2 : shi * 10000 - 20 * y < 16384 := by omega
  obtain ⟨rr, hrr⟩ : ∃ rr : Int, rr = 20 * (x + 65536 * y) - sec * 10000 := ⟨_, rfl⟩
  try rw [← hrr]
  obtain ⟨cc, hcc⟩ : ∃ cc : Int, cc = shi * 10000 - 20 * y := ⟨_, rfl⟩
  try rw [← hcc]
  have hr0 : 0 ≤ rr := by omega
  have hr1 : rr < 10000 := by omega
  have hcc1 : -16384 ≤ cc := by omega
  have hcc2 : cc < 16384 := by omega
  clear hs1 hs2 hsh1 hsh2 hc1 hc2
  have b14 := Specie.Block.SecCols.bits14 rr hr0 (by omega)
  have b15 := Specie.Block.SecCols.bits15 (cc + 16384) (by omega) (by omega)
  omega

end Specie.Block.SecShard20
