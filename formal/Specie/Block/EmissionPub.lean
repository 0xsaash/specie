import Specie.Block.EmissionSat

/-!
Emission public welds on the constructed trace.

The emission gates `ogc106` and `ogc107` tie public values 24 and 25 to the low and high 16 bits of
the era table's emission for the block height. The public values are the 16-bit limbs of
`emission(height)`, which the protocol formulas define as `50000000 / 2^(height / 210000)`, and the
era one-hot is defined by the trace builder from the height. This file proves both gates are
satisfied on the constructed trace.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.EmissionPub

open Specie.Machines.ColBuilder (col)

theorem emission_pub_sat {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (ht : Int) (hht : 0 ≤ ht)
    (h1 : pub 118 + 65536 * pub 119 = ht)
    (hE24 : pub 24 = (50000000 / 2 ^ (ht / 210000).toNat) % 65536) (hE25 : pub 25 = (50000000 / 2 ^ (ht / 210000).toNat) / 65536) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) [Specie.Extracted.Emission.ogc106, Specie.Extracted.Emission.ogc107] := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · intro r hr
    simp only [Specie.Extracted.Emission.ogc106, mc, hP, Specie.Block.EmissionSat.col5766, Specie.Block.EmissionSat.col5767, Specie.Block.EmissionSat.col5768, Specie.Block.EmissionSat.col5769, Specie.Block.EmissionSat.col5770, Specie.Block.EmissionSat.col5771, Specie.Block.EmissionSat.col5772, Specie.Block.EmissionSat.col5773, Specie.Block.EmissionSat.col5774, Specie.Block.EmissionSat.col5775, Specie.Block.EmissionSat.col5776, Specie.Block.EmissionSat.col5777, Specie.Block.EmissionSat.col5778, Specie.Block.EmissionSat.col5779, Specie.Block.EmissionSat.col5780, Specie.Block.EmissionSat.col5781, Specie.Block.EmissionSat.col5782, Specie.Block.EmissionSat.col5783, Specie.Block.EmissionSat.col5784, Specie.Block.EmissionSat.col5785, Specie.Block.EmissionSat.col5786, Specie.Block.EmissionSat.col5787, Specie.Block.EmissionSat.col5788, Specie.Block.EmissionSat.col5789, Specie.Block.EmissionSat.col5790, Specie.Block.EmissionSat.col5791, Specie.Block.EmissionSat.col5792, Specie.Block.EmissionSat.col5793, Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, h1]
    by_cases hlt : ht < 5670000
    · try simp only [if_pos hlt]
      obtain ⟨q, hq⟩ : ∃ q, q = ht / 210000 := ⟨_, rfl⟩
      have hq0 : 0 ≤ q := by omega
      have hq1 : q ≤ 26 := by omega
      rw [← hq]
      rw [← hq] at hE24 hE25
      interval_cases q <;> simp [hE24, hE25] <;> norm_num
    · try simp only [if_neg hlt]
      have n0 : ht / 210000 ≠ 0 := by omega
      have n1 : ht / 210000 ≠ 1 := by omega
      have n2 : ht / 210000 ≠ 2 := by omega
      have n3 : ht / 210000 ≠ 3 := by omega
      have n4 : ht / 210000 ≠ 4 := by omega
      have n5 : ht / 210000 ≠ 5 := by omega
      have n6 : ht / 210000 ≠ 6 := by omega
      have n7 : ht / 210000 ≠ 7 := by omega
      have n8 : ht / 210000 ≠ 8 := by omega
      have n9 : ht / 210000 ≠ 9 := by omega
      have n10 : ht / 210000 ≠ 10 := by omega
      have n11 : ht / 210000 ≠ 11 := by omega
      have n12 : ht / 210000 ≠ 12 := by omega
      have n13 : ht / 210000 ≠ 13 := by omega
      have n14 : ht / 210000 ≠ 14 := by omega
      have n15 : ht / 210000 ≠ 15 := by omega
      have n16 : ht / 210000 ≠ 16 := by omega
      have n17 : ht / 210000 ≠ 17 := by omega
      have n18 : ht / 210000 ≠ 18 := by omega
      have n19 : ht / 210000 ≠ 19 := by omega
      have n20 : ht / 210000 ≠ 20 := by omega
      have n21 : ht / 210000 ≠ 21 := by omega
      have n22 : ht / 210000 ≠ 22 := by omega
      have n23 : ht / 210000 ≠ 23 := by omega
      have n24 : ht / 210000 ≠ 24 := by omega
      have n25 : ht / 210000 ≠ 25 := by omega
      have n26 : ht / 210000 ≠ 26 := by omega
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, if_false]
      have e : (50000000 : Int) / 2 ^ (ht / 210000).toNat = 0 := by
        apply Int.ediv_eq_zero_of_lt (by positivity)
        have : 27 ≤ (ht / 210000).toNat := by omega
        calc (50000000 : Int) < 2 ^ 27 := by norm_num
          _ ≤ 2 ^ (ht / 210000).toNat := pow_le_pow_right₀ (by norm_num) this
      simp [hE24, hE25, e]
  · intro r hr
    simp only [Specie.Extracted.Emission.ogc107, mc, hP, Specie.Block.EmissionSat.col5766, Specie.Block.EmissionSat.col5767, Specie.Block.EmissionSat.col5768, Specie.Block.EmissionSat.col5769, Specie.Block.EmissionSat.col5770, Specie.Block.EmissionSat.col5771, Specie.Block.EmissionSat.col5772, Specie.Block.EmissionSat.col5773, Specie.Block.EmissionSat.col5774, Specie.Block.EmissionSat.col5775, Specie.Block.EmissionSat.col5776, Specie.Block.EmissionSat.col5777, Specie.Block.EmissionSat.col5778, Specie.Block.EmissionSat.col5779, Specie.Block.EmissionSat.col5780, Specie.Block.EmissionSat.col5781, Specie.Block.EmissionSat.col5782, Specie.Block.EmissionSat.col5783, Specie.Block.EmissionSat.col5784, Specie.Block.EmissionSat.col5785, Specie.Block.EmissionSat.col5786, Specie.Block.EmissionSat.col5787, Specie.Block.EmissionSat.col5788, Specie.Block.EmissionSat.col5789, Specie.Block.EmissionSat.col5790, Specie.Block.EmissionSat.col5791, Specie.Block.EmissionSat.col5792, Specie.Block.EmissionSat.col5793, Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, h1]
    by_cases hlt : ht < 5670000
    · try simp only [if_pos hlt]
      obtain ⟨q, hq⟩ : ∃ q, q = ht / 210000 := ⟨_, rfl⟩
      have hq0 : 0 ≤ q := by omega
      have hq1 : q ≤ 26 := by omega
      rw [← hq]
      rw [← hq] at hE24 hE25
      interval_cases q <;> simp [hE24, hE25] <;> norm_num
    · try simp only [if_neg hlt]
      have n0 : ht / 210000 ≠ 0 := by omega
      have n1 : ht / 210000 ≠ 1 := by omega
      have n2 : ht / 210000 ≠ 2 := by omega
      have n3 : ht / 210000 ≠ 3 := by omega
      have n4 : ht / 210000 ≠ 4 := by omega
      have n5 : ht / 210000 ≠ 5 := by omega
      have n6 : ht / 210000 ≠ 6 := by omega
      have n7 : ht / 210000 ≠ 7 := by omega
      have n8 : ht / 210000 ≠ 8 := by omega
      have n9 : ht / 210000 ≠ 9 := by omega
      have n10 : ht / 210000 ≠ 10 := by omega
      have n11 : ht / 210000 ≠ 11 := by omega
      have n12 : ht / 210000 ≠ 12 := by omega
      have n13 : ht / 210000 ≠ 13 := by omega
      have n14 : ht / 210000 ≠ 14 := by omega
      have n15 : ht / 210000 ≠ 15 := by omega
      have n16 : ht / 210000 ≠ 16 := by omega
      have n17 : ht / 210000 ≠ 17 := by omega
      have n18 : ht / 210000 ≠ 18 := by omega
      have n19 : ht / 210000 ≠ 19 := by omega
      have n20 : ht / 210000 ≠ 20 := by omega
      have n21 : ht / 210000 ≠ 21 := by omega
      have n22 : ht / 210000 ≠ 22 := by omega
      have n23 : ht / 210000 ≠ 23 := by omega
      have n24 : ht / 210000 ≠ 24 := by omega
      have n25 : ht / 210000 ≠ 25 := by omega
      have n26 : ht / 210000 ≠ 26 := by omega
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, if_false]
      have e : (50000000 : Int) / 2 ^ (ht / 210000).toNat = 0 := by
        apply Int.ediv_eq_zero_of_lt (by positivity)
        have : 27 ≤ (ht / 210000).toNat := by omega
        calc (50000000 : Int) < 2 ^ 27 := by norm_num
          _ ≤ 2 ^ (ht / 210000).toNat := pow_le_pow_right₀ (by norm_num) this
      simp [hE24, hE25, e]

end Specie.Block.EmissionPub
