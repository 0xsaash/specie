import Specie.Block.EmissionSat
import Specie.Machines.SecFee

/-!
The era rate used by the security-fee gates equals `Specie.Machines.SecFee.bpsAtHeight`.

The builder's one-hot era flags, weighted by per-era rates, evaluate to the model's rate for the
block height, both in the gate's coefficient form and in the builder's form.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.EraBps

theorem era_bps_val (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (ht : Int) (hht : 0 ≤ ht)
    (h1 : pub 118 + 65536 * pub 119 = ht) (r : Nat) :
    (0 + Specie.Machines.ColBuilder.c5766 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5767 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5768 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5769 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5770 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5771 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5772 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5773 fr pp pub r * 12 + Specie.Machines.ColBuilder.c5774 fr pp pub r * 16 + Specie.Machines.ColBuilder.c5775 fr pp pub r * 18 + Specie.Machines.ColBuilder.c5776 fr pp pub r * 19 + Specie.Machines.ColBuilder.c5777 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5778 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5779 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5780 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5781 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5782 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5783 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5784 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5785 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5786 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5787 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5788 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5789 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5790 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5791 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5792 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5793 fr pp pub r * 20) = Specie.Machines.SecFee.bpsAtHeight ht ∧ (4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) = Specie.Machines.SecFee.bpsAtHeight ht := by
  have hh : Specie.Machines.SecFee.bpsAtHeight ht = Specie.Machines.SecFee.bpsAt (ht / 210000) := by
    unfold Specie.Machines.SecFee.bpsAtHeight; simp [Specie.CV1.HALVING_INTERVAL]
  rw [hh]
  simp only [Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, h1]
  by_cases hlt : ht < 5670000
  · simp only [if_pos hlt]
    obtain ⟨q, hq⟩ : ∃ q, q = ht / 210000 := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by omega
    have hq1 : q ≤ 26 := by omega
    rw [← hq]
    interval_cases q <;> simp only [Int.reduceEq, ↓reduceIte] <;> norm_num [Specie.Machines.SecFee.bpsAt, Specie.Machines.SecFee.SEC_FEE_BPS_MAX]
  · simp only [if_neg hlt]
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
    have e : Specie.Machines.SecFee.bpsAt (ht / 210000) = 20 := by
      rw [Specie.Machines.SecFee.bpsAt_saturated (by omega)]; rfl
    rw [e]
    constructor <;> norm_num

end Specie.Block.EraBps
