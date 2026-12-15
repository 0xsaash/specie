import Aeneas
import FullV2W.Coinbase

/-!
Relates the two sides of the canonicity check on a producer body's emission.
Production rejects a body whose declared emission differs from the sum of its coinbase amounts
(`sum_coinbase_amounts`, then a comparison), and the model rejects when the emission differs from
the sum of the coinbase item amounts. This file proves the translated sum computes that value.
It is separate from `Coinbase.lean`; new declarations belong in new files.
-/

namespace Specie.AeneasWire
open Aeneas Aeneas.Std Result
open specie_prover

/-- The translated coinbase sum from index `i` adds the remaining amounts to the accumulator. -/
def SumCoinbase : Prop :=
  ∀ (v : Slice CbPair) (i : Std.Usize) (acc : Std.U128),
    (i.val ≤ v.val.length
      ∧ acc.val + ((v.val.drop i.val).map (fun q => q.1.val)).sum < Std.U128.size) →
    Std.WP.dspec (tx_wire.sum_coinbase_amounts v i acc)
      (fun res => res.val = acc.val + ((v.val.drop i.val).map (fun q => q.1.val)).sum)

/-- `SumCoinbase` holds. -/
theorem sum_coinbase : SumCoinbase := by
  unfold SumCoinbase
  intro v
  dspec_induction tx_wire.sum_coinbase_amounts
  intro rec ih i acc hpre
  obtain ⟨hi, hov⟩ := hpre
  simp only
  split
  ·
    rw [Std.WP.dspec_ok]
    simp_all [List.drop_eq_nil_iff, Aeneas.Std.Slice.length]
  ·
    have hlt : i.val < v.val.length := by
      have := Aeneas.Std.Slice.len_val v
      first | (simp_all [Aeneas.Std.Slice.length]; omega) | simp_all [Aeneas.Std.Slice.length]
    have hsum : ((v.val.drop i.val).map (fun q => q.1.val)).sum
              = (v.val[i.val]).1.val + ((v.val.drop (i.val + 1)).map (fun q => q.1.val)).sum := by
      rw [List.drop_eq_getElem_cons hlt]
      first
        | simp only [List.map_cons, List.sum_cons]
        | rfl
        | simp [List.map_cons, List.sum_cons]
    step* by (first
      | omega
      | scalar_tac
      | (simp_all [Aeneas.Std.Slice.length]; omega)
      | simp_all [Aeneas.Std.Slice.length])
    all_goals (first
      | omega
      | (refine ⟨?_, ?_⟩ <;> simp_all [Aeneas.Std.Slice.length] <;> omega)
      | (simp_all [Aeneas.Std.Slice.length]; omega)
      | simp_all)

theorem sum_lt_u128 (l : List CbPair) (hlen : l.length ≤ 255) :
    (l.map (fun q => q.1.val)).sum < Std.U128.size := by
  have hle : (l.map (fun q => q.1.val)).sum ≤ l.length * Std.U64.max := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : a.1.val ≤ Std.U64.max := by scalar_tac
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ht := ih (by simp_all only [List.length_cons]; omega)
      have : (t.length + 1) * Std.U64.max = t.length * Std.U64.max + Std.U64.max := by ring
      omega
  have hmul : l.length * Std.U64.max ≤ 255 * Std.U64.max :=
    Nat.mul_le_mul_right _ hlen
  have hfits : 255 * Std.U64.max < Std.U128.size := by scalar_tac
  omega

end Specie.AeneasWire
