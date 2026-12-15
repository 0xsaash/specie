import Specie.Block.BatchMsg
import Specie.Machines.CommitChain

/-!
Faithfulness of the batch sponge and message-set perms on the honest wiring.

Block 7198 absorbs the packed word into the message accumulator `MACC`; block 7425 folds the
group message into the message-set digest `MSDL`. On the honest wiring each perm's output cells
equal the corresponding Poseidon2 compression of its input cells.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.BatchPermOf

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.ColBuilder Specie.Block.BatchMsg.Sponge Specie.Block.BatchMsg.SetDigest

theorem wired7348_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_7348 (fun r' c => col c fr pp pub r') pp pub r
      = packW (ofWord (maccW fr pp pub r)) (ofWord (Specie.Machines.MsgLane.single (col 7334 fr pp pub r))) := by
  funext i
  unfold wired_7348 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [maccW]
  · simp only [h1, if_false]
    by_cases h2 : i = 12
    · subst h2; simp [Specie.Machines.MsgLane.single]
    · have h3 : i - 12 ≠ 0 := by omega
      by_cases h4 : i < 24
      · have h5 : i - 12 < 12 := by omega
        interval_cases i <;> simp_all [Specie.Machines.MsgLane.single]
      · have h5 : ¬ (i - 12 < 12) := by omega
        simp only [h5, dif_neg, not_false_eq_true]
        repeat rw [if_neg (by omega)]

theorem wired7575_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_7575 (fun r' c => col c fr pp pub r') pp pub r
      = packW (ofWord (msdlW fr pp pub r)) (ofWord (fun i : Fin 12 => col (7539 + i.val) fr pp pub r)) := by
  funext i
  unfold wired_7575 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [msdlW]
  · simp only [h1, if_false]
    by_cases h4 : i < 24
    · have h5 : i - 12 < 12 := by omega
      interval_cases i <;> simp
    · have h5 : ¬ (i - 12 < 12) := by omega
      simp only [h5, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

/-- The sponge perm (7198) outputs `PZ (MACC) [WORD, 0..]` in its output cells. -/
theorem msp_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 7348 W) (hW : ∀ r, W r = wired_7348 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (7539 + i.val)) = PZ (maccW fr pp pub r) (Specie.Machines.MsgLane.single (c7334 fr pp pub r)) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 7348 + 191 + i.val = 7539 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired7348_pack fr pp pub r]
  simp only [PZ, compress, permute, toInt]
  rfl

/-- The message-set perm (7425) outputs `PZ (MSDL) (MSP out)` in its output cells. -/
theorem msdp_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 7575 W) (hW : ∀ r, W r = wired_7575 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (7766 + i.val)) = PZ (msdlW fr pp pub r) (fun i : Fin 12 => fr r (7539 + i.val)) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 7575 + 191 + i.val = 7766 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired7575_pack fr pp pub r]
  have : (fun i : Fin 12 => col (7539 + i.val) fr pp pub r) = (fun i : Fin 12 => fr r (7539 + i.val)) := by
    funext j; have := j.isLt; interval_cases (j.val) <;> rfl
  rw [this]
  simp only [PZ, compress, permute, toInt]

end Specie.Block.BatchPermOf
