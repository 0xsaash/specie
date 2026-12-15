import Specie.Block.NativeBlock
import Specie.Protocol.SigVerifyInst
import Specie.Machines.MsgConnection
import Specie.Machines.DigitExtraction
import Specie.Machines.BaseDigits
import Specie.Machines.ExpandLiftRaw
import Specie.Machines.WotsChecksum
import Mathlib.Tactic

/-!
A native signature verification is a reconstructed one.

Proves that a `NativeVerify` witness also satisfies the in-circuit reconstructed predicate, the
converse of `native_of_reconstructed`. The words are the transaction's by `NativeVerify`, and the
checksum conjuncts follow because the digits are the protocol's own extraction. The base-b digit
repacking lemmas used by the proof live here too.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.NativeReconstructed
open Specie.Protocol Specie.Machines.LockAuth

open Specie.Machines.BaseDigits Specie.Machines.DigitExtraction

/-- The low k base-b digits of n, repacked, equal n mod b to the k. -/
theorem bsum_digits (b : Int) (hb : 2 ≤ b) (n : Int) (hn : 0 ≤ n) :
    ∀ k, bsum b (fun j => n / b ^ j % b) k = n % b ^ k :=
  bsum_div_digits b hb n

theorem bsum_congr_lt (b : Int) {f g : Nat → Int} :
    ∀ n, (∀ i, i < n → f i = g i) → bsum b f n = bsum b g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show bsum b f n + f n * b ^ n = bsum b g n + g n * b ^ n
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem msgSum_bounds (f : Nat → Int) (hf : ∀ i, 0 ≤ f i ∧ f i < 4) :
    ∀ k, 0 ≤ msgSum f k ∧ msgSum f k ≤ 3 * k := by
  intro k
  induction k with
  | zero => simp [msgSum]
  | succ k ih =>
    show 0 ≤ msgSum f k + f k ∧ msgSum f k + f k ≤ 3 * ((k + 1 : Nat) : Int)
    have := hf k
    push_cast
    constructor <;> omega


open Specie.Machines.LockAuth in
theorem msgAcc_eq (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word) (d : Word) :
    ∀ k, Specie.Machines.MsgLane.msgAcc E P d k =
      ((List.range k).map (fun j => Specie.Machines.MsgLane.single (if h : j < 16 then E d ⟨j, h⟩ % 65536 else 0))).foldl P ZERO := by
  intro k
  induction k with
  | zero => simp [Specie.Machines.MsgLane.msgAcc]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp [Specie.Machines.MsgLane.msgAcc, ih]

open Specie.Machines.LockAuth in
/-- A native signature verification implies the reconstructed verification. -/
theorem reconstructed_of_native {root msg : Word} {s : Specie.Protocol.SigVerifyInst.SigWitness}
    (hv : Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ root msg s) :
    Specie.Protocol.SigVerifyInst.VerifyReconstructed Specie.Poseidon2.PZ root msg s := by
  obtain ⟨seed, hm, -, hw, hd, hleaf, hroot⟩ := hv
  have hwlen : s.words.length = 16 := by rw [hw]; simp [Specie.Machines.MsgConnection.txWords]
  have hwj : ∀ j (hj : j < 16), s.words.getD j 0 = Specie.Machines.ExpandLiftRaw.EZ seed ⟨j, hj⟩ % 65536 := by
    intro j hj
    rw [hw]; simp [Specie.Machines.MsgConnection.txWords, List.getD_eq_getElem?_getD, hj]
  have hwb : ∀ j, j < 16 → 0 ≤ s.words.getD j 0 ∧ s.words.getD j 0 < 65536 := by
    intro j hj; rw [hwj j hj]
    exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hdb : ∀ i, i < 133 → 0 ≤ s.digits i ∧ s.digits i ≤ 3 := by
    intro i hi
    rw [hd i hi]
    unfold digitsOf msgDigitOf
    split_ifs
    · have := Int.emod_nonneg (s.words.getD (i / 8) 0 / 4 ^ (i % 8)) (by norm_num : (4 : Int) ≠ 0)
      have := Int.emod_lt_of_pos (s.words.getD (i / 8) 0 / 4 ^ (i % 8)) (by norm_num : (0 : Int) < 4)
      omega
    · have := Int.emod_nonneg (csOf s.words / 4 ^ (i - 128)) (by norm_num : (4 : Int) ≠ 0)
      have := Int.emod_lt_of_pos (csOf s.words / 4 ^ (i - 128)) (by norm_num : (0 : Int) < 4)
      omega
  have hmb : ∀ i, 0 ≤ msgDigitOf s.words i ∧ msgDigitOf s.words i < 4 := by
    intro i
    unfold msgDigitOf
    exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  refine ⟨?_, ?_, hdb, ?_, hleaf, hroot⟩
  · rw [hm, Specie.Machines.MsgLane.txMessage, msgAcc_eq, hw, Specie.Machines.MsgConnection.txWords, List.map_map]
    rfl
  ·
    apply List.ext_getElem (by simp [hwlen])
    intro j h1 h2
    have hj : j < 16 := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [pk_eq_bsum]
    have hw0 := hwb j hj
    have hgd : s.words.getD j 0 = s.words[j] := by simp [List.getD_eq_getElem?_getD, h1]
    have step : bsum 4 (fun k => s.digits (8 * j + k)) 8 = bsum 4 (fun k => s.words.getD j 0 / 4 ^ k % 4) 8 := by
      apply bsum_congr_lt
      intro k hk
      rw [hd (8 * j + k) (by omega)]
      unfold digitsOf msgDigitOf
      rw [if_pos (by omega), show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
    rw [step, bsum_digits 4 (by norm_num) _ hw0.1, ← hgd]
    exact (Int.emod_eq_of_lt hw0.1 (by simpa using hw0.2)).symm
  ·
    rw [psum_split]
    have hA : Specie.Machines.WotsChecksum.psum s.digits 128 = 384 - csOf s.words := by
      rw [psum_eq_msgSum _ _ (by omega)]
      have : msgSum s.digits 128 = msgSum (msgDigitOf s.words) 128 :=
        msgSum_congr 128 (fun i hi => by rw [hd i (by omega)]; simp [digitsOf, if_pos hi])
      rw [this]; simp only [csOf]; ring
    have hms := msgSum_bounds (msgDigitOf s.words) hmb 128
    have hcs0 : 0 ≤ csOf s.words := by simp only [csOf]; omega
    have hcs1 : csOf s.words < 4 ^ 5 := by simp only [csOf]; push_cast at hms; norm_num; omega
    have hB : bsum 4 (fun j => s.digits (128 + j)) 5 = csOf s.words := by
      have : bsum 4 (fun j => s.digits (128 + j)) 5 = bsum 4 (fun j => csOf s.words / 4 ^ j % 4) 5 := by
        apply bsum_congr_lt
        intro k hk
        rw [hd (128 + k) (by omega)]
        simp [digitsOf]
      rw [this, bsum_digits 4 (by norm_num) _ hcs0]
      exact Int.emod_eq_of_lt hcs0 (by simpa using hcs1)
    rw [hA, hB]; ring

end Specie.Block.NativeReconstructed
