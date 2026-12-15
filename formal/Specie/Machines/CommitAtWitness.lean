import Specie.Machines.CommitChain
import Specie.Machines.WitnessSel
import Specie.Machines.WitnessFold
import Specie.Machines.BitsAtWitness

/-!
The commitment chain on the constructed witness.

`Specie.Machines.CommitChain.commit_chain` takes its row-0 and row-1 cell values as hypotheses
about the built columns. Here they are read off the witness record: `INO` on rows 0 and 1 of a
segment is `inoOf` (the fold rows start at in-segment row 2, so they do not touch it), the op
flags are the record's own, and `frOf` passes each of these columns through.
-/

set_option maxRecDepth 100000

set_option maxHeartbeats 4000000

namespace Specie.Machines.CommitAtWitness

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.WitnessInput Specie.Machines.WitnessSel Specie.Machines.BitsAtWitness
open Specie.Machines.WitnessOf Specie.Machines.WitnessPerm Specie.Machines.CommitChain

theorem frOf_ino (w : Wit) (wired : Nat → Nat → St) (r l : Nat) (hl : l < 24) (hn : l = 0 ∨ l = 1 ∨ 12 ≤ l) :
    frOf w wired r l = w.INO r l := by
  show frOfPerm wired (frOfWit w) r l = _
  rw [frOfPerm_passthrough wired (frOfWit w) r l (by interval_cases l <;> first | decide | omega)]
  interval_cases l <;> first | rfl | omega

theorem frOf_flag74 (w : Wit) (wired : Nat → Nat → St) (r : Nat) : frOf w wired r 4374 = w.SLOCKW r := by
  show frOfPerm wired (frOfWit w) r 4374 = _
  rw [frOfPerm_passthrough wired (frOfWit w) r 4374 (by unfold permGuards; omega)]; rfl

theorem frOf_flag76 (w : Wit) (wired : Nat → Nat → St) (r : Nat) : frOf w wired r 4376 = w.SREGW r := by
  show frOfPerm wired (frOfWit w) r 4376 = _
  rw [frOfPerm_passthrough wired (frOfWit w) r 4376 (by unfold permGuards; omega)]; rfl

theorem frOf_flag08 (w : Wit) (wired : Nat → Nat → St) (r : Nat) : frOf w wired r 4608 = w.SCB2 r := by
  show frOfPerm wired (frOfWit w) r 4608 = _
  rw [frOfPerm_passthrough wired (frOfWit w) r 4608 (by unfold permGuards; omega)]; rfl

open Specie.Gen.PubOfBlock in
/-- Given INO rows `[aw|ow]` and `[H.P aw ow|salt]`, the perm-72 row-1 output is `PZ (PZ aw ow) salt`. -/
theorem commit_at_witness_core (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (segs h n k : Nat)
    (w : Wit) (wired : Nat → Nat → St) (rest : Nat → Nat → Int) (pub : Specie.Machines.ColBuilder.Row)
    (hHP : ∀ a c, H.P a c = PZ a c)
    (hW : ∀ r, wired 72 r = wired_72 (fun r' c => Specie.Machines.ColBuilder.col c (frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r')
      (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (hh : 4 ≤ h) (hk0 : 1 ≤ k) (hk : k < segs)
    (hI : ∀ r l, r % h < 2 → w.INO r l = inoOf H b h rest r l)
    (aw ow sl : Specie.Machines.LockAuth.Word)
    (he0 : ∀ l, inoOf H b h rest (k * h) l = if l < 12 then wlimb aw l else if l < 24 then wlimb ow (l - 12) else rest (k * h) l)
    (he1 : ∀ l, inoOf H b h rest (k * h + 1) l = if l < 12 then wlimb (H.P aw ow) l else if l < 24 then wlimb sl (l - 12) else rest (k * h + 1) l)
    (hz : ∀ i, 2 ≤ i → i < 12 → lb aw i = 0)
    (l0 : w.SLOCKW (k * h) = 0) (r0 : w.SREGW (k * h) = 0)
    (l1 : w.SLOCKW (k * h + 1) = 0) (r1 : w.SREGW (k * h + 1) = 0) (s1 : w.SCB2 (k * h + 1) = 0)
    (i : Nat) (hi : i < 12) :
    frOf w wired (k * h + 1) (263 + i) = lb (PZ (PZ aw ow) sl) i := by
  have hd0 : k * h / h = k := Nat.mul_div_cancel k (by omega)
  have hm0 : k * h % h = 0 := Nat.mul_mod_left k h
  have hm1 : (k * h + 1) % h = 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hd1 : (k * h + 1) / h = k := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have row0 : ∀ l, l < 24 → (l = 0 ∨ l = 1 ∨ 12 ≤ l) → frOf w wired (k * h) l = inoOf H b h rest (k * h) l := by
    intro l hl hn; rw [frOf_ino w wired _ l hl hn, hI _ _ (by omega)]
  have row1 : ∀ l, l < 24 → (l = 0 ∨ l = 1 ∨ 12 ≤ l) → frOf w wired (k * h + 1) l = inoOf H b h rest (k * h + 1) l := by
    intro l hl hn; rw [frOf_ino w wired _ l hl hn, hI _ _ (by omega)]
  have e0 := he0
  have e1 := he1
  refine commit_chain segs h n k (frOf w wired) pub (wired 72) (frOf_carries w wired 72 (by decide)) hW hh (by omega) hk
    (by rw [frOf_flag74, l0]) (by rw [frOf_flag76, r0]) (by rw [frOf_flag74, l1]) (by rw [frOf_flag76, r1])
    (by rw [frOf_flag08, s1]) aw ow sl hz ?_ ?_ ?_ ?_ ?_ ?_ i hi
  · rw [row0 0 (by omega) (by omega), e0]; simp [wlimb, lb]
  · rw [row0 1 (by omega) (by omega), e0]; simp [wlimb, lb]
  · intro j hj; rw [row0 (12 + j) (by omega) (by omega), e0]; simp [wlimb, lb, show ¬ 12 + j < 12 by omega, show 12 + j < 24 by omega]
  · rw [row1 0 (by omega) (by omega), e1, hHP]; simp [wlimb, lb]
  · rw [row1 1 (by omega) (by omega), e1, hHP]; simp [wlimb, lb]
  · intro j hj; rw [row1 (12 + j) (by omega) (by omega), e1]; simp [wlimb, lb, show ¬ 12 + j < 12 by omega, show 12 + j < 24 by omega]

open Specie.Gen.PubOfBlock in
/-- For a coin segment k, the perm-72 output on row 1 is the coin's commitment `PZ (PZ aw ow) salt`. -/
theorem commit_at_witness (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (segs h n k : Nat)
    (w : Wit) (wired : Nat → Nat → St) (rest : Nat → Nat → Int) (pub : Specie.Machines.ColBuilder.Row)
    (hHP : ∀ a c, H.P a c = PZ a c)
    (hW : ∀ r, wired 72 r = wired_72 (fun r' c => Specie.Machines.ColBuilder.col c (frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r')
      (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (hh : 4 ≤ h) (hk0 : 1 ≤ k) (hk : k < segs)
    (hI : ∀ r l, r % h < 2 → w.INO r l = inoOf H b h rest r l)
    (aw ow sl : Specie.Machines.LockAuth.Word) (hc : (commitCoins H b)[k]? = some (some (aw, ow, sl)))
    (hz : ∀ i, 2 ≤ i → i < 12 → lb aw i = 0)
    (l0 : w.SLOCKW (k * h) = 0) (r0 : w.SREGW (k * h) = 0)
    (l1 : w.SLOCKW (k * h + 1) = 0) (r1 : w.SREGW (k * h + 1) = 0) (s1 : w.SCB2 (k * h + 1) = 0)
    (i : Nat) (hi : i < 12) :
    frOf w wired (k * h + 1) (263 + i) = lb (PZ (PZ aw ow) sl) i := by
  have hd0 : k * h / h = k := Nat.mul_div_cancel k (by omega)
  have hm0 : k * h % h = 0 := Nat.mul_mod_left k h
  have hm1 : (k * h + 1) % h = 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hd1 : (k * h + 1) / h = k := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  exact commit_at_witness_core H b segs h n k w wired rest pub hHP hW hh hk0 hk hI aw ow sl
    (fun l => by simp [inoOf, hd0, hm0, hc]) (fun l => by simp [inoOf, hd1, hm1, hc]) hz l0 r0 l1 r1 s1 i hi

end Specie.Machines.CommitAtWitness
