import Specie.Machines.Poseidon2Spec
import Mathlib.Tactic

/-!
Array-threaded evaluator for the Poseidon2 permutation, proved to agree with the spec.

`Poseidon2Spec` carries the state as a function `St = Nat -> K`, and each lane of each round reads
about 28 lanes of the previous round. Measured, evaluating one `PZ` limb that way did not finish
(6m40s, 2.4 GB), because the intermediate states are re-derived rather than shared. Here the state
is data: a 24-element array between rounds.

This is not a reimplementation: every round function is the spec's own (`extLin`, `fullRound`,
`partRound`, `begC`, `partC`, `endC`). Only `toArr` / `ofArr` move the state between lane function
and array. `PZM_eq : PZM = PZ` is proved, so a KAT comparison against `PZM` speaks about the
definition the theorems use. Agreement is on lanes below 24, which is all the spec reads, and `PZ`
projects only lanes below 12.
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.PermEval

open Specie.Poseidon2

/-- The state as data: 24 materialised lanes. -/
def toArr (s : St) : Array K := Array.ofFn (fun i : Fin 24 => s i.val)

-- `v` must stay a parameter: if inlined, the array is recomputed on every lane read.
/-- An array read back as a lane function; reads outside the array are 0. -/
@[noinline] def ofArr (v : Array K) : St := fun i => v.getD i 0

/-- Two states agree on the lanes the permutation actually reads (below 24). -/
def Agree (s t : St) : Prop := ∀ i, i < 24 → s i = t i

theorem getD_toArr (s : St) {i : Nat} (h : i < 24) : (toArr s).getD i 0 = s i := by
  simp [toArr, Array.getD, h]

theorem ofArr_toArr (s : St) : Agree (ofArr (toArr s)) s := by
  intro i h; simp only [ofArr]; exact getD_toArr s h


theorem fullSum_congr {s t : St} (h : Agree s t) : fullSum s = fullSum t := by
  simp only [fullSum]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
      h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega),
      h 12 (by omega), h 13 (by omega), h 14 (by omega), h 15 (by omega), h 16 (by omega), h 17 (by omega),
      h 18 (by omega), h 19 (by omega), h 20 (by omega), h 21 (by omega), h 22 (by omega), h 23 (by omega)]

theorem mds4_congr {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) : mds4 s i = mds4 t i := by
  simp only [mds4]
  rw [h (4 * (i / 4)) (by omega), h (4 * (i / 4) + 1) (by omega),
      h (4 * (i / 4) + 2) (by omega), h (4 * (i / 4) + 3) (by omega)]

theorem colSum_congr {f g : St} (h : ∀ j, j < 24 → f j = g j) (k : Nat) (hk : k < 4) :
    colSum f k = colSum g k := by
  simp only [colSum]
  rw [h k (by omega), h (k + 4) (by omega), h (k + 8) (by omega), h (k + 12) (by omega),
      h (k + 16) (by omega), h (k + 20) (by omega)]

theorem extLin_congr {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) :
    extLin s i = extLin t i := by
  simp only [extLin]
  rw [mds4_congr h i hi, colSum_congr (fun j hj => mds4_congr h j hj) (i % 4) (by omega)]

theorem intLin_congr {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) :
    intLin s i = intLin t i := by
  simp only [intLin]
  rw [fullSum_congr h, h i hi]

theorem fullRound_congr {rc : Nat → K} {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) :
    fullRound rc s i = fullRound rc t i := by
  simp only [fullRound]
  exact extLin_congr (fun j hj => by rw [h j hj]) i hi

theorem partRound_congr {c : K} {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) :
    partRound c s i = partRound c t i := by
  simp only [partRound]
  refine intLin_congr (fun j hj => ?_) i hi
  by_cases hj0 : j = 0
  · simp only [hj0, if_pos]
    rw [h 0 (by omega)]
  · simp only [if_neg hj0]
    exact h j hj


def begA (x : St) : Nat → Array K
  | 0 => toArr (extLin x)
  | k + 1 => toArr (fullRound (begC k) (ofArr (begA x k)))

def partA (x : St) : Nat → Array K
  | 0 => begA x 4
  | k + 1 => toArr (partRound (partC k) (ofArr (partA x k)))

def endA (x : St) : Nat → Array K
  | 0 => partA x 23
  | k + 1 => toArr (fullRound (endC k) (ofArr (endA x k)))

/-- The permutation's 24 output lanes, as data. -/
def permArr (x : St) : Array K := endA x 4

/-- An output `Word` backed by an already-computed array, so each limb read is O(1). -/
@[noinline] def wordOf (v : Array K) : Specie.Machines.LockAuth.Word :=
  fun i => ((v.getD i.val 0).val : Int)

/-- The Int-word compression, mirroring `PZ` exactly. -/
def PZM (a b : Specie.Machines.LockAuth.Word) : Specie.Machines.LockAuth.Word :=
  wordOf (permArr (packW (ofWord a) (ofWord b)))


theorem begA_agree (x : St) : ∀ k, Agree (ofArr (begA x k)) (begState x k) := by
  intro k
  induction k with
  | zero => intro i hi; simp only [begA, begState, ofArr]; exact getD_toArr _ hi
  | succ n ih =>
    intro i hi
    simp only [begA, begState, ofArr]
    rw [getD_toArr _ hi]
    exact fullRound_congr ih i hi

theorem partA_agree (x : St) : ∀ k, Agree (ofArr (partA x k)) (partState x k) := by
  intro k
  induction k with
  | zero => exact begA_agree x 4
  | succ n ih =>
    intro i hi
    simp only [partA, partState, ofArr]
    rw [getD_toArr _ hi]
    exact partRound_congr ih i hi

theorem endA_agree (x : St) : ∀ k, Agree (ofArr (endA x k)) (endState x k) := by
  intro k
  induction k with
  | zero => exact partA_agree x 23
  | succ n ih =>
    intro i hi
    simp only [endA, endState, ofArr]
    rw [getD_toArr _ hi]
    exact fullRound_congr ih i hi

theorem permArr_agree (x : St) (i : Nat) (hi : i < 24) :
    (permArr x).getD i 0 = permute x i := by
  have h := endA_agree x 4 i hi
  simpa [permArr, permute, ofArr] using h

/-- `PZM` equals `PZ`: the fact the KAT harness rests on. -/
theorem PZM_eq : PZM = PZ := by
  funext a b i
  simp only [PZM, PZ, compress, wordOf]
  rw [permArr_agree _ i.val (by omega)]

end Specie.PermEval
