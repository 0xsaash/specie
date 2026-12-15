import Specie.Machines.Poseidon2Spec
import Specie.Machines.LiftCore
import Mathlib.Tactic

/-!
Poseidon2 perm-block faithfulness.

Every witness satisfying one compression block's constraints has output equal to the specified
permutation: for any cell assignment `c` and wired input `x`, if the block's equations at base
offset `off` hold, the output cells are `Poseidon2.permute x`. This derives the `*PermFaithful`
premises from the constraints instead of assuming them.
A block is a chain ext(x) -> 4 full rounds (cells BEG) -> 23 partial rounds (one cube cell PART
each, other lanes symbolic) -> 4 full rounds (cells END). Offsets: `pbeg k i = k*24 + i`,
`ppart k = 96 + k`, `pend k i = 119 + k*24 + i`; the output is `pend 3 i`.
That these equations are the AIR's is checked by the executable twin `pq_w24_perm_model.rs`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.PermFaithful

open Specie.Poseidon2

variable {c : Nat → K} {off : Nat} {x : St}

/-- Two states agree on the 24 lanes the permutation reads. -/
def EqOn24 (s s' : St) : Prop := ∀ i, i < 24 → s i = s' i

theorem eqOn24_refl (s : St) : EqOn24 s s := fun _ _ => rfl

theorem mds4_congr {s s' : St} (h : EqOn24 s s') : EqOn24 (mds4 s) (mds4 s') := by
  intro i hi
  have hb : 4 * (i / 4) + 3 < 24 := by omega
  simp only [mds4]
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

theorem colSum_congr {s s' : St} (h : EqOn24 s s') (k : Nat) (hk : k < 4) :
    colSum s k = colSum s' k := by
  simp only [colSum]
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

theorem extLin_congr {s s' : St} (h : EqOn24 s s') : EqOn24 (extLin s) (extLin s') := by
  intro i hi
  simp only [extLin]
  rw [mds4_congr h i hi, colSum_congr (mds4_congr h) (i % 4) (by omega)]

theorem fullSum_congr {s s' : St} (h : EqOn24 s s') : fullSum s = fullSum s' := by
  simp only [fullSum]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
    h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega),
    h 12 (by omega), h 13 (by omega), h 14 (by omega), h 15 (by omega), h 16 (by omega), h 17 (by omega),
    h 18 (by omega), h 19 (by omega), h 20 (by omega), h 21 (by omega), h 22 (by omega), h 23 (by omega)]

theorem intLin_congr {s s' : St} (h : EqOn24 s s') : EqOn24 (intLin s) (intLin s') := by
  intro i hi
  simp only [intLin]
  rw [fullSum_congr h, h i hi]

theorem fullRound_congr {s s' : St} (rc : Nat → K) (h : EqOn24 s s') :
    EqOn24 (fullRound rc s) (fullRound rc s') := by
  simp only [fullRound]
  exact extLin_congr (fun i hi => by rw [h i hi])

theorem partRound_congr {s s' : St} (k : K) (h : EqOn24 s s') :
    EqOn24 (partRound k s) (partRound k s') := by
  simp only [partRound]
  refine intLin_congr (fun i hi => ?_)
  by_cases h0 : i = 0
  · simp only [h0, if_pos rfl]; rw [h 0 (by omega)]
  · simp only [if_neg h0]; exact h i hi

/-- The BEG cells of full round `k`. -/
def begCells (c : Nat → K) (off k : Nat) : St := fun i => c (off + k * 24 + i)
/-- The END cells of full round `k`. -/
def endCells (c : Nat → K) (off k : Nat) : St := fun i => c (off + 119 + k * 24 + i)

/-- The state after `k` partial rounds as the AIR carries it: lane 0 from a cell. -/
def psCells (c : Nat → K) (off : Nat) : Nat → St
  | 0 => begCells c off 3
  | k + 1 => intLin (fun i => if i = 0 then c (off + 96 + k) else psCells c off k i)

/-- The constraints of one perm block on cells `c` at base `off` with wired input `x`. -/
structure PermBlock (c : Nat → K) (off : Nat) (x : St) : Prop where
  beg0 : ∀ i, i < 24 → begCells c off 0 i = fullRound (begC 0) (extLin x) i
  begS : ∀ k i, k < 3 → i < 24 → begCells c off (k + 1) i = fullRound (begC (k + 1)) (begCells c off k) i
  part : ∀ k, k < 23 → c (off + 96 + k) = (psCells c off k 0 + partC k) ^ 3
  end0 : ∀ i, i < 24 → endCells c off 0 i = fullRound (endC 0) (psCells c off 23) i
  endS : ∀ k i, k < 3 → i < 24 → endCells c off (k + 1) i = fullRound (endC (k + 1)) (endCells c off k) i

variable (B : PermBlock c off x)

/-- The beginning rounds' cells are the spec's states. -/
theorem beg_eq (B : PermBlock c off x) : ∀ k, k < 4 → EqOn24 (begCells c off k) (begState x (k + 1)) := by
  intro k
  induction k with
  | zero => intro _ i hi; simpa [begState] using B.beg0 i hi
  | succ k ih =>
    intro hk i hi
    have hprev := ih (by omega)
    rw [B.begS k i (by omega) hi]
    simpa [begState] using fullRound_congr (begC (k + 1)) hprev i hi

/-- The partial rounds' carried state is the spec's. -/
theorem part_eq (B : PermBlock c off x) : ∀ k, k ≤ 23 → EqOn24 (psCells c off k) (partState x k) := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    simpa [psCells, partState] using beg_eq B 3 (by omega) i hi
  | succ k ih =>
    intro hk i hi
    have hprev := ih (by omega)
    have h0 : c (off + 96 + k) = (partState x k 0 + partC k) ^ 3 := by
      rw [B.part k (by omega), hprev 0 (by omega)]
    show intLin (fun j => if j = 0 then c (off + 96 + k) else psCells c off k j) i = partState x (k + 1) i
    have : EqOn24 (fun j => if j = 0 then c (off + 96 + k) else psCells c off k j)
        (fun j => if j = 0 then (partState x k 0 + partC k) ^ 3 else partState x k j) := by
      intro j hj
      by_cases hj0 : j = 0
      · simp only [hj0, if_pos rfl]; exact h0
      · simp only [if_neg hj0]; exact hprev j hj
    simpa [partState, partRound] using intLin_congr this i hi

/-- The ending rounds' cells are the spec's states. -/
theorem end_eq (B : PermBlock c off x) : ∀ k, k < 4 → EqOn24 (endCells c off k) (endState x (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    rw [B.end0 i hi]
    simpa [endState] using fullRound_congr (endC 0) (part_eq B 23 le_rfl) i hi
  | succ k ih =>
    intro hk i hi
    have hprev := ih (by omega)
    rw [B.endS k i (by omega) hi]
    simpa [endState] using fullRound_congr (endC (k + 1)) hprev i hi

/-- A satisfying block's output cells are exactly the specified permutation of `x`. -/
theorem perm_block_faithful (B : PermBlock c off x) (i : Nat) (hi : i < 24) :
    c (off + 119 + 3 * 24 + i) = permute x i :=
  end_eq B 3 (by omega) i hi

/-- A trace's cells on row `r` read as field elements. -/
def cellK (t : Specie.Trace.Trace) (r : Nat) : Nat → K := fun c => ((t.main r c : Int) : K)

/-- With canonical cells, a block's twelve output cells form the integer word `PZ a b`. -/
theorem block_word {t : Specie.Trace.Trace} (C : Specie.Machines.LiftCore.CanonCells t) {r base : Nat}
    {a b : Specie.Machines.LockAuth.Word}
    (B : PermBlock (cellK t r) base (packW (ofWord a) (ofWord b))) :
    Specie.Machines.LockAuth.word t r (base + 191) = PZ a b := by
  funext i
  have hf := perm_block_faithful B i.val (by omega)
  have hidx : base + 119 + 3 * 24 + i.val = base + 191 + i.val := by omega
  rw [hidx] at hf
  have hc : ((t.main r (base + 191 + i.val) : Int) : K) = compress (ofWord a) (ofWord b) i.val := hf
  have := congrArg (fun z : K => (z.val : Int)) hc
  simpa [Specie.Machines.LockAuth.word, PZ, Poseidon2.val_of_canon (C.main r (base + 191 + i.val))] using this

/-- A block's output limbs are the protocol's compression `P a b` of two 12-limb words. -/
theorem compress_faithful (a b : Nat → K) (B : PermBlock c off (packW a b)) (i : Nat) (hi : i < 12) :
    c (off + 119 + 3 * 24 + i) = compress a b i :=
  perm_block_faithful B i (by omega)

end Specie.Machines.PermFaithful
