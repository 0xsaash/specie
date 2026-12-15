import Mathlib.Tactic

/-!
Per-block work and cumulative work, as the specification states them.
Covers rule `inv:canonicity` clause (1), per-block work `floor(2^256/(target+1))` with `cum_work`
as the sum over blocks, and the statement of clause (2), that the aggregate advances `cum_work`
by each block's work (`def:chainagg`). Fork choice over candidates is outside this model.
Proves the division identity the work24 AIR enforces, uniqueness of the work value given the
remainder bound, and the fold accumulator's 16-bit carry chain equalling the unbounded sum.
It does not connect to the AIR or the fold itself; those correspondences are stated elsewhere.
-/

set_option autoImplicit false

namespace Specie.Machines.WorkSpec


/-- Per-block work: floor(2^256 / (target + 1)). -/
def workFromTarget (target : Nat) : Nat := 2 ^ 256 / (target + 1)

/-- Cumulative work of a chain, as the left fold the fold circuit performs. -/
def cumWork (targets : List Nat) : Nat :=
  targets.foldl (fun acc t => acc + workFromTarget t) 0


/-- The division identity in the AIR's shape: 2^256 = work*target + work + r. -/
theorem work_identity (target : Nat) :
    2 ^ 256 = workFromTarget target * target + workFromTarget target + 2 ^ 256 % (target + 1) := by
  have h := Nat.div_add_mod (2 ^ 256) (target + 1)
  have hrw : (target + 1) * (2 ^ 256 / (target + 1))
      = 2 ^ 256 / (target + 1) * target + 2 ^ 256 / (target + 1) := by ring
  unfold workFromTarget
  omega

/-- The remainder of 2^256 by target + 1 is at most target. -/
theorem work_remainder_le (target : Nat) : 2 ^ 256 % (target + 1) ≤ target :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))

/-- Any (w, r) with the division identity and r <= target is the true work and remainder. -/
theorem work_unique {target w r : Nat} (hid : 2 ^ 256 = w * target + w + r) (hr : r ≤ target) :
    w = workFromTarget target ∧ r = 2 ^ 256 % (target + 1) := by
  have hb : 0 < target + 1 := Nat.succ_pos _
  have hrw : (target + 1) * w = w * target + w := by ring
  have hid' : r + (target + 1) * w = 2 ^ 256 := by omega
  have := (Nat.div_mod_unique hb).mpr ⟨hid', by omega⟩
  unfold workFromTarget
  exact ⟨this.1.symm, this.2.symm⟩


/-- The fold with an arbitrary starting accumulator equals that accumulator plus the sum. -/
theorem cumWork_foldl (ts : List Nat) (a : Nat) :
    ts.foldl (fun acc t => acc + workFromTarget t) a = a + (ts.map workFromTarget).sum := by
  induction ts generalizing a with
  | nil => simp
  | cons h t ih => simp [ih]; ring

/-- Cumulative work equals the sum of per-block work. -/
theorem cumWork_eq_sum (ts : List Nat) : cumWork ts = (ts.map workFromTarget).sum := by
  simpa [cumWork] using cumWork_foldl ts 0

-- spec: def:chainagg
/-- Appending a block advances cumulative work by exactly that block's work. -/
theorem cumWork_append (ts : List Nat) (t : Nat) :
    cumWork (ts ++ [t]) = cumWork ts + workFromTarget t := by
  unfold cumWork
  rw [List.foldl_append]
  simp [cumWork_foldl]

/-- The empty chain has no work. -/
theorem cumWork_nil : cumWork [] = 0 := rfl

/-- Cumulative work is monotone under extending the chain. -/
theorem cumWork_le_append (ts : List Nat) (t : Nat) : cumWork ts ≤ cumWork (ts ++ [t]) := by
  rw [cumWork_append]; omega


/-- A harder (smaller) target is worth at least as much work. -/
theorem workFromTarget_antitone {a b : Nat} (h : a ≤ b) : workFromTarget b ≤ workFromTarget a := by
  unfold workFromTarget
  exact Nat.div_le_div_left (by omega) (Nat.succ_pos _)

/-- At the maximum target 2^232 a block is worth 2^24 - 1. -/
theorem workFromTarget_maxTarget : workFromTarget (2 ^ 232) = 16777215 := by decide

/-- The easiest representable target is worth one unit of work. -/
theorem workFromTarget_full : workFromTarget (2 ^ 256 - 1) = 1 := by decide

-- spec: def:nbits
/-- At target 0 the formula gives 2^256, whereas the node returns 0. -/
theorem workFromTarget_zero : workFromTarget 0 = 2 ^ 256 := by
  unfold workFromTarget; norm_num


/-- The accumulator group width: 16-bit groups, so base 65536. -/
def groupBase : Nat := 65536

/-- The value of a group vector, least-significant group first. -/
def ofGroups : List Nat → Nat
  | [] => 0
  | x :: xs => x + groupBase * ofGroups xs

/-- The per-group limb equations of the fold's cumulative-work accumulator. -/
inductive AccChain (cond : Nat) : List Nat → List Nat → List Nat → Nat → Nat → Prop
  | nil {c : Nat} : AccChain cond [] [] [] c c
  | cons {inner work out : Nat} {is ws os : List Nat} {cin cmid cout : Nat}
      (hinner : inner < groupBase) (hwork : work < groupBase)
      (hout : out < groupBase) (hcmid : cmid ≤ 1)
      (hsplit : cond * inner + work + cin = out + groupBase * cmid)
      (rest : AccChain cond is ws os cmid cout) :
      AccChain cond (inner :: is) (work :: ws) (out :: os) cin cout

/-- Two 16-bit groups and a carry bit stay below 2^17, so the 17-bit split suffices. -/
theorem split17_sufficient {cond inner work cin : Nat} (hc : cond ≤ 1) (hi : inner < groupBase)
    (hw : work < groupBase) (hcin : cin ≤ 1) : cond * inner + work + cin < 2 * groupBase := by
  have : cond * inner ≤ inner := by
    rcases Nat.lt_or_ge cond 1 with h | h
    · interval_cases cond <;> simp_all
    · have : cond = 1 := by omega
      simp [this]
  unfold groupBase at *
  omega

/-- The accumulator's carry out is forced to a single bit. -/
theorem carry_le_one {cond inner work cin out cmid : Nat} (hc : cond ≤ 1) (hi : inner < groupBase)
    (hw : work < groupBase) (hcin : cin ≤ 1)
    (hsplit : cond * inner + work + cin = out + groupBase * cmid) : cmid ≤ 1 := by
  have hlt := split17_sufficient hc hi hw hcin
  unfold groupBase at *
  omega

/-- Exiting groups plus the final carry recompose to entering plus work groups. -/
theorem AccChain.recompose {cond cin cout : Nat} {is ws os : List Nat}
    (h : AccChain cond is ws os cin cout) :
    ofGroups os + cout * groupBase ^ os.length = cond * ofGroups is + ofGroups ws + cin := by
  induction h with
  | nil => simp [ofGroups]
  | @cons inner work out is ws os cin cmid cout hinner hwork hout hcmid hsplit rest ih =>
    have hpow : cout * groupBase ^ (os.length + 1) = groupBase * (cout * groupBase ^ os.length) := by
      ring
    have hdist : cond * (inner + groupBase * ofGroups is)
        = cond * inner + groupBase * (cond * ofGroups is) := by ring
    simp only [ofGroups, List.length_cons]
    rw [hpow, hdist]
    unfold groupBase at *
    omega

/-- With a zero final carry the accumulator performs exact addition. -/
theorem AccChain.exact {cond cin : Nat} {is ws os : List Nat} (h : AccChain cond is ws os cin 0) :
    ofGroups os = cond * ofGroups is + ofGroups ws + cin := by
  have := h.recompose
  simpa using this

/-- The same exactness when the chain also starts at carry zero. -/
theorem AccChain.exact_from_zero {cond : Nat} {is ws os : List Nat}
    (h : AccChain cond is ws os 0 0) : ofGroups os = cond * ofGroups is + ofGroups ws := by
  have := h.exact
  simpa using this

/-- In the base step the exiting cumulative work is this block's work. -/
theorem AccChain.base_step {is ws os : List Nat} (h : AccChain 0 is ws os 0 0) :
    ofGroups os = ofGroups ws := by
  have := h.exact_from_zero
  simpa using this

-- spec: def:chainagg
/-- In the recursive step exiting work is entering work plus this block's work. -/
theorem AccChain.recursive_step {is ws os : List Nat} (h : AccChain 1 is ws os 0 0) :
    ofGroups os = ofGroups is + ofGroups ws := by
  have := h.exact_from_zero
  simpa using this

/-- If entering groups denote a chain's cumWork, exiting ones denote the extended chain's. -/
theorem acc_matches_cumWork {is ws os : List Nat} {ts : List Nat} {t : Nat}
    (h : AccChain 1 is ws os 0 0) (hin : ofGroups is = cumWork ts)
    (hw : ofGroups ws = workFromTarget t) :
    ofGroups os = cumWork (ts ++ [t]) := by
  rw [cumWork_append, ← hin, ← hw]
  exact h.recursive_step

/-- A one-block chain's accumulator value is that block's work. -/
theorem acc_matches_cumWork_base {is ws os : List Nat} {t : Nat}
    (h : AccChain 0 is ws os 0 0) (hw : ofGroups ws = workFromTarget t) :
    ofGroups os = cumWork [t] := by
  have : cumWork [t] = workFromTarget t := by
    rw [cumWork_eq_sum]; simp
  rw [this, ← hw]
  exact h.base_step

end Specie.Machines.WorkSpec
