import Mathlib.Tactic

/-!
Fixed point of a row-local, depth-stratified definition, in the abstract.

`wired k r` (the input state of perm block `k` at row `r`) is defined from the trace, and the trace
is built from `wired`. This is harmless because of its shape: row `r` reads earlier rows freely,
but reads the same row only for blocks of strictly smaller depth (the wiring is acyclic within a
row). For any `step` with that shape, the row-by-row, stage-by-stage iteration reaches a fixed
point: `fin k r = step fin k r` for every block `k` in `K` and every row `r`.
Nothing here mentions Poseidon2 or the trace; the instance supplies the blocks, depths and
congruence of each wiring form.
-/

namespace Specie.Block.WiredFix

variable {S : Type} (zero : S) (step : (Nat → Nat → S) → Nat → Nat → S)

/-- History below row `r`, with `cur` as the stage value at row `r`. -/
def extend (Hp : Nat → Nat → S) (r : Nat) (cur : Nat → S) : Nat → Nat → S :=
  fun b r' => if r' < r then Hp b r' else if r' = r then cur b else zero

/-- Stages of one row: stage 0 is `zero`, stage n+1 applies `step` to stage n. -/
def iter (Hp : Nat → Nat → S) (r : Nat) : Nat → Nat → S
  | 0 => fun _ => zero
  | n + 1 => fun k => step (extend zero Hp r (iter Hp r n)) k r

/-- History after `r` rows, each row iterated `D` stages over the finished rows. -/
def hist (D : Nat) : Nat → Nat → Nat → S
  | 0 => fun k r' => iter zero step (fun _ _ => zero) 0 D k
  | r + 1 => fun k r' => if r' ≤ r then hist D r k r' else iter zero step (hist D r) (r + 1) D k

/-- The finished value of block `k` at row `r`. -/
def fin (D : Nat) (k r : Nat) : S := hist zero step D r k r

variable {zero step}


/-- Finished rows never change as later rows are added. -/
theorem hist_row (D : Nat) : ∀ r r' k, r' ≤ r → hist zero step D r k r' = hist zero step D r' k r' := by
  intro r
  induction r with
  | zero => intro r' k h; have : r' = 0 := by omega
            subst this; rfl
  | succ r ih =>
    intro r' k h
    by_cases hr : r' ≤ r
    · simp only [hist, if_pos hr]; exact ih r' k hr
    · have : r' = r + 1 := by omega
      subst this; rfl

/-- The finished rows strictly below row `r`. -/
def prev (D : Nat) : Nat → Nat → Nat → S
  | 0 => fun _ _ => zero
  | r + 1 => hist zero step D r

theorem fin_eq_iter (D : Nat) (r k : Nat) : fin zero step D k r = iter zero step (prev (zero := zero) (step := step) D r) r D k := by
  cases r with
  | zero => rfl
  | succ r => simp only [fin, hist, prev]; simp

variable (K : List Nat) (now seed allb : Nat → List Nat) (depth : Nat → Nat)

/-- The shape a step must have: congruence on what it reads, and strictly smaller depth. -/
structure Shape (zero : S) (step : (Nat → Nat → S) → Nat → Nat → S) : Prop where
  cong : ∀ k ∈ K, ∀ (W W' : Nat → Nat → S) (r : Nat),
    (∀ b ∈ now k, W b r = W' b r) → (r = 0 → ∀ b ∈ seed k, W b r = W' b r) →
    (∀ r' < r, ∀ b ∈ allb k, W b r' = W' b r') → step W k r = step W' k r
  deeper : ∀ k ∈ K, ∀ b ∈ now k ++ seed k, b ∈ K ∧ depth b < depth k

theorem iter_stable (hS : Shape K now seed allb depth zero step) (Hp : Nat → Nat → S) (r : Nat) :
    ∀ n, ∀ k ∈ K, depth k < n → iter zero step Hp r (n + 1) k = iter zero step Hp r n k := by
  intro n
  induction n with
  | zero => intro k _ h; omega
  | succ n ih =>
    intro k hk hd
    show step (extend zero Hp r (iter zero step Hp r (n + 1))) k r = step (extend zero Hp r (iter zero step Hp r n)) k r
    apply hS.cong k hk
    · intro b hb
      have := hS.deeper k hk b (List.mem_append.2 (Or.inl hb))
      simp only [extend, lt_irrefl, if_false, if_true]
      exact ih b this.1 (by omega)
    · intro _ b hb
      have := hS.deeper k hk b (List.mem_append.2 (Or.inr hb))
      simp only [extend, lt_irrefl, if_false, if_true]
      exact ih b this.1 (by omega)
    · intro r' hr' b _
      simp only [extend, if_pos hr']

/-- With `D` above every depth, finished values satisfy the defining equation at every row. -/
theorem fin_fixed (hS : Shape K now seed allb depth zero step) (D : Nat) (hD : ∀ k ∈ K, depth k < D) :
    ∀ k ∈ K, ∀ r, fin zero step D k r = step (fun b r' => fin zero step D b r') k r := by
  intro k hk r
  rw [fin_eq_iter]
  have h1 : iter zero step (prev (zero := zero) (step := step) D r) r D k
      = iter zero step (prev (zero := zero) (step := step) D r) r (D + 1) k :=
    (iter_stable K now seed allb depth hS _ r D k hk (hD k hk)).symm
  rw [h1]
  show step (extend zero (prev (zero := zero) (step := step) D r) r
      (iter zero step (prev (zero := zero) (step := step) D r) r D)) k r = _
  apply hS.cong k hk
  · intro b _
    simp only [extend, lt_irrefl, if_false, if_true]
    exact (fin_eq_iter D r b).symm
  · intro _ b _
    simp only [extend, lt_irrefl, if_false, if_true]
    exact (fin_eq_iter D r b).symm
  · intro r' hr' b _
    simp only [extend, if_pos hr']
    cases r with
    | zero => omega
    | succ r =>
      simp only [prev, fin]
      exact hist_row D r r' b (by omega)

end Specie.Block.WiredFix
