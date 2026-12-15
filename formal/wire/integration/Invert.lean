import Aeneas

/-!
Bind inversion and forward-reasoning lemmas for an accepted decode.

The decoder proof reasons forward from the acceptance equation (the decoder returned
`ok (some ...)`) instead of proving a `dspec` over the whole decoder. A `dspec` tolerates
divergence but not failure, so it would require the axiomatized tail parsers to be total.
`Result` is not inductive, so inversion goes through `Result.match`, whose target
`MatchResult` (`ok | div | vis`) is inductive.
-/

namespace Specie.AeneasWire
open Aeneas Aeneas.Std

/-- A diverging computation is never `ok`. -/
theorem result_ne_ok_of_div {α : Type u} {v : α} : (Result.div : Result α) ≠ .ok v := by
  intro h
  have := congrArg Result.match h
  simp at this

/-- A failure or effect node is never `ok`. -/
theorem result_ne_ok_of_vis {α : Type u} {v : α} {e k} : (Result.vis e k : Result α) ≠ .ok v := by
  intro h
  have := congrArg Result.match h
  simp at this

/-- If a bind returns `ok`, its first step and its continuation both returned `ok`. -/
theorem bind_eq_ok_inv {α : Type u} {β : Type v} {x : Result α} {f : α → Result β} {w : β}
    (h : Std.bind x f = .ok w) : ∃ a, x = .ok a ∧ f a = .ok w := by
  cases hm : x.match with
  | ok a =>
    have hx : x = .ok a := Result.match.isOk.mp hm
    subst hx
    exact ⟨a, rfl, by simpa using h⟩
  | div =>
    have hx : x = Result.div := Result.match.isDiv.mp hm
    subst hx
    exact absurd (by simpa using h) (result_ne_ok_of_div (v := w))
  | vis e k =>
    have hx : x = Result.vis e k := Result.match.isVis.mp hm
    subst hx
    simp only [Std.bind_vis] at h
    exact absurd h (result_ne_ok_of_vis)

theorem dspec_apply {α : Type u} {m : Result α} {P : Std.WP.Post α} {v : α}
    (h : Std.WP.dspec m P) (hm : m = .ok v) : P v := by
  rw [hm] at h
  exact (Std.WP.dspec_ok v).mp h

theorem spec_apply {α : Type u} {m : Result α} {P : Std.WP.Post α} {v : α}
    (h : Std.WP.spec m P) (hm : m = .ok v) : P v := by
  rw [hm] at h
  exact (Std.WP.spec_ok v).mp h

theorem result_ok_inj {α : Type u} {a b : α} (h : (Result.ok a : Result α) = .ok b) : a = b := by
  have := congrArg Result.match h
  simpa using this

end Specie.AeneasWire
