import Aeneas

/-!
Admissibility lemmas for recursive Aeneas specs with preconditions.
dspec_induction closes its admissibility side goal with a theorem tagged @[dspec_admissible],
and Aeneas registers only dspec_func_admissible. A spec for a recursive function that must not
fail needs preconditions (cursor arithmetic can overflow usize), so its motive has the form
fun f => forall args, pre -> dspec (f args) p, which the registered lemma does not cover.
The missing piece is an implication whose hypothesis does not mention f; the other pieces come
from Lean core (admissible_pi, admissible_const_true, admissible_apply).
-/

namespace Specie.AeneasWire

open Aeneas Aeneas.Std
open Lean.Order

/-- An implication with a fixpoint-independent hypothesis preserves admissibility. -/
theorem admissible_imp {α : Sort u} [CCPO α] (A : Prop) (P : α → Prop)
    (hadm : admissible P) : admissible (fun x => A → P x) := by
  by_cases hA : A
  · simpa [hA] using hadm
  · simpa [hA] using (admissible_const_true (α := α))

/-- dspec_func_admissible with a precondition in front. -/
@[dspec_admissible]
theorem dspec_func_pre_admissible {α : Sort v} {β : Type _} (A : Prop) (arg : α) (p : Std.WP.Post β) :
    admissible (fun f : α → Result β => A → Std.WP.dspec (f arg) p) :=
  admissible_imp A _ (Std.WP.dspec_func_admissible arg p)

/-- Admissibility of dspec for a recursive function of two arguments. -/
@[dspec_admissible]
theorem dspec_func2_admissible {α β : Sort _} {γ : Type _} (a : α) (b : β) (p : Std.WP.Post γ) :
    admissible (fun f : α → β → Result γ => Std.WP.dspec (f a b) p) :=
  admissible_apply (fun (_ : α) (g : β → Result γ) => Std.WP.dspec (g b) p) a
    (Std.WP.dspec_func_admissible b p)

/-- dspec_func2_admissible with a precondition. -/
@[dspec_admissible]
theorem dspec_func2_pre_admissible {α β : Sort _} {γ : Type _} (A : Prop) (a : α) (b : β)
    (p : Std.WP.Post γ) :
    admissible (fun f : α → β → Result γ => A → Std.WP.dspec (f a b) p) :=
  admissible_imp A _ (dspec_func2_admissible a b p)

/-- Admissibility for a fixpoint recursing on two of three quantified parameters. -/
@[dspec_admissible]
theorem dspec_pi3_func2_pre_admissible {ι₁ : Sort u} {ι₂ ι₃ γ : Type _}
    (A : ι₁ → ι₂ → ι₃ → Prop) (p : ι₁ → ι₂ → ι₃ → Std.WP.Post γ) :
    admissible (fun f : ι₂ → ι₃ → Result γ =>
      ∀ (v : ι₁) (i : ι₂) (acc : ι₃), A v i acc → Std.WP.dspec (f i acc) (p v i acc)) := by
  apply admissible_pi
  intro v
  apply admissible_pi
  intro i
  apply admissible_pi
  intro acc
  exact dspec_func2_pre_admissible (A v i acc) i acc (p v i acc)

/-- Two-quantifier form, when the fixed parameter is already introduced. -/
@[dspec_admissible]
theorem dspec_pi2_func2_pre_admissible {ι₂ ι₃ γ : Type _}
    (A : ι₂ → ι₃ → Prop) (p : ι₂ → ι₃ → Std.WP.Post γ) :
    admissible (fun f : ι₂ → ι₃ → Result γ =>
      ∀ (i : ι₂) (acc : ι₃), A i acc → Std.WP.dspec (f i acc) (p i acc)) := by
  apply admissible_pi
  intro i
  apply admissible_pi
  intro acc
  exact dspec_func2_pre_admissible (A i acc) i acc (p i acc)

end Specie.AeneasWire
