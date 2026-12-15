import Specie.Machines.MsgLane

/-!
The fold transposition, as a library.

A `Word` is `Fin 12 → Int`, a function, so a hash result held as a `Word` re-runs the hash on
every limb read and a fold of `n` hashes costs `12 ^ n` reads. Executable Lean paths over the
protocol's compression therefore carry the accumulator as an array and read it back into a `Word`
once per step. This file proves that fold equivalence once, abstractly, leaving each use site one
obligation: that its array compression agrees with the spec's. It does not cover the permutation
itself, which `DigKat.lean` proves (`permArr_agree`).
-/

namespace Specie.WordFoldArray

open Specie.Machines.LockAuth

/-- A word's twelve limbs, read once into an array. -/
def toA (w : Word) : Array Int := Array.ofFn (fun i : Fin 12 => w i)

/-- An array read back as a word. -/
def ofA (v : Array Int) : Word := fun i => v.getD i.val 0

/-- The round trip word to array to word is the identity. -/
@[simp] theorem ofA_toA (w : Word) : ofA (toA w) = w := by
  funext i
  simp only [ofA, toA, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp

/-- Folding with an array accumulator, read back once per step, equals the `Word`-level fold. -/
theorem foldl_toA {P : Word → Word → Word} (inj : Int → Word) :
    ∀ (xs : List Int) (acc : Word),
      ofA (xs.foldl (fun a x => toA (P (ofA a) (inj x))) (toA acc))
        = (xs.map inj).foldl P acc := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x t ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, ofA_toA]
    exact ih (P acc (inj x))

end Specie.WordFoldArray