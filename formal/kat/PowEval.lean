import Specie.Machines.PowSpec
import Specie.Machines.FieldCollision
import Mathlib.Tactic

/-!
The PoW precommit fold at the array level, proved equal through to the serialized bytes.

The PoW KAT compared every stage against production except limbs to digest, so a wrong `foldWords`
(seed, order or a dropped step) could escape. This file evaluates the fold on arrays, reusing
`pzA`, `foldl_holds`, `foldl_pz_canon` and `val_of_canon`.

`Holds a d` is agreement in the field, but the PoW preimage needs bytes, which needs canonicality of
each limb. The chain is `powDigestA_holds` (array fold carries the model's limbs), then canonicality
derived from the fold ending in a compression (`powDigest_canon`), then byte equality
(`powDigestBytesA_eq_model`).
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.PowEval

open Specie.Protocol Specie.Poseidon2 Specie.Machines.LockAuth Specie.PermEval Specie.DigEval Specie.Machines.PowSpec

/-- An array per word, each carrying that word's limbs. -/
theorem forall2_holds_map : ∀ (r : List Word), List.Forall₂ Holds (r.map toA12) r
  | [] => List.Forall₂.nil
  | x :: xs => List.Forall₂.cons (holds_toA12 x) (forall2_holds_map xs)

/-- `powWords` yields exactly nine words, so the fold's tail is non-empty. -/
theorem powWords_length {h : RawHeader} {ws : List Word} (hw : powWords h = some ws) :
    ws.length = 9 := by
  unfold powWords at hw
  split at hw
  · simp only [Option.some.injEq] at hw; subst hw; simp [POW_WORDS]
  · exact absurd hw (by simp)

/-- The precommit fold on arrays: the first word is the seed, the rest fold left. -/
def powDigestA (h : RawHeader) : Option (Array K) :=
  match powWords h with
  | none => none
  | some [] => none
  | some (w :: r) => some ((r.map toA12).foldl pzA (toA12 w))

/-- The array fold carries the model fold's limbs, for seed, order and each step. -/
theorem powDigestA_holds (h : RawHeader) {a : Array K} {d : Word}
    (ha : powDigestA h = some a) (hd : powDigest h = some d) : Holds a d := by
  unfold powDigestA at ha
  unfold powDigest at hd
  cases hw : powWords h with
  | none => rw [hw] at ha; simp at ha
  | some ws =>
    rw [hw] at ha hd
    cases ws with
    | nil => simp [Option.bind, foldWords] at hd
    | cons w r =>
      simp only [Option.some.injEq] at ha
      simp only [foldWords, Option.some.injEq] at hd
      subst ha
      subst hd
      exact foldl_holds _ _ (forall2_holds_map r) _ _ (holds_toA12 w)

/-- The digest's 48 bytes read off the array; the evaluable twin of `powDigestBytes`. -/
def powDigestBytesA (a : Array K) : List Nat :=
  (List.range 48).map (fun k => ((a.getD (k / 4) 0).val / 256 ^ (k % 4)) % 256)

/-- Holds plus canonical limbs gives byte-level equality, not just field agreement. -/
theorem powDigestBytesA_eq {a : Array K} {d : Word} (hH : Holds a d)
    (hc : ∀ i : Fin 12, Specie.Machines.FieldCollision.Canon (d i)) :
    powDigestBytesA a = powDigestBytes d := by
  unfold powDigestBytesA powDigestBytes
  refine List.map_congr_left (fun k hk => ?_)
  have hk48 : k < 48 := List.mem_range.mp hk
  have h4 : k / 4 < 12 := by omega
  have hmod : k / 4 % 12 = k / 4 := Nat.mod_eq_of_lt h4
  have hval : (a.getD (k / 4) 0).val = (d ⟨k / 4 % 12, by omega⟩).toNat := by
    rw [hH (k / 4) h4]
    simp only [ofWord, dif_pos h4, hmod]
    have hcan := hc ⟨k / 4, h4⟩
    obtain ⟨h0, h1⟩ := hcan
    have := Specie.Poseidon2.val_of_canon (x := d ⟨k / 4, h4⟩) ⟨h0, h1⟩
    omega
  rw [hval]

/-- Every limb of the precommit is canonical, since the fold applies `PZ` at least once. -/
theorem powDigest_canon {h : RawHeader} {d : Word} (hd : powDigest h = some d) :
    ∀ i : Fin 12, Specie.Machines.FieldCollision.Canon (d i) := by
  unfold powDigest at hd
  cases hw : powWords h with
  | none => rw [hw] at hd; simp at hd
  | some ws =>
    rw [hw] at hd
    have hlen := powWords_length hw
    cases ws with
    | nil => simp at hlen
    | cons w r =>
      simp only [foldWords, Option.some.injEq] at hd
      subst hd
      have hr : r ≠ [] := by
        intro hnil; rw [hnil] at hlen; simp at hlen
      exact foldl_pz_canon r w hr

/-- The array fold's bytes equal the model's digest bytes. -/
theorem powDigestBytesA_eq_model (h : RawHeader) {a : Array K} {d : Word}
    (ha : powDigestA h = some a) (hd : powDigest h = some d) :
    powDigestBytesA a = powDigestBytes d :=
  powDigestBytesA_eq (powDigestA_holds h ha hd) (powDigest_canon hd)

end Specie.PowEval
