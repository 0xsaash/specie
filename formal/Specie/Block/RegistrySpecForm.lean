
import Specie.Machines.BridgeModel

/-!
The registry's spec-form auxiliary word and its equivalence to the modelled one.
The specification writes the registry leaf's mutable tail with `last_advance_height` (`lah`) in
limbs 7 and 8; the model, the Rust and the C++ leave those limbs zero. `rule:staticanchor` fixes
`lah = 0` at registration and preserves it, so the two encodings give identical leaves and roots.
The equivalence holds for any `mono`, `balance`, anchor state, chain id and forward pointer, and
needs no range premise. Control theorems show a nonzero or misplaced `lah` gives a different word.
-/

namespace Specie.Block.RegistrySpecForm

open Specie Specie.Protocol Specie.Machines.BridgeModel
open Specie.Machines.LockAuth (Word ZERO)


/-- The specification's auxiliary word, with `lah` explicit at limbs 7 and 8. -/
def specAuxWord (Q : Params) (mono balance lah : Int) : Word := w fun i =>
  if i = 0 then Q.DOM_REGISTRY
  else if i = 1 then mono % 65536 else if i = 2 then mono / 65536 % 65536
  else if i = 3 then balance % 65536 else if i = 4 then balance / 65536 % 65536
  else if i = 5 then balance / 4294967296 % 65536 else if i = 6 then balance / 281474976710656 % 65536
  else if i = 7 then lah % 65536 else if i = 8 then lah / 65536 % 65536
  else 0

/-- At `lah = 0` the spec-form word equals the modelled one. -/
theorem specAuxWord_zero (Q : Params) (mono balance : Int) :
    specAuxWord Q mono balance 0 = auxWord Q mono balance := by
  funext i
  obtain ⟨v, hv⟩ := i
  simp only [specAuxWord, auxWord, w]
  interval_cases v <;> norm_num


/-- The spec-form mutable word. -/
def specMutableWord (Q : Params) (H : Prim) (anchor : Word) (mono balance lah : Int) : Word :=
  H.P anchor (specAuxWord Q mono balance lah)

/-- The spec-form registered leaf. -/
def specRegLeaf (Q : Params) (H : Prim) (e : Entry) (lah : Int) : Word :=
  H.P (H.P e.chainId (specMutableWord Q H e.anchor e.mono e.balance lah))
      (H.P e.nextValue (limb0 e.nextIndex))

/-- At `lah = 0` the spec-form leaf equals the modelled leaf. -/
theorem specRegLeaf_zero (Q : Params) (H : Prim) (e : Entry) :
    specRegLeaf Q H e 0 = regLeaf Q H e := by
  unfold specRegLeaf regLeaf specMutableWord mutableWord
  rw [specAuxWord_zero]

def specRegLeafOf (Q : Params) (H : Prim) (lah : Int) : Option Entry → Word
  | none => ZERO
  | some e => specRegLeaf Q H e lah

theorem specRegLeafOf_zero (Q : Params) (H : Prim) (o : Option Entry) :
    specRegLeafOf Q H 0 o = regLeafOf Q H o := by
  cases o with
  | none => rfl
  | some e => exact specRegLeaf_zero Q H e

/-- The spec-form registry root. -/
def specRegistryRoot (Q : Params) (H : Prim) (lah : Int) (r : RegistryM) : Word :=
  Specie.Machines.Merkle.merkle H.P 30 (fun k => specRegLeafOf Q H lah (r k))

/-- At `lah = 0` the spec-form registry root equals the modelled root. -/
theorem specRegistryRoot_zero (Q : Params) (H : Prim) (r : RegistryM) :
    specRegistryRoot Q H 0 r = registryRootM Q H r := by
  unfold specRegistryRoot registryRootM
  have hf : (fun k => specRegLeafOf Q H 0 (r k)) = (fun k => regLeafOf Q H (r k)) :=
    funext fun k => specRegLeafOf_zero Q H (r k)
  rw [hf]


/-- Control: a `lah` with nonzero low limb gives a different word. -/
theorem specAuxWord_ne_of_lah_low_limb {Q : Params} {mono balance lah : Int}
    (h : ¬ ((65536 : Int) ∣ lah)) :
    specAuxWord Q mono balance lah ≠ auxWord Q mono balance := by
  intro heq
  have h7 := congrFun heq (⟨7, by omega⟩ : Fin 12)
  norm_num [specAuxWord, auxWord, w] at h7
  exact h h7

/-- Control: `lah = 2^16` differs from the modelled word at limb 8. -/
theorem specAuxWord_ne_at_lah_pow16 (Q : Params) (mono balance : Int) :
    specAuxWord Q mono balance 65536 ≠ auxWord Q mono balance := by
  intro heq
  have h8 := congrFun heq (⟨8, by omega⟩ : Fin 12)
  norm_num [specAuxWord, auxWord, w] at h8

/-- The same `lah` limbs placed at limbs 9 and 10 instead of 7 and 8. -/
def misplacedAuxWord (Q : Params) (mono balance lah : Int) : Word := w fun i =>
  if i = 0 then Q.DOM_REGISTRY
  else if i = 1 then mono % 65536 else if i = 2 then mono / 65536 % 65536
  else if i = 3 then balance % 65536 else if i = 4 then balance / 65536 % 65536
  else if i = 5 then balance / 4294967296 % 65536 else if i = 6 then balance / 281474976710656 % 65536
  else if i = 9 then lah % 65536 else if i = 10 then lah / 65536 % 65536
  else 0

/-- Control: a misplaced `lah` gives a different word. -/
theorem misplacedAuxWord_ne {Q : Params} {mono balance lah : Int}
    (h : ¬ ((65536 : Int) ∣ lah)) :
    misplacedAuxWord Q mono balance lah ≠ specAuxWord Q mono balance lah := by
  intro heq
  have h7 := congrFun heq (⟨7, by omega⟩ : Fin 12)
  norm_num [misplacedAuxWord, specAuxWord, w] at h7
  exact h (Int.dvd_of_emod_eq_zero h7.symm)

end Specie.Block.RegistrySpecForm
