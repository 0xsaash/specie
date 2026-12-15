import Specie.Machines.FieldCollision
import Specie.Machines.DigestStructural
import Mathlib.Tactic

/-!
Converts a lock-right collision into a field-level compression collision.

A lock-right collision is two different inputs to the compression function that give the same
output, found at a lock segment of the trace: the segment's two cells against the wire
transaction's encoded amount and mint commitment. The conversion shows all four inputs are
canonical field-limb words, so the word-level inequality becomes a genuine field-level collision.
The trace cells are canonical by assumption of the trace; the amount is canonical because the
native lock-amount rule bounds it; the mint commitment is a hash output. The lock amount rule and
the lock-chain rule are inputs (native refinement assumptions); the hash identification and the
constants FLOOR and A_MAX are standing premises. Provenance (segment bound, transaction
membership, lock kind) is kept in the conclusion.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.LockRightConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Protocol

/-- The encoded amount has canonical limbs when 0 <= a <= 4294967295. -/
theorem amountWord_canon {a : Int} (h0 : 0 ≤ a) (h1 : a ≤ 4294967295) :
    ∀ i, Specie.Machines.FieldCollision.Canon (amountWord a i) := by
  intro i
  simp only [amountWord, w, lo16, hi16]
  split
  · exact ⟨Int.emod_nonneg a (by norm_num), by
      have := Int.emod_lt_of_pos a (show (0:Int) < 65536 by norm_num); omega⟩
  · split
    · exact ⟨Int.ediv_nonneg h0 (by norm_num), by
        have : a / 65536 ≤ 4294967295 / 65536 := Int.ediv_le_ediv (by norm_num) h1
        norm_num at this; omega⟩
    · exact ⟨le_refl 0, by norm_num⟩

/-- A mint commitment has canonical limbs once the compression is identified with PZ. -/
theorem mintCommit_canon {Q : Params} {H : Prim} (hP : H.P = PZ) (o : MintOpening) :
    ∀ i, Specie.Machines.FieldCollision.Canon (mintCommit Q H o i) := by
  intro i
  simp only [mintCommit, hP]
  exact Specie.Machines.FieldCollision.pz_canon _ _ i

/-- A lock-right collision yields a field-level compression collision with provenance. -/
theorem lockRight_compression_collision
    {t : Trace} {P : Word → Word → Word} {H : Prim} {hh segs : Nat} {b : Body Sig} {Q : Params}
    (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = P) (hPZ : P = PZ)
    (hamax : Q.A_MAX = 4294967295) (hfloor : Q.FLOOR = 21000)
    (hamt : ∀ (k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
      b.txs[k]? = some tx → tx.kind = .lock a o mc → Q.FLOOR ≤ a ∧ a ≤ Q.A_MAX)
    (hmc : ∀ (k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
      b.txs[k]? = some tx → tx.kind = .lock a o mc → mc = mintCommit Q H o)
    (hc : Specie.Machines.DigestStructural.LockRightCollision t P H hh segs b) :
    ∃ (js k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
      (js + 1) * hh ≤ segs * hh ∧ b.txs[k]? = some tx ∧ tx.kind = .lock a o mc
      ∧ Specie.Machines.FieldCollision.CompressionCollisionAt
          (word t (js * hh) 0) (word t (js * hh) 12) (amountWord a) mc := by
  obtain ⟨js, k, tx, a, o, mc, hjs, hk, hkind, heq, hne⟩ := hc
  refine ⟨js, k, tx, a, o, mc, hjs, hk, hkind, ?_, ?_⟩
  have hPZ' : H.P = PZ := by rw [hP, hPZ]
  have hL0 : ∀ i, Specie.Machines.FieldCollision.Canon (word t (js * hh) 0 i) := fun i => C.main _ _
  have hL1 : ∀ i, Specie.Machines.FieldCollision.Canon (word t (js * hh) 12 i) := fun i => C.main _ _
  have hA := hamt k tx a o mc hk hkind
  have hR0 : ∀ i, Specie.Machines.FieldCollision.Canon (amountWord a i) :=
    amountWord_canon (by rw [hfloor] at hA; omega) (by rw [hamax] at hA; exact hA.2)
  have hR1 : ∀ i, Specie.Machines.FieldCollision.Canon (mc i) := by
    rw [hmc k tx a o mc hk hkind]; exact mintCommit_canon hPZ' o
  · rcases hne with hne | hne
    · obtain ⟨i, hi, h⟩ := Specie.Machines.FieldCollision.ofWord_ne hL0 hR0 hne
      exact ⟨i, by omega, by simpa [packW, hi] using h⟩
    · obtain ⟨i, hi, h⟩ := Specie.Machines.FieldCollision.ofWord_ne hL1 hR1 hne
      exact ⟨12 + i, by omega, by simpa [packW, hi] using h⟩
  ·
    intro i hi
    rw [hP, hPZ] at heq
    have h := congrFun heq ⟨i, hi⟩
    simp only [PZ, compress] at h
    exact ZMod.val_injective _ (by exact_mod_cast h)

end Specie.Block.LockRightConversion
