import Specie.Machines.FieldCollision
import Specie.Protocol.ExecLink
import Mathlib.Tactic

/-!
Converts the commitment-collision alternatives of the execution link into concrete compression
collisions.
For a delete or an output, the trace's op leaf reads three cells that should be the coin's amount
word, owner and salt. If they differ while the commitment still matches, the commitment hash is
two-level: either the outer call (inner hash, salt) collides, or the inner call (amount word,
owner) collides. The conversion case-splits into these two events, each with named preimages.
The wire-side facts needed are the amount ceiling and canonical limbs of owner and salt. The
production transaction decoder enforces them; `WireRanges` bundles them as sourced assumptions.
It is not a proof that decoding implies them.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.CommitConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Specie.Protocol.ExecLink

variable {t : Trace} {P : Word → Word → Word}

/-- The encoded amount word is canonical when 0 <= a <= 2^32 - 1. -/
theorem amountWord_canon {a : Int} (h0 : 0 ≤ a) (h1 : a ≤ 4294967295) :
    ∀ i, Canon (amountWord a i) := by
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

-- Takes only the body: it does not mention wire bytes or decoding success, so it is an
-- assumption, not a refinement of the decoder. Matured and release slots are not covered.
/-- Amount ceiling, canonical owner/salt limbs and slot bound for every transaction coin. -/
structure WireRanges (b : Body Sig) : Prop where
  in_amount : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs,
    0 ≤ inp.coin.amount ∧ inp.coin.amount ≤ 4294967295
  out_amount : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs,
    0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295
  in_owner : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs, ∀ i, Canon (inp.coin.owner i)
  in_salt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs, ∀ i, Canon (inp.coin.salt i)
  out_owner : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs, ∀ i, Canon (o.coin.owner i)
  out_salt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs, ∀ i, Canon (o.coin.salt i)
  slots : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
    (∀ inp ∈ tx.inputs, inp.slot < 1073741824) ∧ (∀ o ∈ tx.outputs, o.slot < 1073741824)

/-- A compression collision on the outer salt layer or on the inner amount/owner layer. -/
def OuterOrInner (A B S : Word) (aw ow sa : Word) (P : Word → Word → Word) : Prop :=
  CompressionCollisionAt (P A B) S (P aw ow) sa ∨ CompressionCollisionAt A B aw ow

/-- A commitment collision on a wire input yields an outer or inner field collision. -/
theorem commitCollision_field_events {H : Prim} {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (hamt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs,
      0 ≤ inp.coin.amount ∧ inp.coin.amount ≤ 4294967295)
    (hown : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs, ∀ i, Canon (inp.coin.owner i))
    (hsalt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs, ∀ i, Canon (inp.coin.salt i))
    (hh : 2 ≤ h) (hTh : segs * h ≤ t.T)
    (hc : CommitCollision t P H h segs b) :
    ∃ (j : Nat) (k : Nat) (tx : Tx Sig) (inp : Input Sig),
      (j + 1) * h ≤ segs * h ∧ j * h + 1 < t.T ∧ b.txs[k]? = some tx ∧ inp ∈ tx.inputs
      ∧ OuterOrInner (word t (j * h) 0) (word t (j * h) 12) (word t (j * h + 1) 12)
          (amountWord inp.coin.amount) inp.coin.owner inp.coin.salt PZ := by
  obtain ⟨j, k, tx, inp, hj, htx, hinp, heq, hne⟩ := hc
  subst hPZ
  refine ⟨j, k, tx, inp, hj, ?_, htx, hinp, ?_⟩
  · have : j * h + h ≤ segs * h := by simpa [Nat.succ_mul] using hj
    omega
  have hPZ' : H.P = PZ := hP
  have hA : ∀ i, Canon (word t (j * h) 0 i) := fun i => C.main _ _
  have hB : ∀ i, Canon (word t (j * h) 12 i) := fun i => C.main _ _
  have hS : ∀ i, Canon (word t (j * h + 1) 12 i) := fun i => C.main _ _
  have hAm := hamt k tx htx inp hinp
  have haw : ∀ i, Canon (amountWord inp.coin.amount i) := amountWord_canon hAm.1 hAm.2
  have how := hown k tx htx inp hinp
  have hsa := hsalt k tx htx inp hinp
  have houter : PZ (PZ (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
      = PZ (PZ (amountWord inp.coin.amount) inp.coin.owner) inp.coin.salt := by
    rw [heq]; simp only [commit, hPZ']
  by_cases hin : PZ (word t (j * h) 0) (word t (j * h) 12)
      = PZ (amountWord inp.coin.amount) inp.coin.owner
  ·
    refine Or.inr (pair_collision hA hB haw how ?_ hin)
    rcases hne with h1 | h2 | h3
    · exact absurd hin (by rw [hPZ'] at h1; exact h1)
    · exact Or.inr h2
    · exact Or.inl h3
  ·
    exact Or.inl (pair_collision (fun i => pz_canon _ _ i) hS (fun i => pz_canon _ _ i) hsa
      (Or.inl hin) houter)

/-- An output commitment collision yields an outer or inner field collision. -/
theorem outCommitCollision_field_events {H : Prim} {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (hamt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs,
      0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
    (hown : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs, ∀ i, Canon (o.coin.owner i))
    (hsalt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs, ∀ i, Canon (o.coin.salt i))
    (hh : 2 ≤ h) (hTh : segs * h ≤ t.T)
    (hc : OutCommitCollision t P H h segs b) :
    ∃ (j : Nat) (k : Nat) (tx : Tx Sig) (o : Output),
      (j + 1) * h ≤ segs * h ∧ j * h + 1 < t.T ∧ b.txs[k]? = some tx ∧ o ∈ tx.outputs
      ∧ OuterOrInner (word t (j * h) 0) (word t (j * h) 12) (word t (j * h + 1) 12)
          (amountWord o.coin.amount) o.coin.owner o.coin.salt PZ := by
  obtain ⟨j, k, tx, o, hj, htx, ho, heq, hne⟩ := hc
  subst hPZ
  refine ⟨j, k, tx, o, hj, ?_, htx, ho, ?_⟩
  · have : j * h + h ≤ segs * h := by simpa [Nat.succ_mul] using hj
    omega
  have hPZ' : H.P = PZ := hP
  have hA : ∀ i, Canon (word t (j * h) 0 i) := fun i => C.main _ _
  have hB : ∀ i, Canon (word t (j * h) 12 i) := fun i => C.main _ _
  have hS : ∀ i, Canon (word t (j * h + 1) 12 i) := fun i => C.main _ _
  have hAm := hamt k tx htx o ho
  have haw : ∀ i, Canon (amountWord o.coin.amount i) := amountWord_canon hAm.1 hAm.2
  have how := hown k tx htx o ho
  have hsa := hsalt k tx htx o ho
  have houter : PZ (PZ (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
      = PZ (PZ (amountWord o.coin.amount) o.coin.owner) o.coin.salt := by
    rw [heq]; simp only [commit, hPZ']
  by_cases hinput : word t (j * h) 0 = amountWord o.coin.amount ∧ word t (j * h) 12 = o.coin.owner
  · obtain ⟨hA0, hB0⟩ := hinput
    have hSne : word t (j * h + 1) 12 ≠ o.coin.salt := by
      rcases hne with h1 | h2 | h3 | h4
      · exact absurd (by rw [hPZ', hA0, hB0]) h1
      · exact absurd hB0 h2
      · exact absurd hA0 h3
      · exact h4
    exact Or.inl (pair_collision (fun i => pz_canon _ _ i) hS (fun i => pz_canon _ _ i) hsa
      (Or.inr hSne) houter)
  · have hne' : word t (j * h) 0 ≠ amountWord o.coin.amount ∨ word t (j * h) 12 ≠ o.coin.owner := by
      by_contra hc2; push_neg at hc2; exact hinput ⟨hc2.1, hc2.2⟩
    by_cases hin : PZ (word t (j * h) 0) (word t (j * h) 12)
        = PZ (amountWord o.coin.amount) o.coin.owner
    · exact Or.inr (pair_collision hA hB haw how hne' hin)
    · exact Or.inl (pair_collision (fun i => pz_canon _ _ i) hS (fun i => pz_canon _ _ i) hsa
        (Or.inl hin) houter)


/-- No segment and wire input exhibit the two-level collision. -/
def NoCommitFieldCollision (t : Trace) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ¬ ∃ (j : Nat) (k : Nat) (tx : Tx Sig) (inp : Input Sig),
      (j + 1) * h ≤ segs * h ∧ j * h + 1 < t.T ∧ b.txs[k]? = some tx ∧ inp ∈ tx.inputs
      ∧ OuterOrInner (word t (j * h) 0) (word t (j * h) 12) (word t (j * h + 1) 12)
          (amountWord inp.coin.amount) inp.coin.owner inp.coin.salt PZ

/-- No segment and wire output exhibit the two-level collision. -/
def NoOutCommitFieldCollision (t : Trace) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ¬ ∃ (j : Nat) (k : Nat) (tx : Tx Sig) (o : Output),
      (j + 1) * h ≤ segs * h ∧ j * h + 1 < t.T ∧ b.txs[k]? = some tx ∧ o ∈ tx.outputs
      ∧ OuterOrInner (word t (j * h) 0) (word t (j * h) 12) (word t (j * h + 1) 12)
          (amountWord o.coin.amount) o.coin.owner o.coin.salt PZ

/-- No input commitment collision follows from excluding the field event. -/
theorem no_commit_collision_of_no_field_event {H : Prim} {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (hamt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs,
      0 ≤ inp.coin.amount ∧ inp.coin.amount ≤ 4294967295)
    (hown : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs, ∀ i, Canon (inp.coin.owner i))
    (hsalt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs, ∀ i, Canon (inp.coin.salt i))
    (hh : 2 ≤ h) (hTh : segs * h ≤ t.T)
    (hno : NoCommitFieldCollision t H h segs b) :
    ¬ CommitCollision t P H h segs b := fun hc =>
  hno (commitCollision_field_events C hPZ hP hamt hown hsalt hh hTh hc)

/-- No output commitment collision follows from excluding the field event. -/
theorem no_out_commit_collision_of_no_field_event {H : Prim} {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (hamt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs,
      0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
    (hown : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs, ∀ i, Canon (o.coin.owner i))
    (hsalt : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs, ∀ i, Canon (o.coin.salt i))
    (hh : 2 ≤ h) (hTh : segs * h ≤ t.T)
    (hno : NoOutCommitFieldCollision t H h segs b) :
    ¬ OutCommitCollision t P H h segs b := fun hc =>
  hno (outCommitCollision_field_events C hPZ hP hamt hown hsalt hh hTh hc)

/-- Input version of the exclusion, taking the coin-field facts from `WireRanges`. -/
theorem no_commit_collision_of_wire_ranges {H : Prim} {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P) (W : WireRanges b)
    (hh : 2 ≤ h) (hTh : segs * h ≤ t.T) (hno : NoCommitFieldCollision t H h segs b) :
    ¬ CommitCollision t P H h segs b :=
  no_commit_collision_of_no_field_event C hPZ hP W.in_amount W.in_owner W.in_salt hh hTh hno

/-- Output version of the exclusion, taking the coin-field facts from `WireRanges`. -/
theorem no_out_commit_collision_of_wire_ranges {H : Prim} {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P) (W : WireRanges b)
    (hh : 2 ≤ h) (hTh : segs * h ≤ t.T) (hno : NoOutCommitFieldCollision t H h segs b) :
    ¬ OutCommitCollision t P H h segs b :=
  no_out_commit_collision_of_no_field_event C hPZ hP W.out_amount W.out_owner W.out_salt hh hTh hno


end Specie.Machines.CommitConversion
