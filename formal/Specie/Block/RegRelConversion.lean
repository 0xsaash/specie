import Specie.Machines.CommitConversion
import Specie.Machines.StateSeq
import Specie.Machines.DigestStructural
import Mathlib.Tactic

/-!
Field-event conversion of two single-level digest collision alternatives.
`RegRightCollision`: a register transaction's chain id appears as both operands of one compression.
The chain id is not on the wire; it is derived by folding the registration parameters, so the
supplier is a decoder-construction obligation (`RegChainDerived`).
`RelPairCollision`: one compression against a release's (commitment, nullifier) pair. The release
nullifier word is canonical-checked on the wire; `RelRanges` states that canonicity.
Each alternative is converted into a compression collision at specific trace cells.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.RegRelConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol

variable {t : Trace} {P : Word → Word → Word} {H : Prim} {Sig : Type}


/-- The chain-id fold ends in a compression, so every limb is canonical. -/
theorem chainIdFold_canon {Q : Params} (hP : H.P = PZ) (p : RegParams) :
    ∀ i, Canon (chainIdFold Q H p i) := by
  intro i
  simp only [chainIdFold, List.foldl_cons, List.foldl_nil, hP]
  exact pz_canon _ _ i

/-- Every register transaction's chain id is the fold of its own parameters. -/
def RegChainDerived (Q : Params) (H : Prim) (b : Body Sig) : Prop :=
  ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
    ∀ cid p, tx.kind = .register cid p → cid = chainIdFold Q H p

/-- A right-operand register collision yields a compression collision on the chain id. -/
theorem regRightCollision_field_events {Q : Params} {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (R : RegChainDerived Q H b) (hc : Specie.Machines.DigestStructural.RegRightCollision t P H h segs b) :
    ∃ (js k : Nat) (tx : Tx Sig) (cid : Word) (p : RegParams),
      (js + 1) * h ≤ segs * h ∧ b.txs[k]? = some tx ∧ tx.kind = .register cid p
      ∧ CompressionCollisionAt (word t (js * h) 0) (word t (js * h) 12) cid cid := by
  obtain ⟨js, k, tx, cid, p, hjs, htx, hkind, heq, hne⟩ := hc
  subst hPZ
  have hPZ' : H.P = PZ := hP
  refine ⟨js, k, tx, cid, p, hjs, htx, hkind, ?_⟩
  have hcid : ∀ i, Canon (cid i) := by
    rw [R k tx htx cid p hkind]; exact chainIdFold_canon hPZ' p
  exact pair_collision (fun i => C.main _ _) (fun i => C.main _ _) hcid hcid hne
    (by rw [heq, hPZ'])


/-- Every release's nullifier word in the body is canonical. -/
def RelRanges (b : Body Sig) : Prop := ∀ r ∈ b.releases, ∀ i, Canon (r.nf i)

/-- A release pair collision yields a compression collision at trace cells. -/
theorem relPairCollision_field_events {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (R : RelRanges b) (hc : Specie.Machines.StateSeq.RelPairCollision t P H h segs b) :
    ∃ j : Nat, ∃ r ∈ b.releases, (j + 1) * h ≤ segs * h
      ∧ CompressionCollisionAt
          (PZ (PZ (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12))
          (word t (j * h + 1) 2216)
          (commit H (releaseCoin H r)) r.nf := by
  obtain ⟨j, r, hr, hjs, heq, hne⟩ := hc
  subst hPZ
  have hPZ' : H.P = PZ := hP
  refine ⟨j, r, hr, hjs, ?_⟩
  have hcm : ∀ i, Canon (commit H (releaseCoin H r) i) := by
    intro i; simp only [commit, hPZ']; exact pz_canon _ _ i
  exact pair_collision (fun i => pz_canon _ _ i) (fun i => C.main _ _) hcm (R r hr) hne
    (by rw [heq, hPZ'])

end Specie.Block.RegRelConversion
