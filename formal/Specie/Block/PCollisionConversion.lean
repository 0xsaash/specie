import Specie.Machines.CommitConversion
import Specie.Block.BlockComposition
import Mathlib.Tactic

/-!
Converts PCollision and MintCollision into field-level compression collisions.
PCollision H x y x' y' (equal H.P outputs on distinct inputs) is the shared primitive of the
bridge / mint / registry cluster and has the shape of FieldCollision.pair_collision. This file
converts it once and then converts MintCollision, whose three levels are those of mintCommit.
MintOpening.canonical bounds only the opening's scalar, not its chainId, dest and nonce words.
Those three words need a decoder-range obligation (MintRanges), which production meets because
the lock wire reads each through the canonical-checked word decoder. The second opening at the
consumers is the mint component's credited opening, whose canonicality comes from the
component's canonical public inputs (openingCanon_of_mintCanon).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.PCollisionConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol

variable {H : Prim} {Sig : Type}

/-- A PCollision of canonical words is a compression collision at those words. -/
theorem pCollision_field_event {x y x' y' : Word} (hP : H.P = PZ)
    (hx : ∀ i, Canon (x i)) (hy : ∀ i, Canon (y i))
    (hx' : ∀ i, Canon (x' i)) (hy' : ∀ i, Canon (y' i))
    (hc : Specie.Block.BlockComposition.PCollision H x y x' y') : CompressionCollisionAt x y x' y' :=
  pair_collision hx hy hx' hy' hc.2 (by rw [← hP]; exact hc.1)

/-- tokenStruct is canonical given the opening's scalar bound and the DOM_BRIDGE_MINT pin. -/
theorem tokenStruct_canon {Q : Params} (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    {tid : Int} (h0 : 0 ≤ tid) (h1 : tid < 2130706433) :
    ∀ i, Canon (tokenStruct Q tid i) := by
  intro i
  simp only [tokenStruct, w]
  split
  · rw [hmint]; exact ⟨by norm_num, by norm_num⟩
  · split
    · exact ⟨h0, h1⟩
    · exact ⟨by norm_num, by norm_num⟩

/-- A lock transaction's opening carries three canonical words: chainId, dest, nonce. -/
structure MintRanges (b : Body Sig) : Prop where
  chain : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
    ∀ a o mc, tx.kind = .lock a o mc → ∀ i, Canon (o.chainId i)
  dest : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
    ∀ a o mc, tx.kind = .lock a o mc → ∀ i, Canon (o.dest i)
  nonce : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
    ∀ a o mc, tx.kind = .lock a o mc → ∀ i, Canon (o.nonce i)

/-- The canonicality an opening's three mintCommit levels need, bundled. -/
structure OpeningCanon (Q : Params) (H : Prim) (o : MintOpening) : Prop where
  scalar : 0 ≤ o.mintSelector ∧ o.mintSelector < 2130706433
  chain : ∀ i, Canon (o.chainId i)
  dest : ∀ i, Canon (o.dest i)
  nonce : ∀ i, Canon (o.nonce i)

/-- Each level of a MintCollision yields a field compression collision. -/
theorem mintCollision_field_events {Q : Params} {o o' : MintOpening} (hP : H.P = PZ)
    (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (K : OpeningCanon Q H o) (K' : OpeningCanon Q H o')
    (hc : Specie.Block.BlockComposition.MintCollision Q H o o') :
    CompressionCollisionAt (H.P (tokenWord Q H o.chainId o.mintSelector) o.dest) o.nonce
        (H.P (tokenWord Q H o'.chainId o'.mintSelector) o'.dest) o'.nonce
      ∨ CompressionCollisionAt (tokenWord Q H o.chainId o.mintSelector) o.dest
          (tokenWord Q H o'.chainId o'.mintSelector) o'.dest
      ∨ CompressionCollisionAt (tokenStruct Q o.mintSelector) o.chainId
          (tokenStruct Q o'.mintSelector) o'.chainId := by
  have hout : ∀ x y : Word, ∀ i, Canon (H.P x y i) := by
    intro x y i; rw [hP]; exact pz_canon _ _ i
  rcases hc with h1 | h2 | h3
  · exact Or.inl (pCollision_field_event hP (hout _ _) K.nonce (hout _ _) K'.nonce h1)
  · exact Or.inr (Or.inl (pCollision_field_event hP
      (by intro i; simp only [tokenWord]; exact hout _ _ i) K.dest
      (by intro i; simp only [tokenWord]; exact hout _ _ i) K'.dest h2))
  · exact Or.inr (Or.inr (pCollision_field_event hP
      (tokenStruct_canon hmint K.scalar.1 K.scalar.2) K.chain
      (tokenStruct_canon hmint K'.scalar.1 K'.scalar.2) K'.chain h3))

/-- Per-opening canonicality from the decoder obligation and the native lock rule. -/
theorem openingCanon_of_mintRanges {Q : Params} {b : Body Sig} (R : MintRanges b)
    {k : Nat} {tx : Tx Sig} (htx : b.txs[k]? = some tx) {a : Int} {o : MintOpening} {mc : Word}
    (hkind : tx.kind = .lock a o mc) (hsc : o.canonical) : OpeningCanon Q H o :=
  ⟨hsc, R.chain k tx htx a o mc hkind, R.dest k tx htx a o mc hkind, R.nonce k tx htx a o mc hkind⟩


/-- The credited opening is canonical given the mint component's canonical public inputs. -/
theorem openingCanon_of_mintCanon {Q : Params} {m : Trace} (C : Specie.Machines.LiftCore.CanonCells m) :
    OpeningCanon Q H (Specie.Machines.BridgeLockAgg.creditedOpening m) :=
  ⟨C.pub 12, fun i => C.pub _, fun i => C.pub _, fun i => C.pub _⟩

end Specie.Block.PCollisionConversion

