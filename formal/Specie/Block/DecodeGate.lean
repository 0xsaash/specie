import Specie.Machines.DecodeRefinement
import Specie.Machines.SelCanon
import Mathlib.Tactic

/-!
Wire-word gate of the block decoder, and `BodyCanon` derived from it.

`decodeCheckedBody` gates the transaction coins, the matured and release slots and the transaction
count. Production parsers reject more: every untrusted Word on the wire passes one canonical-limb
check (`tx_wire.rs` `Cur::word`; `IsCanonicalWord` in the C++ node). This file extends the gate
to the coinbase owners, lock opening, register parameters and release words, and derives
`BodyCanon` from it.
Only fields that arrive as wire words are gated; derived fields (mint commitment, register chain id,
release salt, coinbase salt) are covered by `ValidTx.lock_chain`, `ValidTx.register_chain`,
`Specie.Protocol.ValidBlock.cb_salt` and the deployed-primitive pins.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.DecodeGate

open Specie.Protocol Specie.Machines.LockAuth
open Specie.Machines.SelCanon.CommitRows (WCanon wcanon_PZ)
open Specie.Machines.DecodeRefinement
open scoped Classical

/-- The extra wire gate: canonical coinbase, lock, register and release words, capped release net. -/
def WireWords {Sig : Type} (cb : List (Int × Word)) (txs : List (Tx Sig)) (rel : List Release) : Prop :=
  (∀ p ∈ cb, WCanon p.2)
  ∧ (∀ tx ∈ txs,
      (∀ a o mc, tx.kind = .lock a o mc → WCanon o.chainId ∧ WCanon o.dest ∧ WCanon o.nonce)
      ∧ (∀ cid p, tx.kind = .register cid p →
          WCanon p.burnContract ∧ WCanon p.anchorGenesis ∧ WCanon p.recoveryRule ∧ WCanon p.releaseVkCommit
          ∧ Specie.Machines.FieldCollision.Canon (p.config 0) ∧ Specie.Machines.FieldCollision.Canon (p.config 1)))
  ∧ (∀ r ∈ rel, WCanon r.chain ∧ WCanon r.nf ∧ WCanon r.dest ∧ 0 ≤ r.net ∧ r.net ≤ 4294967295 - 2)

/-- The structural parse gated by the range gate (`BodyGate`) and by `WireWords`. -/
noncomputable def decodeCheckedWire {Sig : Type}
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (rv : Nat) (words : List Word) :
    Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release) :=
  match base rv words with
  | some (cb, mat, txs, rel) => if BodyGate mat txs rel ∧ WireWords cb txs rel then some (cb, mat, txs, rel) else none
  | none => none

/-- A successful `decodeCheckedWire` carries both gates. -/
theorem gates_of_decodeCheckedWire {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {txs : List (Tx Sig)} {rel : List Release}
    (h : decodeCheckedWire base rv words = some (cb, mat, txs, rel)) :
    BodyGate mat txs rel ∧ WireWords cb txs rel := by
  unfold decodeCheckedWire at h
  split at h
  · split at h
    · rename_i hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h1 h2 h3 h4
      exact hr
    · simp at h
  · simp at h

/-- A lock opening's `mintCommit` is a compression output, hence canonical. -/
theorem wcanon_mintCommit {Q : Params} {H : Prim} (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y) (o : MintOpening) :
    WCanon (mintCommit Q H o) := by
  unfold mintCommit; rw [hHP]; exact wcanon_PZ _ _

/-- A register chain id is a fold of compressions, hence canonical. -/
theorem wcanon_chainIdFold {Q : Params} {H : Prim} (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y) (p : RegParams) :
    WCanon (chainIdFold Q H p) := by
  unfold chainIdFold
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hHP]; exact wcanon_PZ _ _

/-- The coinbase conjunct of `BodyCanon`, derived from the wire gate and salt/amount facts. -/
theorem cbCanon_of_wire {Sig : Type} {Q : Params} {H : Prim} {height : Int} {b : Body Sig} {cb : List (Int × Word)}
    (hww : ∀ p ∈ cb, WCanon p.2)
    (hcb : cb = b.coinbase.map (fun c => (c.amount, c.owner)))
    (hCSc : ∀ (ht : Int) (k : Nat), ∃ a c, H.coinbaseSalt ht k = Specie.Poseidon2.PZ a c)
    (hamax : Q.A_MAX = 4294967295)
    (hcbA : ∀ c ∈ b.coinbase, 0 ≤ c.amount ∧ c.amount ≤ Q.A_MAX)
    (hcbS : ∀ k, ∀ c ∈ b.coinbase[k]?, c.salt = H.coinbaseSalt height k) :
    ∀ c ∈ b.coinbase, WCanon c.owner ∧ WCanon c.salt ∧ 0 ≤ c.amount ∧ c.amount ≤ 4294967295 := by
  intro c hc
  have hmem : (c.amount, c.owner) ∈ cb := by rw [hcb]; exact List.mem_map.2 ⟨c, hc, rfl⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hc
  obtain ⟨a, d, hs⟩ := hCSc height k
  have hsalt : c.salt = H.coinbaseSalt height k := hcbS k c (by rw [hk]; rfl)
  obtain ⟨h0, h1⟩ := hcbA c hc
  refine ⟨hww _ hmem, ?_, h0, by omega⟩
  rw [hsalt, hs]; exact wcanon_PZ _ _

/-- Every conjunct of `BodyCanon` except matured words follows from the decoder gates. -/
theorem bodyCanon_of_wire {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {height bf : Int} {st : State} {run : Nat → State} {b : Body Sig} {cb : List (Int × Word)} {mat : List Nat}
    (hgate : BodyGate mat b.txs b.releases ∧ WireWords cb b.txs b.releases)
    (hcb : cb = b.coinbase.map (fun c => (c.amount, c.owner)))
    (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hCSc : ∀ (ht : Int) (k : Nat), ∃ a c, H.coinbaseSalt ht k = Specie.Poseidon2.PZ a c)
    (hRSc : ∀ nf, WCanon (H.releaseSalt nf))
    (hamax : Q.A_MAX = 4294967295) (hfloor : Q.FLOOR = 21000)
    (hcbA : ∀ c ∈ b.coinbase, 0 ≤ c.amount ∧ c.amount ≤ Q.A_MAX)
    (hcbS : ∀ k, ∀ c ∈ b.coinbase[k]?, c.salt = H.coinbaseSalt height k)
    (hvt : ∀ k, ∀ tx ∈ b.txs[k]?, ValidTx Q H SigVerify height bf st (run k) tx)
    (hmat : ∀ m ∈ b.matured, WCanon m.1) :
    Specie.Machines.SelCanon.CommitRows.BodyCanon H b := by
  obtain ⟨⟨hrng, -, -, -⟩, hww, hwt, hwr⟩ := hgate
  refine ⟨?cb, ?tin, ?tout, ?tlock, ?treg, hmat, ?rel⟩
  · exact cbCanon_of_wire hww hcb hCSc hamax hcbA hcbS
  · intro tx htx i hi
    obtain ⟨⟨h0, h1⟩, ho, hs, -⟩ := (hrng tx htx).1 i hi
    exact ⟨ho, hs, h0, h1⟩
  · intro tx htx o ho
    obtain ⟨⟨h0, h1⟩, hw, hs, -⟩ := (hrng tx htx).2 o ho
    exact ⟨hw, hs, h0, h1⟩
  · intro tx htx a o mc hk
    obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.1 htx
    have V := hvt k tx (by rw [hk']; rfl)
    obtain ⟨-, hmc⟩ := V.lock_chain a o mc hk
    obtain ⟨hl1, hl2, -⟩ := V.lock_amount a o mc hk
    refine ⟨?_, ((hwt tx htx).1 a o mc hk).1, by omega, by omega⟩
    rw [hmc]; exact wcanon_mintCommit hHP o
  · intro tx htx cid p hk
    obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.1 htx
    have V := hvt k tx (by rw [hk']; rfl)
    rw [V.register_chain cid p hk]; exact wcanon_chainIdFold hHP p
  · intro r hr
    obtain ⟨-, hn, hd, h0, h1⟩ := hwr r hr
    exact ⟨hn, hd, hRSc r.nf, h0, by omega⟩

end Specie.Block.DecodeGate
