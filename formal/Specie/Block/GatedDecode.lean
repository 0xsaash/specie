import Specie.Block.DecodeGate
import Specie.Block.Recode

/-!
Moves a block history from a structural parse onto the production checked decoder.

decodeCheckedWire base equals base wherever the wire-word gate holds of what base returns.
So a ValidBlock over base becomes one over decodeCheckedWire base once the gate is shown for the
two word lists the block reads: its own body and its parent's.
Gate is the gate the checked decoder applies; GateAt states it for one word list. A Boolean
version, bodyGateB, covers bodies with only plain spends and no releases, which is the shape of
the concrete instances.
-/

set_option linter.unusedVariables false

namespace Specie.Block.GatedDecode

open Specie.Protocol Specie.Machines.LockAuth Specie.Block.DecodeGate Specie.Machines.DecodeRefinement
open scoped Classical

/-- The gate decodeCheckedWire applies to a parse. -/
def Gate {Sig : Type} (r : List (Int × Word) × List Nat × List (Tx Sig) × List Release) : Prop :=
  BodyGate r.2.1 r.2.2.1 r.2.2.2 ∧ WireWords r.1 r.2.2.1 r.2.2.2

/-- The gate holds of whatever base parses this word list to; vacuous if it does not parse. -/
def GateAt {Sig : Type}
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (rv : Nat) (words : List Word) : Prop :=
  ∀ r, base rv words = some r → Gate r

/-- Where the gate holds, the checked decoder returns exactly the base parse. -/
theorem checked_eq_base {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} (h : GateAt base rv words) :
    decodeCheckedWire base rv words = base rv words := by
  cases hb : base rv words with
  | none => unfold decodeCheckedWire; rw [hb]
  | some r =>
    obtain ⟨cb, mat, txs, rel⟩ := r
    have hg : BodyGate mat txs rel ∧ WireWords cb txs rel := h _ hb
    unfold decodeCheckedWire
    rw [hb]
    simp only [if_pos hg]

/-- A body with no matured slots, transactions or releases passes BodyGate. -/
theorem bodyGate_empty {Sig : Type} : BodyGate ([] : List Nat) ([] : List (Tx Sig)) ([] : List Release) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tx htx; simp at htx
  · intro s hs; simp at hs
  · intro r hr; simp at hr
  · simp

/-- The gate on a coinbase-only body is canonicity of the coinbase owners. -/
theorem gate_coinbase_only {Sig : Type} (cb : List (Int × Word))
    (h : ∀ p ∈ cb, Specie.Machines.SelCanon.CommitRows.WCanon p.2) :
    Gate ((cb, [], [], []) : List (Int × Word) × List Nat × List (Tx Sig) × List Release) := by
  refine ⟨bodyGate_empty, h, ?_, ?_⟩
  · intro tx htx; simp at htx
  · intro r hr; simp at hr


instance (w : Word) : Decidable (Specie.Machines.SelCanon.CommitRows.WCanon w) := by
  unfold Specie.Machines.SelCanon.CommitRows.WCanon; infer_instance

instance {Sig : Type} (txs : List (Tx Sig)) : Decidable (TxRanges txs) := by
  unfold TxRanges Specie.Machines.FieldCollision.Canon; infer_instance

/-- True for a plain spend, for which the lock, register and release gates are vacuous. -/
def spendB {Sig : Type} (tx : Tx Sig) : Bool := match tx.kind with | .spend => true | _ => false

/-- The four components decode returns for a body. -/
def projOf {Sig : Type} (b : Body Sig) : List (Int × Word) × List Nat × List (Tx Sig) × List Release :=
  (b.coinbase.map (fun c => (c.amount, c.owner)), b.matured.map (·.2), b.txs, b.releases)

/-- Boolean gate for bodies with no releases and only plain spends. -/
def bodyGateB {Sig : Type} (b : Body Sig) : Bool :=
  b.releases.isEmpty
  && b.matured.all (fun m => decide (m.2 < 1073741824))
  && b.coinbase.all (fun c => decide (Specie.Machines.SelCanon.CommitRows.WCanon c.owner))
  && b.txs.all (fun tx => decide (TxRanges [tx]) && spendB tx)
  && decide (b.txs.length < 2130706432)

/-- The Boolean body gate implies Gate of the body's projection. -/
theorem gate_of_bodyGateB {Sig : Type} {b : Body Sig} (h : bodyGateB b = true) : Gate (projOf b) := by
  unfold bodyGateB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hrel, hmat⟩, hcb⟩, htx⟩, hlen⟩ := h
  have hspend : ∀ tx ∈ b.txs, tx.kind = .spend := by
    intro tx htx'
    have := (htx tx htx').2
    unfold spendB at this
    cases hk : tx.kind <;> simp [hk] at this ⊢
  refine ⟨⟨?_, ?_, ?_, hlen, by simp [projOf,hrel]⟩, ?_, ?_, ?_⟩
  · exact fun tx htx' => (htx tx htx').1 tx (List.mem_singleton_self tx)
  · intro s hs
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hs
    exact hmat m hm
  · intro r hr
    simp [projOf, hrel] at hr
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    exact hcb c hc
  · intro tx htx'
    refine ⟨?_, ?_⟩
    · intro a o mc hk; rw [hspend tx htx'] at hk; cases hk
    · intro cid p hk; rw [hspend tx htx'] at hk; cases hk
  · intro r hr
    simp [projOf, hrel] at hr

/-- A successful checked decode is a successful base parse of the same result. -/
theorem base_of_checked {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {r : List (Int × Word) × List Nat × List (Tx Sig) × List Release}
    (h : decodeCheckedWire base rv words = some r) : base rv words = some r := by
  unfold decodeCheckedWire at h
  cases hb : base rv words with
  | none => rw [hb] at h; cases h
  | some r' =>
    obtain ⟨cb, mat, txs, rel⟩ := r'
    rw [hb] at h
    by_cases hg : BodyGate mat txs rel ∧ WireWords cb txs rel
    · dsimp only at h; rw [if_pos hg] at h; exact h
    · dsimp only at h; rw [if_neg hg] at h; cases h

end Specie.Block.GatedDecode

open Specie.Protocol Specie.Machines.LockAuth Specie.Block.DecodeGate Specie.Machines.DecodeRefinement
open Specie.Block.GatedDecode (GateAt checked_eq_base bodyGateB gate_of_bodyGateB)

/-- A valid block over the base parse is valid over the checked decoder, given the gates. -/
theorem Specie.Protocol.ValidBlock.toChecked {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word} {d : Nat}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId base PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (hb : GateAt base hdr.rulesVersion body.words)
    (hp : GateAt base ctx.parent.rulesVersion ctx.parentBody.words) :
    ValidBlock Q H SigVerify headerId (decodeCheckedWire base) PoWValid (Specie.RingModel.ringPopM d)
      (Specie.RingModel.ringStepM d) ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted
      ctx st hdr body st' ring' bridge' :=
  V.recode (checked_eq_base hb) (checked_eq_base hp)

/-- A valid block over a structural parse is valid over the checked decoder, given Boolean gates. -/
theorem Specie.Protocol.ValidBlock.toCheckedB {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word} {d : Nat}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId base PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (hb : bodyGateB body = true) (hp : bodyGateB ctx.parentBody = true) :
    ValidBlock Q H SigVerify headerId (decodeCheckedWire base) PoWValid (Specie.RingModel.ringPopM d)
      (Specie.RingModel.ringStepM d) ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted
      ctx st hdr body st' ring' bridge' := by
  refine Specie.Protocol.ValidBlock.toChecked V ?_ ?_
  · intro r hr
    have := V.parses
    rw [hr] at this
    cases this
    exact gate_of_bodyGateB hb
  · intro r hr
    have := V.parent_parses
    rw [hr] at this
    cases this
    exact gate_of_bodyGateB hp
