import Specie.Block.AggFullHistory

/-!
Near half of the join between an accepted aggregate and a native history, at the tip.
`TipMatch` is a supplied obligation: the aggregate's tip public inputs and the history's exit terms
denote the same height, identifier, state root, ring root and cumulative work.
From it, acceptance and a `Chained` native history, the module derives that the aggregate's own
public inputs describe that history's exit, using the exit header's committed state root.
It does not derive the match: acceptance alone implies no history. It identifies only the tip,
not intermediate nodes, bridge commitments or `payloadRoot`, and root equality is not state
equality. The identifier match is byte-level over `bytes32OfLimbs16` unless `IdLimbs16` also holds.
-/

set_option autoImplicit false

namespace Specie.Block.AggTipJoin

open Specie Specie.Protocol Specie.Block.BlockComposition Specie.Machines.BridgeModel
open Specie.Protocol.ChainHistory
open Specie.Poseidon2 Specie.Block.PowHeaderRel
open Specie.Machines.LockAuth (Word ZERO)
open Specie.Block.AggInterface Specie.Block.AggFullHistory

/-- The identification a caller supplies between the accepted tip values and a history's exit. -/
structure TipMatch (V : ProofSystem) (H : Prim) (tip : TipValues) (agg : V.Proof)
    (hdrN : Protocol.Header) (st₂ : State) (osN : List Nat) : Prop where
  height : (tip.height : Int) = hdrN.height
  id_latest : digestBytes32 (headerIdOf hdrN) = bytes32OfLimbs16 tip.id
  state_root : ∀ i : Fin 12, H.treeRoot st₂ i = (tip.stateRoot.getD i.val 0 : Int)
  q_latest : ∀ i : Fin 12, hdrN.ringRoot i = ((V.pisOf agg).qLatest.getD i.val 0 : Int)
  cum : tip.cumWork = osN

/-- The joined conclusion, stated over the aggregate's own public inputs. -/
def TipJoined (V : ProofSystem) (H : Prim) (agg : V.Proof)
    (hdrN : Protocol.Header) (st₂ : State) (osN : List Nat) : Prop :=
  ((V.pisOf agg).height : Int) = hdrN.height
  ∧ digestBytes32 (headerIdOf hdrN) = bytes32OfLimbs16 (V.pisOf agg).idLatest
  ∧ (∀ i : Fin 12, H.treeRoot st₂ i = ((V.pisOf agg).rLatest.getD i.val 0 : Int))
  ∧ (∀ i : Fin 12, hdrN.stateRoot i = ((V.pisOf agg).rLatest.getD i.val 0 : Int))
  ∧ (∀ i : Fin 12, hdrN.ringRoot i = ((V.pisOf agg).qLatest.getD i.val 0 : Int))
  ∧ (V.pisOf agg).cum = osN

/-- Acceptance, a matching native history and a tip match give the tip join. -/
theorem tip_joined_of_accepted {V : ProofSystem} {cfg : Config}
    {Q : Params} {H : Prim} {d : Nat}
    {SigVerify : Word → Word → Specie.Protocol.SigVerifyInst.SigWitness → Prop}
    {decode : Nat → List Word →
      Option (List (Int × Word) × List Nat ×
        List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {PoWValid : Protocol.Header → Prop}
    {ringRoot : RingModel.RingM → Word} {bridgeRoot : BridgeM → Word}
    {ReleaseAccepted : BridgeM → Release → Prop}
    {g : Protocol.Header} {st : State} {ring : RingModel.RingM} {br : BridgeM}
    {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : RingCoins} {is : List Nat}
    {hdrN : Protocol.Header} {st₂ : State} {ring₂ : RingModel.RingM} {br₂ : BridgeM}
    {sc₂ : Specie.Protocol.SupplyLedger.StateCoins} {coins₂ : RingCoins} {osN : List Nat}
    {bs : List (Protocol.Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)}
    {tip : TipValues} {agg : V.Proof}
    (hacc : Accepted V cfg tip agg)
    (M : TipMatch V H tip agg hdrN st₂ osN)
    (Hh : Chained d Q H SigVerify headerIdOf decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs)
    (hbs : bs ≠ []) :
    TipJoined V H agg hdrN st₂ osN := by
  obtain ⟨-, -, -, hpi, -⟩ := hacc
  obtain ⟨-, hr, -, hid, hcum, hht⟩ := hpi
  have hexit : hdrN.stateRoot = H.treeRoot st₂ := by
    rcases chained_exit_state_root Hh with h | h
    · exact absurd h hbs
    · exact h
  refine ⟨?_, ?_, ?_, ?_, M.q_latest, ?_⟩
  · rw [hht]; exact M.height
  · rw [hid]; exact M.id_latest
  · intro i; rw [hr]; exact M.state_root i
  · intro i; rw [hexit, hr]; exact M.state_root i
  · rw [hcum]; exact M.cum

end Specie.Block.AggTipJoin
