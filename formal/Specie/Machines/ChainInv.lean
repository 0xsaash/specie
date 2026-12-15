import Specie.Machines.ChainHistory
import Specie.Machines.SelCanon
import Specie.Block.DecodeGate
import Specie.Machines.MaturedRest
import Specie.Machines.MaturedKnown
import Mathlib.Tactic

/-!
Chain invariants: three facts that hold at every state a valid block history passes through.

The state is canonical (every slot holds a field-element word), the ring satisfies `RingInv`
(slot k holds exactly the commitments of `coins k`, at most two, none the empty sentinel), and
every coin the ring holds is canonical (canonical owner and salt, amount in 32 bits). They are
proved together by one induction over `Chained`, because the state step reads the ring and the
ring step reads the decoder gate. Inputs are pins about the deployed primitive and decoder,
none about a particular block: `H.P` is the width-24 compression, the coinbase salt is a
compression output, `A_MAX = 2^32 - 1`, and the model's `decode` is the checked production decoder.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.ChainInv

variable (d : Nat)

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.SelCanon.CommitRows Specie.Machines.SelCanon.RailLanes Specie.Block.BlockComposition
open Specie.Protocol.ChainHistory
open Specie.Block.DecodeGate (cbCanon_of_wire gates_of_decodeCheckedWire decodeCheckedWire)

/-- Every coin held in the ring's history is canonical. -/
def CoinsCanon (coins : RingCoins) : Prop := ∀ k, ∀ c ∈ coins k, Specie.Machines.MaturedRest.CanonCoin c

/-- The invariant of every state in a valid history: canonical state, ring invariant, canonical coins. -/
structure HistInv (H : Prim) (st : State) (ring : Specie.RingModel.RingM) (coins : RingCoins) : Prop where
  sc : SCan st
  ri : RingInv H coins ring
  cc : CoinsCanon coins

theorem scan_foldl_write {α : Type} (key : α → Nat) (val : α → Word) (l : List α) :
    ∀ s : State, SCan s → (∀ x ∈ l, WCanon (val x)) →
      SCan (l.foldl (fun s x => s.write (key x) (val x)) s) := by
  induction l with
  | nil => intro s hs _; exact hs
  | cons x t ih =>
    intro s hs hl
    simp only [List.foldl_cons]
    exact ih _ (scan_write hs (hl x (List.mem_cons_self)) _) (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem scan_foldl_clear {α : Type} (key : α → Nat) (l : List α) :
    ∀ s : State, SCan s → SCan (l.foldl (fun s x => s.clear (key x)) s) := by
  induction l with
  | nil => intro s hs; exact hs
  | cons x t ih =>
    intro s hs
    simp only [List.foldl_cons]
    exact ih _ (scan_clear hs _)

theorem scan_applyTx {Sig : Type} {H : Prim} (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    {s : State} (hs : SCan s) (tx : Tx Sig) : SCan (applyTx H s tx) := by
  unfold applyTx
  exact scan_foldl_write (fun o : Output => o.slot) (fun o : Output => commit H o.coin) tx.outputs _
    (scan_foldl_clear (fun i : Input Sig => i.slot) tx.inputs s hs) (fun o _ => commit_canon hHP o.coin)

theorem scan_runState {Sig : Type} {H : Prim} (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    {st : State} (hs : SCan st) (txs : List (Tx Sig)) : ∀ k, SCan (runState H st txs k) := by
  intro k
  induction k with
  | zero => exact hs
  | succ k ih =>
    unfold runState
    cases h : txs[k]? with
    | none => exact ih
    | some tx => exact scan_applyTx hHP ih tx

/-- One valid block preserves the history invariant. -/
theorem histInv_step {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM} {ring : Specie.RingModel.RingM} {coins : RingCoins}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (hring : ctx.ring = ring) (hmaxcb : Q.MAXCB = 2)
    (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hCSc : ∀ (ht : Int) (k : Nat), ∃ a c, H.coinbaseSalt ht k = Specie.Poseidon2.PZ a c)
    (hamax : Q.A_MAX = 4294967295)
    (hdecode : ∃ base, ∀ rv words, decode rv words = decodeCheckedWire base rv words)
    (I : HistInv H st ring coins) :
    HistInv H st' ring' (coinsNext d coins hdr.height body.coinbase) := by
  obtain ⟨base, hbase⟩ := hdecode
  have hg := gates_of_decodeCheckedWire (base := base) (by rw [← hbase]; exact V.parses)
  have hcb := cbCanon_of_wire (Q := Q) (H := H) (height := hdr.height) (b := body) hg.2.1 rfl hCSc hamax
    V.cb_amounts V.cb_salt
  have hmat : ∀ m ∈ body.matured, WCanon m.1 := by
    intro m hm
    have h1 : m.1 ∈ body.matured.map (·.1) := List.mem_map.2 ⟨m, hm, rfl⟩
    rw [V.matured_from_ring, hring] at h1
    unfold Specie.RingModel.ringPopM at h1
    obtain ⟨e, -, -⟩ := I.ri.shape (Specie.RingModel.slotOf d hdr.height)
    rw [e, List.mem_map] at h1
    obtain ⟨c, -, hcm⟩ := h1
    rw [← hcm]; exact commit_canon hHP c
  refine ⟨?_, ?_, ?_⟩
  ·
    rw [V.next_state]
    exact scan_foldl_write (fun r : Release => r.slot) (fun r : Release => commit H (releaseCoin H r)) body.releases _
      (scan_foldl_write (fun m : Word × Nat => m.2) (fun m : Word × Nat => m.1) body.matured _
        (scan_runState hHP I.sc body.txs _) hmat)
      (fun r _ => commit_canon hHP _)
  ·
    have hr : ring' = ringNext d ring hdr.height (body.coinbase.map (commit H)) := by
      have := V.ring
      unfold Specie.RingModel.ringStepM at this
      rw [hring] at this
      exact this
    rw [hr]
    exact ringInv_next I.ri d hdr.height body.coinbase (by have := V.cb_count.2; omega) V.cb_leaves
  ·
    intro k c hc
    unfold coinsNext at hc
    split_ifs at hc
    · exact hcb c hc
    · exact I.cc k c hc

/-- The invariant holds at every state of a valid history that starts from an invariant state. -/
theorem histInv_of_chained {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hCSc : ∀ (ht : Int) (k : Nat), ∃ a c, H.coinbaseSalt ht k = Specie.Poseidon2.PZ a c)
    (hamax : Q.A_MAX = 4294967295)
    (hdecode : ∃ base, ∀ rv words, decode rv words = decodeCheckedWire base rv words)
    {h0 : Header} {st0 : State} {ring0 : Specie.RingModel.RingM} {br0 : Specie.Machines.BridgeModel.BridgeM}
    {sc0 : Specie.Protocol.SupplyLedger.StateCoins} {coins0 : RingCoins} {g0 : List Nat}
    {hN : Header} {stN : State} {ringN : Specie.RingModel.RingM} {brN : Specie.Machines.BridgeModel.BridgeM}
    {scN : Specie.Protocol.SupplyLedger.StateCoins} {coinsN : RingCoins} {gN : List Nat}
    {bs : List (Header × Body Sig × Nat)}
    (ch : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      h0 st0 ring0 br0 sc0 coins0 g0 hN stN ringN brN scN coinsN gN bs)
    (I0 : HistInv H st0 ring0 coins0) : HistInv H stN ringN coinsN := by
  induction ch with
  | nil => exact I0
  | step hpar hring hbr V hmaxcb hinz hrelnz hsa W tail ih =>
    exact ih (histInv_step d V hring hmaxcb hHP hCSc hamax hdecode I0)

/-- The empty ring and all-empty state satisfy the invariant. -/
theorem histInv_genesis (H : Prim) : HistInv H (fun _ => ZERO) genesisRing genesisCoins :=
  ⟨fun _ => wcanon_ZERO, ringInv_genesis H, fun k c hc => by simp [genesisCoins] at hc⟩

/-- At any state of a valid history, every ring entry is a known commitment. -/
theorem hring_known_of_histInv {H : Prim} {st : State} {ring : Specie.RingModel.RingM} {coins : RingCoins}
    (I : HistInv H st ring coins) : Specie.Machines.MaturedKnown.RingKnown H (Specie.RingModel.ringPopM d) ring :=
  Specie.Machines.MaturedKnown.ring_known_of_inv I.ri d

/-- Matured commitments popped from the ring have canonical preimages and are canonical words. -/
theorem matured_canon_of_histInv {Sig : Type} {H : Prim} {st : State} {ring : Specie.RingModel.RingM}
    {coins : RingCoins} (I : HistInv H st ring coins) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    {b : Body Sig} {ht : Int} (hpop : b.matured.map (·.1) = Specie.RingModel.ringPopM d ring ht) :
    (∀ m ∈ b.matured, ∃ c, Specie.Machines.MaturedRest.CanonCoin c ∧ commit H c = m.1)
      ∧ (∀ m ∈ b.matured, WCanon m.1) := by
  have hM : ∀ m ∈ b.matured, ∃ c, Specie.Machines.MaturedRest.CanonCoin c ∧ commit H c = m.1 := by
    intro m hm
    have h1 : m.1 ∈ b.matured.map (·.1) := List.mem_map.2 ⟨m, hm, rfl⟩
    rw [hpop] at h1
    unfold Specie.RingModel.ringPopM at h1
    obtain ⟨e, -, -⟩ := I.ri.shape (Specie.RingModel.slotOf d ht)
    rw [e, List.mem_map] at h1
    obtain ⟨c, hc, hcm⟩ := h1
    exact ⟨c, I.cc _ c hc, hcm⟩
  exact ⟨hM, fun m hm => by obtain ⟨c, -, hc⟩ := hM m hm; rw [← hc]; exact commit_canon hHP c⟩

end Specie.Machines.ChainInv
