
import Specie.Protocol.SupplyLedger
import Specie.Block.BlockComposition

/-!
Connects the block supply equation to a `ValidBlock`.
`SupplyLedger` proves the accounting against the transitions but takes two amount correspondences
as premises: the matured credit equals the old ring slot's amount sum, and each step's ledger
amount agrees with the claimed one. This module discharges them. It builds the matured pairs from
the ring's recorded coins, proves the wire matured list is those pairs' commitments (order and
multiplicity kept by list equality), and derives the per-step preconditions from the block's rules.
It is separate because the construction needs the composition layer's ring ghost invariant,
a large import that `SupplyLedger` avoids. It also proves the supply invariant over a linked
history of valid blocks.
-/

namespace Specie.Protocol.SupplyBlock

open Specie Specie.Protocol Specie.Protocol.SupplyLedger
open Specie.Machines.LockAuth (Word ZERO)

variable {Sig : Type} (d : Nat)


/-- Zipping a list's two projections rebuilds the list. -/
theorem zip_proj {α β : Type} (l : List (α × β)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  rw [List.zip_map']
  simp

/-- Mapping a function over a zip's first components is the zip of the mapped first list. -/
theorem zip_map_fst {α β γ : Type} (f : α → γ) :
    ∀ (l₁ : List α) (l₂ : List β),
      (l₁.zip l₂).map (fun p => (f p.1, p.2)) = (l₁.map f).zip l₂
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by
    simp only [List.zip_cons_cons, List.map_cons]
    rw [zip_map_fst f l₁ l₂]


/-- The matured pairs for a block: the ring's recorded coins at the popped slot zipped with wire slots. -/
def mpsOf (coins : Specie.Block.BlockComposition.RingCoins) (slot : Nat) (matured : List (Word × Nat)) :
    List (Coin × Nat) :=
  Specie.Protocol.SupplyLedger.maturedPairs (coins slot) (matured.map Prod.snd)

/-- The ring's recorded list and the wire matured list have the same length. -/
theorem mpsOf_len {H : Prim} {coins : Specie.Block.BlockComposition.RingCoins} {slot : Nat}
    {matured : List (Word × Nat)}
    (heq : matured.map Prod.fst = (coins slot).map (commit H)) :
    (coins slot).length = matured.length := by
  have h := congrArg List.length heq
  simp only [List.length_map] at h
  exact h.symm

/-- The wire matured list is the list of the pairs' commitments. -/
theorem mpsOf_commits {H : Prim} {coins : Specie.Block.BlockComposition.RingCoins} {slot : Nat}
    {matured : List (Word × Nat)}
    (heq : matured.map Prod.fst = (coins slot).map (commit H)) :
    matured = (mpsOf coins slot matured).map (fun p => (commit H p.1, p.2)) := by
  unfold mpsOf Specie.Protocol.SupplyLedger.maturedPairs
  rw [zip_map_fst (commit H) (coins slot) (matured.map Prod.snd), ← heq, zip_proj]

/-- The matured credit equals the ring slot's amount sum. -/
theorem mpsOf_amounts {H : Prim} {coins : Specie.Block.BlockComposition.RingCoins} {slot : Nat}
    {matured : List (Word × Nat)}
    (heq : matured.map Prod.fst = (coins slot).map (commit H)) :
    ((mpsOf coins slot matured).map (fun p => p.1.amount)).sum
      = ((coins slot).map Coin.amount).sum := by
  refine Specie.Protocol.SupplyLedger.maturedPairs_amounts ?_
  rw [List.length_map]
  exact le_of_eq (mpsOf_len (H := H) heq)

/-- The pairs' slots are the wire slots, in order. -/
theorem mpsOf_slots {H : Prim} {coins : Specie.Block.BlockComposition.RingCoins} {slot : Nat}
    {matured : List (Word × Nat)}
    (heq : matured.map Prod.fst = (coins slot).map (commit H)) :
    (mpsOf coins slot matured).map Prod.snd = matured.map Prod.snd := by
  refine Specie.Protocol.SupplyLedger.maturedPairs_snd ?_
  rw [List.length_map]
  exact le_of_eq (mpsOf_len (H := H) heq).symm

/-- Every pair's coin is one the ring recorded, so its non-empty commitment transfers. -/
theorem mpsOf_mem {coins : Specie.Block.BlockComposition.RingCoins} {slot : Nat} {matured : List (Word × Nat)}
    {p : Coin × Nat} (hp : p ∈ mpsOf coins slot matured) : p.1 ∈ coins slot := by
  unfold mpsOf Specie.Protocol.SupplyLedger.maturedPairs at hp
  exact (List.of_mem_zip hp).1


/-- The state relation holds in front of every step, from the block's output rules. -/
theorem stateInv_run_of_validBlock {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {height bf : Int}
    {st : State} {body : Body Sig} {sc : StateCoins}
    (inv : Specie.Protocol.SupplyLedger.StateInv Q H sc st)
    (hvtx : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
      ValidTx Q H SigVerify height bf st (runState H st body.txs k) tx)
    (n : Nat) :
    Specie.Protocol.SupplyLedger.StateInv Q H (Specie.Protocol.SupplyLedger.runLedger sc body.txs n) (runState H st body.txs n) :=
  Specie.Protocol.SupplyLedger.stateInv_runLedger inv
    (fun k tx htx o ho => (hvtx k tx htx).outputs_nonzero o ho)
    (fun k tx htx o ho => (hvtx k tx htx).slots_in_range.2 o ho) n

/-- `TxStepOk` holds for every step of a valid block. -/
theorem txStepOk_of_validBlock {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {height bf : Int}
    {st : State} {body : Body Sig} {sc : StateCoins}
    (inv : Specie.Protocol.SupplyLedger.StateInv Q H sc st)
    (hvtx : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
      ValidTx Q H SigVerify height bf st (runState H st body.txs k) tx)
    (hnoreuse : (consumedSlots body).Nodup)
    (hinz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (hsa : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree H (Specie.Protocol.SupplyLedger.runLedger sc body.txs k) tx)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) :
    Specie.Protocol.SupplyLedger.TxStepOk Q sc body.txs k tx := by
  have V := hvtx k tx htx
  refine Specie.Protocol.SupplyLedger.txStepOk_of_rules
    (stateInv_run_of_validBlock inv hvtx k) (hsa k tx htx) ?_ (hinz k tx htx)
    (fun o ho => (V.outputs_empty o ho).2)
    V.inputs_distinct V.outputs_distinct V.slots_in_range.1 V.slots_in_range.2
  exact Specie.Protocol.SupplyLedger.inputs_exist_run hnoreuse htx V.inputs_exist (hinz k tx htx)
    (fun j _ t ht o ho => ((hvtx j t ht).outputs_empty o ho).1)


theorem matured_nodup (b : Body Sig) (hnd : (writtenSlots b).Nodup) :
    (b.matured.map Prod.snd).Nodup := by
  simp only [writtenSlots, List.append_assoc] at hnd
  exact hnd.of_append_right.of_append_left

theorem releases_nodup (b : Body Sig) (hnd : (writtenSlots b).Nodup) :
    (b.releases.map (·.slot)).Nodup := by
  simp only [writtenSlots, List.append_assoc] at hnd
  exact hnd.of_append_right.of_append_right


theorem block_supply_of_validBlock {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM}
    {st : State} {hdr : Header} {body : Body Sig} {st' : State}
    {ring' : Specie.RingModel.RingM} {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid
      (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d) ringRoot
      (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted
      ctx st hdr body st' ring' bridge')
    {sc : StateCoins} {coins : Specie.Block.BlockComposition.RingCoins}
    (inv : Specie.Protocol.SupplyLedger.StateInv Q H sc st)
    (rinv : Specie.Block.BlockComposition.RingInv H coins ctx.ring)
    (rsup : Specie.Protocol.SupplyLedger.RegSupport (2 ^ 30) ctx.bridge.reg)
    (hmaxcb : Q.MAXCB = 2)
    (hinz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (hrelnz : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (hsa : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree H (Specie.Protocol.SupplyLedger.runLedger sc body.txs k) tx) :
    Specie.Protocol.SupplyLedger.supplyTotal Q (Specie.RingModel.ringSlots d) (2 ^ 30)
        (Specie.Protocol.SupplyLedger.nextLedger H sc body
          (mpsOf coins (Specie.RingModel.slotOf d hdr.height) body.matured))
        (Specie.Block.BlockComposition.coinsNext d coins hdr.height body.coinbase) bridge'.reg
        = Specie.Protocol.SupplyLedger.supplyTotal Q (Specie.RingModel.ringSlots d) (2 ^ 30) sc coins ctx.bridge.reg
          + H.emission hdr.height
          - Specie.Protocol.SupplyLedger.blockBurned Q H hdr.baseFee body.txs body.releases
      ∧ Specie.Protocol.SupplyLedger.StateInv Q H
          (Specie.Protocol.SupplyLedger.nextLedger H sc body
            (mpsOf coins (Specie.RingModel.slotOf d hdr.height) body.matured)) st'
      ∧ Specie.Block.BlockComposition.RingInv H (Specie.Block.BlockComposition.coinsNext d coins hdr.height body.coinbase) ring'
      ∧ Specie.Protocol.SupplyLedger.RegSupport (2 ^ 30) bridge'.reg := by
  have heq : body.matured.map Prod.fst
      = (coins (Specie.RingModel.slotOf d hdr.height)).map (commit H) := by
    rw [V.matured_from_ring]
    exact (rinv.shape (Specie.RingModel.slotOf d hdr.height)).1
  set mps := mpsOf coins (Specie.RingModel.slotOf d hdr.height) body.matured with hmpsdef
  have hsteps : ∀ k : Nat, k < body.txs.length → ∀ tx ∈ body.txs[k]?,
      Specie.Protocol.SupplyLedger.TxStepOk Q sc body.txs k tx :=
    fun k _ tx htx => txStepOk_of_validBlock inv V.txs V.no_reuse hinz hsa k tx htx
  have hmslots : mps.map Prod.snd = body.matured.map Prod.snd := mpsOf_slots (H := H) heq
  have hmnd : (mps.map Prod.snd).Nodup := by
    rw [hmslots]; exact matured_nodup body V.no_double_write
  have hmcap : ∀ m ∈ mps, m.2 < Q.CAPACITY := by
    intro m hm
    have : m.2 ∈ body.matured.map Prod.snd := by
      rw [← hmslots]; exact List.mem_map_of_mem hm
    exact (V.inserts_empty m.2 (List.mem_append_left _ this)).1
  have hmemp : ∀ m ∈ mps, Specie.Protocol.SupplyLedger.runLedger sc body.txs body.txs.length m.2 = none := by
    intro m hm
    have hmem : m.2 ∈ body.matured.map Prod.snd := by
      rw [← hmslots]; exact List.mem_map_of_mem hm
    obtain ⟨_, hz, hnc⟩ := V.inserts_empty m.2 (List.mem_append_left _ hmem)
    refine Specie.Protocol.SupplyLedger.insert_none_runLedger (stateInv_run_of_validBlock inv V.txs _) hnc ?_ hz
    intro j t ht o ho
    obtain ⟨mm, hmm, hmm2⟩ := List.mem_map.mp hmem
    rw [← hmm2]
    exact Specie.Protocol.ExecLink.matured_not_output body V.no_double_write mm hmm j t ht o ho
  have hrnd : (body.releases.map (·.slot)).Nodup := releases_nodup body V.no_double_write
  have hrcap : ∀ r ∈ body.releases, r.slot < Q.CAPACITY := fun r hr =>
    (V.inserts_empty r.slot (List.mem_append_right _ (List.mem_map_of_mem hr))).1
  have hremp : ∀ r ∈ body.releases,
      (mps.foldl (fun s m => Specie.Protocol.SupplyLedger.writeL s m.2 m.1)
        (Specie.Protocol.SupplyLedger.runLedger sc body.txs body.txs.length)) r.slot = none := by
    intro r hr
    obtain ⟨_, hz, hnc⟩ :=
      V.inserts_empty r.slot (List.mem_append_right _ (List.mem_map_of_mem hr))
    refine Specie.Protocol.SupplyLedger.maturedFold_none mps r.slot ?_ ?_
    · intro m hm
      have hmem : m.2 ∈ body.matured.map Prod.snd := by
        rw [← hmslots]; exact List.mem_map_of_mem hm
      obtain ⟨mm, hmm, hmm2⟩ := List.mem_map.mp hmem
      rw [← hmm2]
      exact matured_not_release body V.no_double_write mm hmm r hr
    · refine Specie.Protocol.SupplyLedger.insert_none_runLedger (stateInv_run_of_validBlock inv V.txs _) hnc ?_ hz
      intro j t ht o ho
      exact Specie.Protocol.SupplyLedger.release_not_output body V.no_double_write r hr j t ht o ho
  have hring' : ring'
      = Specie.Block.BlockComposition.ringNext d ctx.ring hdr.height (body.coinbase.map (commit H)) := V.ring
  have hrinv' : Specie.Block.BlockComposition.RingInv H
      (Specie.Block.BlockComposition.coinsNext d coins hdr.height body.coinbase) ring' := by
    rw [hring']
    exact Specie.Block.BlockComposition.ringInv_next rinv d hdr.height body.coinbase
      (by rw [← hmaxcb]; exact V.cb_count.2) V.cb_leaves
  obtain ⟨hsup', hres⟩ := Specie.Protocol.SupplyLedger.bridgeStep_reserve rsup V.bridge
  refine ⟨?_, ?_, hrinv', hsup'⟩
  ·
    have hcoins : Specie.Block.BlockComposition.coinsNext d coins hdr.height body.coinbase
        = fun j => if j = Specie.RingModel.slotOf d hdr.height then body.coinbase else coins j := rfl
    rw [hcoins]
    exact Specie.Protocol.SupplyLedger.block_supply hsteps hmnd hmemp hmcap hrnd hremp hrcap
      (Specie.Protocol.SupplyLedger.ringSlot_lt_model d hdr.height)
      (mpsOf_amounts (H := H) heq) rsup V.bridge
      (fun tx htx => by
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp htx
        exact (V.txs k tx hk).conservation)
      (fun r hr => (V.release_amounts r hr).2.2.2.1) V.cb_emission
  ·
    rw [V.next_state]
    exact Specie.Protocol.SupplyLedger.stateInv_nextLedger inv
      (fun k tx htx o ho => (V.txs k tx htx).outputs_nonzero o ho)
      (fun k tx htx o ho => (V.txs k tx htx).slots_in_range.2 o ho)
      (mpsOf_commits (H := H) heq)
      (fun m hm => (rinv.shape (Specie.RingModel.slotOf d hdr.height)).2.2 m.1 (mpsOf_mem hm))
      hmcap hrelnz hrcap


theorem run_extend {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM}
    {st : State} {hdr : Header} {body : Body Sig} {st' : State}
    {ring' : Specie.RingModel.RingM} {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid
      (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d) ringRoot
      (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted
      ctx st hdr body st' ring' bridge')
    {sc : StateCoins} {coins : Specie.Block.BlockComposition.RingCoins}
    (inv : Specie.Protocol.SupplyLedger.StateInv Q H sc st)
    (rinv : Specie.Block.BlockComposition.RingInv H coins ctx.ring)
    (rsup : Specie.Protocol.SupplyLedger.RegSupport (2 ^ 30) ctx.bridge.reg)
    (hmaxcb : Q.MAXCB = 2)
    (hinz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (hrelnz : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (hsa : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree H (Specie.Protocol.SupplyLedger.runLedger sc body.txs k) tx)
    {sc₂ : Specie.Protocol.SupplyLedger.StateCoins} {coins₂ : Nat → List Coin}
    {r₂ : Specie.Machines.BridgeModel.RegistryM} {net : Int}
    (R : Specie.Protocol.SupplyLedger.Run Q (Specie.RingModel.ringSlots d) (2 ^ 30)
      (Specie.Protocol.SupplyLedger.nextLedger H sc body
        (mpsOf coins (Specie.RingModel.slotOf d hdr.height) body.matured))
      (Specie.Block.BlockComposition.coinsNext d coins hdr.height body.coinbase) bridge'.reg
      sc₂ coins₂ r₂ net) :
    Specie.Protocol.SupplyLedger.Run Q (Specie.RingModel.ringSlots d) (2 ^ 30) sc coins ctx.bridge.reg sc₂ coins₂ r₂
      ((H.emission hdr.height
          - Specie.Protocol.SupplyLedger.blockBurned Q H hdr.baseFee body.txs body.releases) + net) := by
  have hw := (block_supply_of_validBlock d V inv rinv rsup hmaxcb hinz hrelnz hsa).1
  refine Specie.Protocol.SupplyLedger.Run.cons ?_ R
  unfold Specie.Protocol.SupplyLedger.BlockDelta
  linarith [hw]

/-- The invariants the next block needs follow from the same wrapper application. -/
theorem run_extend_invariants {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM}
    {st : State} {hdr : Header} {body : Body Sig} {st' : State}
    {ring' : Specie.RingModel.RingM} {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid
      (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d) ringRoot
      (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted
      ctx st hdr body st' ring' bridge')
    {sc : StateCoins} {coins : Specie.Block.BlockComposition.RingCoins}
    (inv : Specie.Protocol.SupplyLedger.StateInv Q H sc st)
    (rinv : Specie.Block.BlockComposition.RingInv H coins ctx.ring)
    (rsup : Specie.Protocol.SupplyLedger.RegSupport (2 ^ 30) ctx.bridge.reg)
    (hmaxcb : Q.MAXCB = 2)
    (hinz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (hrelnz : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (hsa : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree H (Specie.Protocol.SupplyLedger.runLedger sc body.txs k) tx) :
    Specie.Protocol.SupplyLedger.StateInv Q H
        (Specie.Protocol.SupplyLedger.nextLedger H sc body
          (mpsOf coins (Specie.RingModel.slotOf d hdr.height) body.matured)) st'
      ∧ Specie.Block.BlockComposition.RingInv H (Specie.Block.BlockComposition.coinsNext d coins hdr.height body.coinbase) ring'
      ∧ Specie.Protocol.SupplyLedger.RegSupport (2 ^ 30) bridge'.reg :=
  (block_supply_of_validBlock d V inv rinv rsup hmaxcb hinz hrelnz hsa).2


/-- The recorded history's net: one emission minus burned per block. -/
def netOf (Q : Params) (H : Prim) (bs : List (Int × Int × Body Sig)) : Int :=
  (bs.map (fun b => H.emission b.1
    - Specie.Protocol.SupplyLedger.blockBurned Q H b.2.1 b.2.2.txs b.2.2.releases)).sum

/-- A linked sequence of model-valid blocks, threading states, ring, bridge and ghost carriers. -/
inductive ValidHistory (d : Nat) (Q : Params) (H : Prim)
    (SigVerify : Word → Word → Sig → Prop) (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop)
    (ringRoot : Specie.RingModel.RingM → Word)
    (bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop) :
    State → Specie.RingModel.RingM → Specie.Machines.BridgeModel.BridgeM →
      Specie.Protocol.SupplyLedger.StateCoins → Specie.Block.BlockComposition.RingCoins →
    State → Specie.RingModel.RingM → Specie.Machines.BridgeModel.BridgeM →
      Specie.Protocol.SupplyLedger.StateCoins → Specie.Block.BlockComposition.RingCoins →
    List (Int × Int × Body Sig) → Prop
  | nil (st : State) (ring : Specie.RingModel.RingM) (br : Specie.Machines.BridgeModel.BridgeM)
      (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins) :
      ValidHistory d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
        st ring br sc coins st ring br sc coins []
  | step {st : State} {ring : Specie.RingModel.RingM} {br : Specie.Machines.BridgeModel.BridgeM}
      {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : Specie.Block.BlockComposition.RingCoins}
      {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM}
      {hdr : Header} {body : Body Sig} {st' : State}
      {ring' : Specie.RingModel.RingM} {bridge' : Specie.Machines.BridgeModel.BridgeM}
      {st₂ : State} {ring₂ : Specie.RingModel.RingM} {br₂ : Specie.Machines.BridgeModel.BridgeM}
      {sc₂ : Specie.Protocol.SupplyLedger.StateCoins} {coins₂ : Specie.Block.BlockComposition.RingCoins}
      {bs : List (Int × Int × Body Sig)}
      (hring : ctx.ring = ring) (hbr : ctx.bridge = br)
      (V : ValidBlock Q H SigVerify headerId decode PoWValid
        (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d) ringRoot
        (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted
        ctx st hdr body st' ring' bridge')
      (hmaxcb : Q.MAXCB = 2)
      (hinz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
      (hrelnz : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
      (hsa : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
        Specie.Protocol.SupplyLedger.SpendsAgree H (Specie.Protocol.SupplyLedger.runLedger sc body.txs k) tx)
      (tail : ValidHistory d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
        st' ring' bridge'
        (Specie.Protocol.SupplyLedger.nextLedger H sc body
          (mpsOf coins (Specie.RingModel.slotOf d hdr.height) body.matured))
        (Specie.Block.BlockComposition.coinsNext d coins hdr.height body.coinbase)
        st₂ ring₂ br₂ sc₂ coins₂ bs) :
      ValidHistory d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
        st ring br sc coins st₂ ring₂ br₂ sc₂ coins₂ ((hdr.height, hdr.baseFee, body) :: bs)

/-- Over a linked valid history the supply total moves by the sum of emission minus burned. -/
theorem validHistory_supply {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {st ring br sc coins st₂ ring₂ br₂ sc₂ coins₂ bs}
    (Hh : ValidHistory d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      st ring br sc coins st₂ ring₂ br₂ sc₂ coins₂ bs)
    (inv : Specie.Protocol.SupplyLedger.StateInv Q H sc st)
    (rinv : Specie.Block.BlockComposition.RingInv H coins ring)
    (rsup : Specie.Protocol.SupplyLedger.RegSupport (2 ^ 30) br.reg) :
    Specie.Protocol.SupplyLedger.supplyTotal Q (Specie.RingModel.ringSlots d) (2 ^ 30) sc₂ coins₂ br₂.reg
      = Specie.Protocol.SupplyLedger.supplyTotal Q (Specie.RingModel.ringSlots d) (2 ^ 30) sc coins br.reg + netOf Q H bs := by
  induction Hh with
  | nil => simp [netOf]
  | step hring hbr V hmaxcb hinz hrelnz hsa tail ih =>
    subst hring; subst hbr
    obtain ⟨hdelta, hinv', hrinv', hsup'⟩ :=
      block_supply_of_validBlock d V inv rinv rsup hmaxcb hinz hrelnz hsa
    have hrest := ih hinv' hrinv' hsup'
    rw [hrest, hdelta]
    simp only [netOf, List.map_cons, List.sum_cons]
    ring

/-- From genesis, the supply total equals the sum of emission minus burned over recorded blocks. -/
theorem validHistory_from_genesis {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {coins : Specie.Block.BlockComposition.RingCoins} {st₂ ring₂ br₂ sc₂ coins₂ bs}
    (hring0 : ∀ k, coins k = [])
    (Hh : ValidHistory d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      Specie.Protocol.SupplyLedger.emptyState Specie.Block.BlockComposition.genesisRing Specie.Machines.BridgeModel.genesisBridge
      Specie.Protocol.SupplyLedger.genesisLedger coins st₂ ring₂ br₂ sc₂ coins₂ bs)
    (rinv : Specie.Block.BlockComposition.RingInv H coins Specie.Block.BlockComposition.genesisRing) :
    Specie.Protocol.SupplyLedger.supplyTotal Q (Specie.RingModel.ringSlots d) (2 ^ 30) sc₂ coins₂ br₂.reg = netOf Q H bs := by
  rw [validHistory_supply d Hh (Specie.Protocol.SupplyLedger.stateInv_genesis Q H) rinv
      (Specie.Protocol.SupplyLedger.regSupport_genesis (by norm_num)),
    Specie.Protocol.SupplyLedger.supplyTotal_genesis Q (Specie.RingModel.ringSlots d) (2 ^ 30) hring0]
  ring

end Specie.Protocol.SupplyBlock
