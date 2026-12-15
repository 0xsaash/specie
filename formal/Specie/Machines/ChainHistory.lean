import Specie.Machines.SupplyBlock
import Specie.Machines.WorkHistory

/-!
Consecutive model-valid blocks from genesis, with supply and cumulative work over the same headers.

`Chained` is a history that keeps each block's header, links each context parent to the preceding
header, and threads the work accumulator's groups from a zero entering representation. The supply
and cumulative-work theorems derived from it are about the same blocks.
The history starts at a supplied genesis header with height 0. That header is not identified
with the deployed genesis: only its height is constrained.
This establishes model continuity only. It does not show that an accepted recursive proof
supplies such a history; the deployed verifier's binding of the inner proof's cumulative work
is outside this module. Each step still takes its own `ValidBlock`, nonzero commitments,
`SpendsAgree`, the accumulator's limb chain and the per-header work equation.
-/

set_option autoImplicit false

namespace Specie.Protocol.ChainHistory

open Specie Specie.Protocol Specie.Protocol.SupplyLedger Specie.Protocol.SupplyBlock
open Specie.Machines.LockAuth (Word ZERO)

variable {Sig : Type} (d : Nat)


/-- The accumulator's entering representation at genesis: 16 zero groups, not the empty list. -/
def zeroGroups : List Nat := List.replicate 16 0

theorem ofGroups_replicate_zero (n : Nat) : Specie.Machines.WorkSpec.ofGroups (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [Specie.Machines.WorkSpec.ofGroups]
  | succ n ih => simp [List.replicate_succ, Specie.Machines.WorkSpec.ofGroups, ih]

/-- Genesis carries no work. -/
theorem ofGroups_zeroGroups : Specie.Machines.WorkSpec.ofGroups zeroGroups = 0 := ofGroups_replicate_zero 16

theorem zeroGroups_length : zeroGroups.length = 16 := by simp [zeroGroups]


/-- Per-step work evidence: the header's decoded target, its work groups and the limb chain. -/
structure StepWork (hdr : Header) (Tgt : Nat) (is ws os : List Nat) : Prop where
  nbits_nonneg : 0 ≤ hdr.nBits
  decodes : Specie.Machines.PowSpec.targetOfNBits hdr.nBits.toNat = some Tgt
  work : Specie.Machines.WorkSpec.ofGroups ws = Specie.Machines.WorkSpec.workFromTarget Tgt
  acc : Specie.Machines.WorkSpec.AccChain 1 is ws os 0 0

/-- An accumulator seeded with no groups forces empty work groups, so no real step fits. -/
theorem empty_entering_forces_zero_work {ws os : List Nat}
    (A : Specie.Machines.WorkSpec.AccChain 1 [] ws os 0 0) : ws = [] ∧ os = [] := by
  cases A with
  | nil => exact ⟨rfl, rfl⟩

theorem stepWork_empty_entering_forces_zero {hdr : Header} {Tgt : Nat} {ws os : List Nat}
    (W : StepWork hdr Tgt [] ws os) : Specie.Machines.WorkSpec.workFromTarget Tgt = 0 := by
  obtain ⟨hws, _⟩ := empty_entering_forces_zero_work W.acc
  have := W.work
  rw [hws] at this
  simpa [Specie.Machines.WorkSpec.ofGroups] using this.symm


/-- A linked sequence of model-valid blocks with threaded states, carriers and work groups. -/
inductive Chained (d : Nat) (Q : Params) (H : Prim)
    (SigVerify : Word → Word → Sig → Prop) (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop)
    (ringRoot : Specie.RingModel.RingM → Word)
    (bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop) :
    Header → State → Specie.RingModel.RingM → Specie.Machines.BridgeModel.BridgeM →
      Specie.Protocol.SupplyLedger.StateCoins → Specie.Block.BlockComposition.RingCoins → List Nat →
    Header → State → Specie.RingModel.RingM → Specie.Machines.BridgeModel.BridgeM →
      Specie.Protocol.SupplyLedger.StateCoins → Specie.Block.BlockComposition.RingCoins → List Nat →
    List (Header × Body Sig × Nat) → Prop
  | nil (hdr : Header) (st : State) (ring : Specie.RingModel.RingM)
      (br : Specie.Machines.BridgeModel.BridgeM) (sc : Specie.Protocol.SupplyLedger.StateCoins)
      (coins : Specie.Block.BlockComposition.RingCoins) (gs : List Nat) :
      Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
        hdr st ring br sc coins gs hdr st ring br sc coins gs []
  | step {prevHdr : Header} {st : State} {ring : Specie.RingModel.RingM}
      {br : Specie.Machines.BridgeModel.BridgeM} {sc : Specie.Protocol.SupplyLedger.StateCoins}
      {coins : Specie.Block.BlockComposition.RingCoins} {is ws os : List Nat}
      {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM}
      {hdr : Header} {body : Body Sig} {Tgt : Nat} {st' : State}
      {ring' : Specie.RingModel.RingM} {bridge' : Specie.Machines.BridgeModel.BridgeM}
      {hdrN : Header} {st₂ : State} {ring₂ : Specie.RingModel.RingM}
      {br₂ : Specie.Machines.BridgeModel.BridgeM} {sc₂ : Specie.Protocol.SupplyLedger.StateCoins}
      {coins₂ : Specie.Block.BlockComposition.RingCoins} {osN : List Nat}
      {bs : List (Header × Body Sig × Nat)}
      (hpar : ctx.parent = prevHdr)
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
      (W : StepWork hdr Tgt is ws os)
      (tail : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
        hdr st' ring' bridge'
        (Specie.Protocol.SupplyLedger.nextLedger H sc body
          (mpsOf coins (Specie.RingModel.slotOf d hdr.height) body.matured))
        (Specie.Block.BlockComposition.coinsNext d coins hdr.height body.coinbase) os
        hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs) :
      Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
        prevHdr st ring br sc coins is
        hdrN st₂ ring₂ br₂ sc₂ coins₂ osN ((hdr, body, Tgt) :: bs)


/-- Adjacent histories concatenate, and so do their recorded lists. -/
theorem chained_append {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {hA stA ringA brA scA coinsA gA hB stB ringB brB scB coinsB gB
     hC stC ringC brC scC coinsC gC : _}
    {bs₁ bs₂ : List (Header × Body Sig × Nat)}
    (H1 : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      hA stA ringA brA scA coinsA gA hB stB ringB brB scB coinsB gB bs₁)
    (H2 : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      hB stB ringB brB scB coinsB gB hC stC ringC brC scC coinsC gC bs₂) :
    Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      hA stA ringA brA scA coinsA gA hC stC ringC brC scC coinsC gC (bs₁ ++ bs₂) := by
  induction H1 with
  | nil => simpa using H2
  | step hpar hring hbr V hmaxcb hinz hrelnz hsa W tail ih =>
    exact Chained.step hpar hring hbr V hmaxcb hinz hrelnz hsa W (ih H2)


/-- The recorded blocks in the shape the supply history records. -/
def projBlocks (bs : List (Header × Body Sig × Nat)) : List (Int × Int × Body Sig) :=
  bs.map (fun b => (b.1.height, b.1.baseFee, b.2.1))

/-- The recorded headers' targets in block order. -/
def targetsOf (bs : List (Header × Body Sig × Nat)) : List Nat := bs.map (fun b => b.2.2)

/-- Each block's previous id is the preceding header's id and its height is one more. -/
def LinkedFrom (headerId : Header → Word) : Header → List (Header × Body Sig × Nat) → Prop
  | _, [] => True
  | p, b :: bs => b.1.prevId = headerId p ∧ b.1.height = p.height + 1
      ∧ LinkedFrom headerId b.1 bs


theorem validHistory_of_chainHistory {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN}
    {bs : List (Header × Body Sig × Nat)}
    (Hh : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs) :
    Specie.Protocol.SupplyBlock.ValidHistory d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      st ring br sc coins st₂ ring₂ br₂ sc₂ coins₂ (projBlocks bs) := by
  induction Hh with
  | nil => exact Specie.Protocol.SupplyBlock.ValidHistory.nil _ _ _ _ _
  | step hpar hring hbr V hmaxcb hinz hrelnz hsa W tail ih =>
    exact Specie.Protocol.SupplyBlock.ValidHistory.step hring hbr V hmaxcb hinz hrelnz hsa ih


/-- The recorded blocks are consecutive headers. -/
theorem chainHistory_linked {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN}
    {bs : List (Header × Body Sig × Nat)}
    (Hh : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs) :
    LinkedFrom headerId g bs := by
  induction Hh with
  | nil => trivial
  | step hpar hring hbr V hmaxcb hinz hrelnz hsa W tail ih =>
    subst hpar
    exact ⟨V.prev, V.height, ih⟩

/-- In a linked list, block i sits at the starting height plus 1 plus i. -/
theorem heights_of_linked {headerId : Header → Word} :
    ∀ (bs : List (Header × Body Sig × Nat)) (p : Header), LinkedFrom headerId p bs →
      ∀ (i : Nat) (b : Header × Body Sig × Nat), bs[i]? = some b →
        b.1.height = p.height + 1 + (i : Int) := by
  intro bs
  induction bs with
  | nil => intro p _ i b hb; simp at hb
  | cons c cs ih =>
    intro p hl i b hb
    obtain ⟨_, hh, htl⟩ := hl
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb; simpa using hh
    | succ i =>
      have hrec := ih c.1 htl i b (by simpa using hb)
      rw [hrec, hh]; push_cast; ring

/-- From genesis the recorded heights are exactly 1 through n. -/
theorem chainHistory_heights_from_genesis {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN}
    {bs : List (Header × Body Sig × Nat)}
    (hg : g.height = 0)
    (Hh : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs) :
    ∀ (i : Nat) (b : Header × Body Sig × Nat), bs[i]? = some b → b.1.height = 1 + (i : Int) := by
  intro i b hb
  have := heights_of_linked (headerId := headerId) bs g (chainHistory_linked d Hh) i b hb
  rw [this, hg]; ring


/-- One step adds the work of its target to the accumulator's value. -/
theorem stepWork_advance {hdr : Header} {Tgt : Nat} {is ws os : List Nat}
    (W : StepWork hdr Tgt is ws os) :
    Specie.Machines.WorkSpec.ofGroups os = Specie.Machines.WorkSpec.ofGroups is + Specie.Machines.WorkSpec.workFromTarget Tgt := by
  have h := Specie.Machines.WorkSpec.AccChain.exact_from_zero W.acc
  rw [h, W.work]
  simp

/-- The exiting accumulator is the entering one plus the cumulative work of the recorded targets. -/
theorem chainHistory_work {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN}
    {bs : List (Header × Body Sig × Nat)}
    (Hh : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs) :
    Specie.Machines.WorkSpec.ofGroups osN = Specie.Machines.WorkSpec.ofGroups is + Specie.Machines.WorkSpec.cumWork (targetsOf bs) := by
  induction Hh with
  | nil => simp [targetsOf, Specie.Machines.WorkSpec.cumWork_nil]
  | step hpar hring hbr V hmaxcb hinz hrelnz hsa W tail ih =>
    rw [ih, stepWork_advance W]
    simp only [targetsOf, List.map_cons]
    rw [Specie.Machines.WorkHistory.cumWork_cons]
    omega

/-- Each stored target is what that block's own nBits decodes to. -/
theorem chainHistory_targets {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN}
    {bs : List (Header × Body Sig × Nat)}
    (Hh : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs) :
    ∀ b ∈ bs, 0 ≤ b.1.nBits ∧ Specie.Machines.PowSpec.targetOfNBits b.1.nBits.toNat = some b.2.2 := by
  induction Hh with
  | nil => intro b hb; simp at hb
  | step hpar hring hbr V hmaxcb hinz hrelnz hsa W tail ih =>
    intro b hb
    rcases List.mem_cons.mp hb with h | h
    · subst h; exact ⟨W.nbits_nonneg, W.decodes⟩
    · exact ih b h


/-- Consecutive blocks with supply as emission minus burn and work summed over the same headers. -/
theorem chainHistory_supply_and_work {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {g : Header} {coins : Specie.Block.BlockComposition.RingCoins}
    {hdrN st₂ ring₂ br₂ sc₂ coins₂ osN} {bs : List (Header × Body Sig × Nat)}
    (hg : g.height = 0)
    (hring0 : ∀ k, coins k = [])
    (rinv : Specie.Block.BlockComposition.RingInv H coins Specie.Block.BlockComposition.genesisRing)
    (Hh : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      g Specie.Protocol.SupplyLedger.emptyState Specie.Block.BlockComposition.genesisRing Specie.Machines.BridgeModel.genesisBridge
      Specie.Protocol.SupplyLedger.genesisLedger coins zeroGroups
      hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs) :
    LinkedFrom headerId g bs
    ∧ (∀ (i : Nat) (b : Header × Body Sig × Nat), bs[i]? = some b → b.1.height = 1 + (i : Int))
    ∧ Specie.Protocol.SupplyLedger.supplyTotal Q (Specie.RingModel.ringSlots d) (2 ^ 30) sc₂ coins₂ br₂.reg
        = Specie.Protocol.SupplyBlock.netOf Q H (projBlocks bs)
    ∧ Specie.Machines.WorkSpec.ofGroups osN = Specie.Machines.WorkSpec.cumWork (targetsOf bs)
    ∧ (∀ b ∈ bs, 0 ≤ b.1.nBits ∧ Specie.Machines.PowSpec.targetOfNBits b.1.nBits.toNat = some b.2.2) := by
  refine ⟨chainHistory_linked d Hh, chainHistory_heights_from_genesis d hg Hh, ?_, ?_,
    chainHistory_targets d Hh⟩
  · exact Specie.Protocol.SupplyBlock.validHistory_from_genesis d hring0 (validHistory_of_chainHistory d Hh) rinv
  · rw [chainHistory_work d Hh, ofGroups_zeroGroups]; simp


/-- The concrete endpoint's work conjunction yields one step's work evidence. -/
theorem stepWork_of_endpoint {hdr : Header} {Tgt : Nat}
    {row : Specie.Extracted.Work.Row} {is ws os : List Nat}
    (hconj : 0 < Tgt ∧ ((hdr.nBits.toNat : Int) = hdr.nBits)
      ∧ Specie.Machines.PowSpec.targetOfNBits hdr.nBits.toNat = some Tgt
      ∧ (Specie.Machines.WorkUnique.workPiInt row).toNat = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (work_weld : Specie.Machines.WorkSpec.ofGroups ws = (Specie.Machines.WorkUnique.workPiInt row).toNat)
    (A : Specie.Machines.WorkSpec.AccChain 1 is ws os 0 0) :
    StepWork hdr Tgt is ws os :=
  ⟨by have := hconj.2.1; omega, hconj.2.2.1, by rw [work_weld, hconj.2.2.2], A⟩


/-- An empty history pins its two endpoint states together. -/
theorem chained_nil_same_bridge {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {hA stA ringA brA scA coinsA gA hB stB ringB brB scB coinsB gB : _}
    (h : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      hA stA ringA brA scA coinsA gA hB stB ringB brB scB coinsB gB ([] : List (Header × Body Sig × Nat))) :
    brA = brB := by
  cases h; rfl

theorem universal_tail_at_nil_forces_subsingleton {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    {hA stA ringA scA coinsA gA hB stB ringB brB scB coinsB gB : _}
    (tail : ∀ bridge' : Specie.Machines.BridgeModel.BridgeM,
      Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
        hA stA ringA bridge' scA coinsA gA hB stB ringB brB scB coinsB gB
        ([] : List (Header × Body Sig × Nat))) :
    ∀ bridge' : Specie.Machines.BridgeModel.BridgeM, bridge' = brB :=
  fun bridge' => chained_nil_same_bridge d (tail bridge')

/-- The accumulator at rest: n zero groups in, none added, n zero groups out. -/
theorem accChain_replicate_zero (n : Nat) :
    Specie.Machines.WorkSpec.AccChain 1 (List.replicate n 0) (List.replicate n 0) (List.replicate n 0) 0 0 := by
  induction n with
  | zero => simpa using Specie.Machines.WorkSpec.AccChain.nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact Specie.Machines.WorkSpec.AccChain.cons (by norm_num [Specie.Machines.WorkSpec.groupBase])
      (by norm_num [Specie.Machines.WorkSpec.groupBase]) (by norm_num [Specie.Machines.WorkSpec.groupBase]) (by norm_num)
      (by norm_num) ih

/-- A one-step chain over 16 groups from genesis with the block's work in the lowest group. -/
theorem accChain_one_work (w : Nat) (hw : w < Specie.Machines.WorkSpec.groupBase) :
    Specie.Machines.WorkSpec.AccChain 1 zeroGroups (w :: List.replicate 15 0) (w :: List.replicate 15 0) 0 0 := by
  show Specie.Machines.WorkSpec.AccChain 1 (List.replicate 16 0) _ _ 0 0
  rw [show (16 : Nat) = 15 + 1 from rfl, List.replicate_succ]
  exact Specie.Machines.WorkSpec.AccChain.cons (by norm_num [Specie.Machines.WorkSpec.groupBase]) hw hw (by norm_num)
    (by norm_num) (accChain_replicate_zero 15)

/-- A work evidence value exists at 16-group width for nBits 0x207fffff. -/
theorem stepWork_satisfiable (hdr : Header) (hnb : hdr.nBits = 545259519) :
    StepWork hdr (8388607 * 256 ^ 29) zeroGroups (2 :: List.replicate 15 0)
      (2 :: List.replicate 15 0) := by
  refine ⟨by rw [hnb]; norm_num, ?_, ?_, accChain_one_work 2 (by norm_num [Specie.Machines.WorkSpec.groupBase])⟩
  · have htn : ((545259519 : Int)).toNat = 545259519 := rfl
    rw [hnb, htn]
    norm_num [Specie.Machines.PowSpec.targetOfNBits]
  · show (2 : Nat) + Specie.Machines.WorkSpec.groupBase * Specie.Machines.WorkSpec.ofGroups (List.replicate 15 0) = _
    rw [ofGroups_replicate_zero]
    show (2 : Nat) + Specie.Machines.WorkSpec.groupBase * 0 = 2 ^ 256 / (8388607 * 256 ^ 29 + 1)
    rw [Nat.mul_zero, Nat.add_zero]
    symm
    apply Nat.div_eq_of_lt_le <;> norm_num

/-- Distinct targets can carry equal work, so the work sum alone cannot identify targets. -/
theorem work_does_not_determine_target :
    Specie.Machines.WorkSpec.workFromTarget (8388607 * 256 ^ 29) = Specie.Machines.WorkSpec.workFromTarget (2 ^ 255 - 1)
      ∧ (8388607 * 256 ^ 29 : Nat) ≠ 2 ^ 255 - 1 := by
  refine ⟨?_, by norm_num⟩
  show 2 ^ 256 / (8388607 * 256 ^ 29 + 1) = 2 ^ 256 / (2 ^ 255 - 1 + 1)
  rw [show (2 : Nat) ^ 255 - 1 + 1 = 2 ^ 255 from by norm_num]
  rw [show (2 : Nat) ^ 256 / 2 ^ 255 = 2 from by norm_num]
  apply Nat.div_eq_of_lt_le <;> norm_num

/-- A block whose height is not one more than its predecessor's is not linked. -/
theorem linkedFrom_requires_consecutive {headerId : Header → Word} {p b : Header}
    {body : Body Sig} {T : Nat} (h : b.height ≠ p.height + 1) :
    ¬ LinkedFrom headerId p [(b, body, T)] := by
  intro hl
  exact h hl.2.1

/-- A block whose previous id is not its predecessor's header id is not linked. -/
theorem linkedFrom_requires_prev_id {headerId : Header → Word} {p b : Header}
    {body : Body Sig} {T : Nat} (h : b.prevId ≠ headerId p) :
    ¬ LinkedFrom headerId p [(b, body, T)] := by
  intro hl
  exact h hl.1

end Specie.Protocol.ChainHistory
