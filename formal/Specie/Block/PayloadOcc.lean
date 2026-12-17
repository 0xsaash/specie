import Specie.Block.HeaderRanges
import Specie.Block.ClassShape
import Mathlib.Tactic

/-!
Payload length and fee load of a block from three scoped pins on the deployed primitive.

The three pins are statements about the primitive and decoder, not about a particular block:
  - `PayloadRootBinds`: equal payload roots of two decodable word lists give equal coinbase,
    matured slots, transactions and releases. It does not force equal word lists, since one
    decoded body can have several encodings.
  - `PayloadLenFormula`: the declared payload length is the payload size of the decoded body.
  - `LoadFormula`: the fee load is the block load of the decoded body's counts.
With these and the genesis pin `ParentOcc`, a block's own payload length and load follow from its
validity, and the parent's follow from the payload root binding, carried along the history.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.PayloadOcc

open Specie.Protocol Specie.Protocol.ChainHistory Specie.Machines.LockAuth

/-- Equal payload roots of two decodable word lists give equal coinbase, matured slots, txs, releases. -/
def PayloadRootBinds {Sig : Type} (H : Prim)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)) : Prop :=
  ∀ rv1 rv2 w1 w2 cb1 mat1 txs1 rel1 cb2 mat2 txs2 rel2,
    decode rv1 w1 = some (cb1, mat1, txs1, rel1) → decode rv2 w2 = some (cb2, mat2, txs2, rel2) →
    H.payloadRoot w1 = H.payloadRoot w2 → cb1 = cb2 ∧ mat1 = mat2 ∧ txs1 = txs2 ∧ rel1 = rel2

/-- The declared payload length is the payload size of the decoded body. -/
def PayloadLenFormula {Sig : Type} (H : Prim)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)) : Prop :=
  ∀ rv words cb mat txs rel, decode rv words = some (cb, mat, txs, rel) →
    H.payloadLen words = 13 + (cb.length : Int) * 56
      + (txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))).sum + 152 * (rel.length : Int)

/-- The fee load equals the block load formula over the body's counts. -/
def LoadFormula (H : Prim) : Prop :=
  ∀ ncb tin tout nv2 nv3 nrel : Nat,
    H.blockLoad ncb tin tout nv2 nv3 nrel = max (tin : Int) (((ncb + tin + tout + nv2 + nv3 + nrel + 7) / 8 : Nat) : Int)

/-- Every decodable body a header commits to has payload length and load below p. -/
def ParentOcc {Sig : Type} (H : Prim)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)) (hdr : Header) : Prop :=
  ∀ pb : Body Sig,
    decode hdr.rulesVersion pb.words
      = some (pb.coinbase.map (fun c => (c.amount, c.owner)), pb.matured.map (·.2), pb.txs, pb.releases) →
    H.payloadRoot pb.words = hdr.payloadRoot →
    H.payloadLen pb.words < 2130706433
      ∧ H.blockLoad pb.coinbase.length (totalInputs pb) (totalOutputs pb) (countKind pb 2) (countKind pb 3) pb.releases.length < 2130706433


/-- Every transaction of a valid block has 1 to 32 inputs and at most 32 outputs. -/
theorem tx_shape {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {height bf : Int} {st : State} {run : Nat → State} {b : Body Sig}
    (hvt : ∀ k, ∀ tx ∈ b.txs[k]?, ValidTx Q H SigVerify height bf st (run k) tx)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) :
    ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32 := by
  intro tx htx
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 htx
  have V := hvt k tx (by rw [hk]; rfl)
  obtain ⟨hin0, hin1⟩ := V.n_in
  have hout : tx.outputs.length ≤ 32 := by
    have h := V.n_out
    cases hkind : tx.kind <;> simp only [hkind] at h <;> omega
  exact ⟨hin0, by omega, hout⟩

theorem cap_bounds {Sig : Type} {Q : Params} {H : Prim} (F : Specie.Block.ClassShape.CapacityFormula H)
    (hmax : Q.MAX_BLOCK_LOAD = 512) {b : Body Sig}
    (hcap : H.blockCapacityLoad b.coinbase.length (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3)
      b.matured.length b.releases.length ≤ Q.MAX_BLOCK_LOAD) :
    totalInputs b ≤ 512 ∧ b.releases.length ≤ 4095 := by
  rw [F.load_def, hmax] at hcap
  omega

/-- A valid body has at most 512 inputs and fewer than 4096 releases, from the capacity rule. -/
theorem body_counts {Sig : Type} {b : Body Sig}
    (hn : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32) :
    b.txs.length ≤ totalInputs b ∧ totalOutputs b ≤ 32 * b.txs.length
      ∧ countKind b 2 ≤ b.txs.length ∧ countKind b 3 ≤ b.txs.length := by
  refine ⟨?_, ?_, List.length_filter_le _ _, List.length_filter_le _ _⟩
  · unfold totalInputs
    have := List.length_le_sum_of_one_le (b.txs.map (fun tx => tx.inputs.length))
      (by intro i hi; obtain ⟨tx, htx, rfl⟩ := List.mem_map.1 hi; exact (hn tx htx).1)
    simpa using this
  · unfold totalOutputs
    have := List.sum_le_length_nsmul (b.txs.map (fun tx => tx.outputs.length)) 32
      (by intro i hi; obtain ⟨tx, htx, rfl⟩ := List.mem_map.1 hi; exact (hn tx htx).2.2)
    simpa [mul_comm] using this

/-- The payload length of a valid body is below p. -/
theorem payloadLen_lt {Sig : Type} {H : Prim}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    (hP1 : PayloadLenFormula H decode) {b : Body Sig} {rv : Nat}
    (hdec : decode rv b.words
      = some (b.coinbase.map (fun c => (c.amount, c.owner)), b.matured.map (·.2), b.txs, b.releases))
    (hn : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hcb : b.coinbase.length ≤ 2) (hin : totalInputs b ≤ 512) (hrel : b.releases.length ≤ 4095) :
    H.payloadLen b.words < 2130706433 := by
  rw [hP1 rv b.words _ _ _ _ hdec]
  simp only [List.length_map]
  obtain ⟨hl, -, -, -⟩ := body_counts hn
  have hsum : (b.txs.map (fun tx => (19 + 156 * (if tx.kind.version = 2 then 1 else 0)
      + 200 * (if tx.kind.version = 3 then 1 else 0) + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int) : Int))).sum
      ≤ (b.txs.length : Int) * 243000 := by
    have := List.sum_le_length_nsmul (b.txs.map (fun tx => (19 + 156 * (if tx.kind.version = 2 then 1 else 0)
      + 200 * (if tx.kind.version = 3 then 1 else 0) + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int) : Int))) 243000
      (by
        intro x hx
        obtain ⟨tx, htx, rfl⟩ := List.mem_map.1 hx
        obtain ⟨h1, h2, h3⟩ := hn tx htx
        split_ifs <;> omega)
    simpa [nsmul_eq_mul] using this
  have hnn : 0 ≤ (b.txs.map (fun tx => (19 + 156 * (if tx.kind.version = 2 then 1 else 0)
      + 200 * (if tx.kind.version = 3 then 1 else 0) + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int) : Int))).sum :=
    List.sum_nonneg (by
      intro x hx
      obtain ⟨tx, htx, rfl⟩ := List.mem_map.1 hx
      split_ifs <;> omega)
  omega

/-- The fee load of a valid body is below p. -/
theorem blockLoad_lt {Sig : Type} {H : Prim} (hP2 : LoadFormula H) {b : Body Sig}
    (hn : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hcb : b.coinbase.length ≤ 2) (hin : totalInputs b ≤ 512) (hrel : b.releases.length ≤ 4095) :
    H.blockLoad b.coinbase.length (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3) b.releases.length < 2130706433 := by
  rw [hP2]
  obtain ⟨hl, hout, hk2, hk3⟩ := body_counts hn
  omega

/-- A valid block's own payload length and fee load are below p. -/
theorem occ_of_valid {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop} {d : Nat}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (F : Specie.Block.ClassShape.CapacityFormula H) (hmax : Q.MAX_BLOCK_LOAD = 512) (hmaxcb : Q.MAXCB ≤ 2)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hP1 : PayloadLenFormula H decode) (hP2 : LoadFormula H) :
    H.payloadLen body.words < 2130706433
      ∧ H.blockLoad body.coinbase.length (totalInputs body) (totalOutputs body) (countKind body 2) (countKind body 3) body.releases.length < 2130706433 := by
  have hn := tx_shape (run := Specie.Protocol.runState H st body.txs) V.txs hmaxio
  obtain ⟨hin, hrel⟩ := cap_bounds F hmax V.capacity
  have hcb : body.coinbase.length ≤ 2 := by have := V.cb_count.2; omega
  exact ⟨payloadLen_lt hP1 V.parses hn hcb hin hrel, blockLoad_lt hP2 hn hcb hin hrel⟩


/-- A valid block's header commits only to bodies with the same occupancy as its own. -/
theorem parentOcc_step {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop} {d : Nat}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (F : Specie.Block.ClassShape.CapacityFormula H) (hmax : Q.MAX_BLOCK_LOAD = 512) (hmaxcb : Q.MAXCB ≤ 2)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hP1 : PayloadLenFormula H decode) (hP2 : LoadFormula H) (hP3 : PayloadRootBinds H decode) :
    ParentOcc H decode hdr := by
  intro pb hpb hroot
  obtain ⟨hlen, hload⟩ := occ_of_valid V F hmax hmaxcb hmaxio hP1 hP2
  have hroot' : H.payloadRoot pb.words = H.payloadRoot body.words := by rw [hroot, V.payload]
  obtain ⟨hcbE, _, htxE, hrelE⟩ := hP3 _ _ _ _ _ _ _ _ _ _ _ _ hpb V.parses hroot'
  have hcl : pb.coinbase.length = body.coinbase.length := by
    have := congrArg List.length hcbE
    simpa using this
  have hin : totalInputs pb = totalInputs body := by unfold totalInputs; rw [htxE]
  have hout : totalOutputs pb = totalOutputs body := by unfold totalOutputs; rw [htxE]
  have hk2 : countKind pb 2 = countKind body 2 := by unfold countKind; rw [htxE]
  have hk3 : countKind pb 3 = countKind body 3 := by unfold countKind; rw [htxE]
  have hpl : H.payloadLen pb.words = H.payloadLen body.words := by
    rw [hP1 _ _ _ _ _ _ hpb, hP1 _ _ _ _ _ _ V.parses, hcbE, htxE, hrelE]
  refine ⟨by rw [hpl]; exact hlen, ?_⟩
  rw [hcl, hin, hout, hk2, hk3, hrelE]
  exact hload

/-- The parent occupancy pin propagates along a chained history from the genesis pin. -/
theorem parentOcc_of_chained {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop}
    (F : Specie.Block.ClassShape.CapacityFormula H) (hmax : Q.MAX_BLOCK_LOAD = 512)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hP1 : PayloadLenFormula H decode) (hP2 : LoadFormula H) (hP3 : PayloadRootBinds H decode)
    {h0 : Header} {st0 : State} {ring0 : Specie.RingModel.RingM} {br0 : Specie.Machines.BridgeModel.BridgeM}
    {sc0 : Specie.Protocol.SupplyLedger.StateCoins} {coins0 : Specie.Block.BlockComposition.RingCoins} {g0 : List Nat}
    {hN : Header} {stN : State} {ringN : Specie.RingModel.RingM} {brN : Specie.Machines.BridgeModel.BridgeM}
    {scN : Specie.Protocol.SupplyLedger.StateCoins} {coinsN : Specie.Block.BlockComposition.RingCoins} {gN : List Nat}
    {bs : List (Header × Body Sig × Nat)} {d : Nat}
    (ch : Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted
      h0 st0 ring0 br0 sc0 coins0 g0 hN stN ringN brN scN coinsN gN bs)
    (hgen : ParentOcc H decode h0) : ParentOcc H decode hN := by
  induction ch with
  | nil => exact hgen
  | step hpar hring hbr V hmaxcb hinz hrelnz hsa W tail ih =>
    exact ih (parentOcc_step V F hmax (by omega) hmaxio hP1 hP2 hP3)

/-- A valid block's declared payload length equals the structural formula the circuit accumulates. -/
theorem hpay_of_valid {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop} {d : Nat}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (hmaxcb : Q.MAXCB ≤ 2) (hP1 : PayloadLenFormula H decode) :
    H.payloadLen body.words = 13 + (1 + (if 2 ≤ body.coinbase.length then 1 else 0)) * 56
      + (body.txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))).sum + 152 * (body.releases.length : Int) := by
  rw [hP1 _ _ _ _ _ _ V.parses]
  simp only [List.length_map]
  have h1 := V.cb_count.1
  have h2 := V.cb_count.2
  split_ifs <;> omega

/-- Parent and own occupancy, with a caller-supplied fee digest, give the public range facts. -/
theorem pubRangeRest_of_occ {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop} {d : Nat}
    {ctx : Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM} {A0 : Specie.Gen.PubOfBlock.PubAux}
    (V : ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (F : Specie.Block.ClassShape.CapacityFormula H) (hmax : Q.MAX_BLOCK_LOAD = 512) (hmaxcb : Q.MAXCB ≤ 2)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hP1 : PayloadLenFormula H decode) (hP2 : LoadFormula H)
    (hpar : ParentOcc H decode ctx.parent) (hA0 : Specie.Block.PubCanonProof.CW A0.feeDigest) :
    Specie.Block.HeaderRanges.PubRangeRest H ctx.parentBody body A0 := by
  obtain ⟨hp1, hp2⟩ := hpar ctx.parentBody V.parent_parses V.parent_body.symm
  obtain ⟨ho1, ho2⟩ := occ_of_valid V F hmax hmaxcb hmaxio hP1 hP2
  exact ⟨hp1, hp2, ho2, hA0⟩

/-- A decodable body with payload length and load below p gives the occupancy pin for its header. -/
theorem parentOcc_of_body {Sig : Type} {H : Prim}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    (hP1 : PayloadLenFormula H decode) (hP3 : PayloadRootBinds H decode)
    {hdr : Header} {b0 : Body Sig}
    (hdec0 : decode hdr.rulesVersion b0.words
      = some (b0.coinbase.map (fun c => (c.amount, c.owner)), b0.matured.map (·.2), b0.txs, b0.releases))
    (hroot0 : H.payloadRoot b0.words = hdr.payloadRoot)
    (hlen0 : H.payloadLen b0.words < 2130706433)
    (hload0 : H.blockLoad b0.coinbase.length (totalInputs b0) (totalOutputs b0) (countKind b0 2) (countKind b0 3) b0.releases.length < 2130706433) :
    ParentOcc H decode hdr := by
  intro pb hpb hroot
  obtain ⟨hcbE, _, htxE, hrelE⟩ := hP3 _ _ _ _ _ _ _ _ _ _ _ _ hpb hdec0 (by rw [hroot, hroot0])
  have hcl : pb.coinbase.length = b0.coinbase.length := by
    have := congrArg List.length hcbE
    simpa using this
  have hin : totalInputs pb = totalInputs b0 := by unfold totalInputs; rw [htxE]
  have hout : totalOutputs pb = totalOutputs b0 := by unfold totalOutputs; rw [htxE]
  have hk2 : countKind pb 2 = countKind b0 2 := by unfold countKind; rw [htxE]
  have hk3 : countKind pb 3 = countKind b0 3 := by unfold countKind; rw [htxE]
  have hpl : H.payloadLen pb.words = H.payloadLen b0.words := by
    rw [hP1 _ _ _ _ _ _ hpb, hP1 _ _ _ _ _ _ hdec0, hcbE, htxE, hrelE]
  refine ⟨by rw [hpl]; exact hlen0, ?_⟩
  rw [hcl, hin, hout, hk2, hk3, hrelE]
  exact hload0

end Specie.Block.PayloadOcc
