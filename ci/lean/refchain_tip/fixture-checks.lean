import Specie.Block.BlockFromFieldEvents
import Specie.Block.ClassComplete
import Specie.Block.HeightBindingWitness

/-!
Fixture checks for the paper's height-130 reference-tip application.

Supplies the native-check record for a fixture validated from its serialized body, shows that short
BlockAir exports cannot provide the joint block and signature layout, and derives the component
facts the completeness witness needs at the fixture's height.
-/

namespace Specie.Paper
open Specie.Protocol Specie.Machines.LockAuth Specie.Block.BlockComposition

/-- A valid block with a one-bridge-operation body yields the native check record. -/
theorem nativeChecks_of_valid {Sig Ring Bridge : Type} {Q : Params} {H : Prim}
    {verify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {pow : Header → Prop} {pop : Ring → Int → List Word} {ringStep : Ring → Int → List Word → Ring → Prop}
    {ringRoot : Ring → Word} {bridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop}
    {bridgeRoot : Bridge → Word} {release : Bridge → Release → Prop} {ctx : Context Sig Ring Bridge}
    {st st' : State} {hdr : Header} {body : Body Sig} {ring' : Ring} {bridge' : Bridge}
    (v : ValidBlock Q H verify headerId decode pow pop ringStep ringRoot bridgeStep bridgeRoot release
      ctx st hdr body st' ring' bridge') :
    NativeChecks Q H verify headerId decode pow pop ringStep ringRoot bridgeStep bridgeRoot release ctx hdr body where
  height := v.height
  prev := v.prev
  version := v.version
  pow := v.pow
  difficulty := v.difficulty
  time := v.time
  parses := v.parses
  payload := v.payload
  size := v.size
  capacity := v.capacity
  ring_root := ⟨_, v.ring, v.ring_root⟩
  release_height := v.release_height
  bridge_ops := by
    unfold Specie.Machines.BridgeShape.BridgeOpsWithinLimit
    rw [Specie.Machines.BridgeShape.wire_bridge_count]
    exact v.bridge_count
  release_amounts := v.release_amounts
  execution_root := v.execution_root
  tx_nonempty := by
    intro k tx ht
    have vt := v.txs k tx ht
    constructor
    · have := vt.n_in.1
      exact List.ne_nil_of_length_pos (by omega)
    · intro spend
      have n := vt.n_out
      rw [spend] at n
      exact List.ne_nil_of_length_pos (by have := n.1; omega)
  wire_sig := fun k tx ht => (v.txs k tx ht).authorized
  head_rules := fun k tx ht =>
    ⟨(v.txs k tx ht).expiry, (v.txs k tx ht).amounts.2.2, (v.txs k tx ht).fee_ceiling⟩
  lock_chain := fun k tx ht => (v.txs k tx ht).lock_chain
  lock_amount := fun k tx ht a o mc hk =>
    ⟨((v.txs k tx ht).lock_amount a o mc hk).1, ((v.txs k tx ht).lock_amount a o mc hk).2.1⟩
  register_chain := fun k tx ht => (v.txs k tx ht).register_chain

/-- A trace shorter than 256 rows has no batch. -/
theorem short_trace_has_no_batch {t : Specie.Trace.Trace} (short : t.T < 256) (n : Nat) :
    ¬ Specie.Machines.SigState.BatchLayout t n := by
  intro layout
  have := layout.n_pos
  have := layout.rows
  omega

open Specie.Trace Specie.Block.ClassShape Specie.Machines.CompletenessAtBlock
open Specie.Block.HeightBindingWitness Specie.CV1 Specie.Machines.SigState

/-- On the completeness witness, the prescribed public row supplies state and execution roots. -/
theorem components130 {Sig : Type} {t : Trace} {c : Nat} {H : Prim}
    {parent hdr : Header} {body : Body Sig} {aux : Specie.Gen.PubOfBlock.PubAux}
    {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (member : c ∈ sigClasses) (rows : t.T = classT c)
    (schedule : t.pp = Specie.Machines.LayoutJoint.ppAll (classSegs c) classH c)
    (publicRow : t.pub_ = pubB H parent hdr body aux)
    (height : hdr.height = 130) (execRoot : hdr.executionRoot = (opTable H body).foldl H.P ZERO)
    (block : Specie.AuthModP.ModPremises t (classSegs c) classH E P) :
    ComponentProofs t (classSegs c) classH c E P
      ⟨hdr.height, H.payloadLen body.words, if 2 ≤ body.coinbase.length then 1 else 0⟩ hdr parent.stateRoot := by
  have binding : ∃ bits, HeightLimbBinding t hdr.height bits := by
    apply heightBinding_exists
    · omega
    · omega
    · rw [publicRow]
      change lo16 hdr.height = bitSumLo (bitOf hdr.height)
      rw [height]
      decide
    · rw [publicRow]
      change hi16 hdr.height = bitSumHi (bitOf hdr.height)
      rw [height]
      decide
  refine { block := block, hh := rfl, batchLayout := ?_, authLayout := ?_, foldWelds := ?_, stateWelds := ?_ }
  · refine { n_pos := class_pos c member, rows := ?_,
             msgdone := ?_, last := ?_, glink := ?_, msdbind := ?_, rsdbind := ?_ }
    · rw [rows, classT, Nat.mul_comm]
    all_goals intro r; rw [schedule]; rfl
  · constructor <;> intro r <;> rw [schedule] <;> rfl
  · have shape := shape_of_class c member
    refine { preprocessed_pinned := block.layout, height_bound := ⟨shape.1, rows ▸ shape.2.1⟩,
             height_binding := binding, payload_len_weld := ?_, has2_weld := ?_ }
    all_goals rw [publicRow]; rfl
  · refine { r_weld := ?_, r'_weld := ?_, exec_weld := ?_, base_fee_weld := ?_, height_binding := binding }
    · rw [publicRow]; funext i; fin_cases i <;> rfl
    · rw [publicRow]; funext i; fin_cases i <;> rfl
    · rw [publicRow, execRoot]; funext i; fin_cases i <;> rfl
    · rw [publicRow]
      change hdr.baseFee = hdr.baseFee % 65536 + 65536 * (hdr.baseFee / 65536)
      omega

#print axioms components130
#print axioms nativeChecks_of_valid
#print axioms short_trace_has_no_batch
end Specie.Paper
