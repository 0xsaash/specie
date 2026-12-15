import Specie.Machines.Hm3443
import Specie.Machines.HbAtBlock
import Specie.Machines.SegGrammar
import Specie.Machines.WitnessComplete
import Specie.Machines.WitnessSel
import Specie.Machines.BitsAtWitness
import Specie.Machines.BundlesFromProofs
import Specie.Machines.Completeness
import Specie.Machines.BridgeSelOneHot

/-!
Completeness with both halves of the trace computed from the block.
The public half is the block's public inputs and the witness half is the selector record read off
the block's own segment list, so the trace is a function of the block up to `rest` (what the block
does not pin) and the permutation states `wired`.
This closes the shape gap but not the content gap: there is no validity hypothesis, and the welds,
residual gates, canonicity and the remaining non-gate bundles are still assumed.
-/

set_option maxRecDepth 100000

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.CompletenessAtBlock

open Specie.Trace Specie.Lift Specie.AuthModP Specie.Machines.ConstructProbe
open Specie.Machines.WitnessInput Specie.Machines.WitnessCond Specie.Gen.WitnessBool

/-- The witness record, read off the block; `rest` carries what the block does not pin. -/
abbrev selB (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h pl ld sel : Nat) (rest : SelData) : SelData :=
  Specie.Machines.WitnessSel.selDataOfBlock' H b h (Specie.Machines.WitnessSel.segSpecsOf H b) pl ld sel rest

/-- The free assignment computed from the block. -/
abbrev frB (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St) : Nat → Specie.Machines.ColBuilder.Row :=
  Specie.Machines.WitnessOf.frOf (witOf (selB H b h pl ld sel rest)) wired

/-- The public half of the trace computed from the block. -/
abbrev pubB (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) {Sig : Type}
    (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux) : Specie.Machines.ColBuilder.Row :=
  Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A)

/-- The trace the block determines, up to `rest` and `wired`. -/
abbrev tB (T segs h n : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    {Sig : Type} (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St) : Trace :=
  traceOfFree T (frB H b h pl ld sel rest wired)
    (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A)

/-- The op predicates of the block's record are the row's op type. -/
theorem opPreds_at_block (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h pl ld sel : Nat) (rest : SelData) :
    opPreds (Specie.Machines.WitnessSel.otOf (Specie.Machines.WitnessSel.segSpecsOf H b) h)
      (selB H b h pl ld sel rest) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `OpFacts` holds for the block's record. -/
theorem opFactsB (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h pl ld sel : Nat) (rest : SelData) :
    OpFacts (witOf (selB H b h pl ld sel rest)) :=
  Specie.Gen.WitnessBool.opFacts_of_selData
    (Specie.Machines.WitnessSel.otOf (Specie.Machines.WitnessSel.segSpecsOf H b) h)
    (selB H b h pl ld sel rest)
    (opPreds_at_block H b h pl ld sel rest)

/-- The `SCB2` selector is zero at row 1 of the block's record when 2 <= h. -/
theorem scb2_row1_B (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h pl ld sel : Nat) (rest : SelData) (h2 : 2 ≤ h) :
    (witOf (selB H b h pl ld sel rest)).SCB2 1 = 0 := by
  have h1 : (1 : Nat) / h = 0 := Nat.div_eq_of_lt (by omega)
  simp [witOf, selB,  Specie.Machines.WitnessSel.selDataOfBlock',
    Specie.Machines.WitnessSel.selDataOfBlock, h1]

/-- The bridge selector sum is 0/1 on the block's trace. -/
theorem hgd1_B (T segs h n : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    {Sig : Type} (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St)  :
    ∀ r, (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).pp r 1) * (((((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 4374) + (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 4375)) + (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 4376)) = 0 ∨ (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).pp r 1) * (((((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 4374) + (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 4375)) + (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 4376)) = 1 :=
  fun r => Specie.Machines.BridgeSelOneHot.holdGuard_bridge_sum segs h n T
    (Specie.Machines.WitnessSel.otOf (Specie.Machines.WitnessSel.segSpecsOf H b) h)
    (selB H b h pl ld sel rest) (opPreds_at_block H b h pl ld sel rest)
    wired (pubB H parent hdr b A) r

/-- The `SCB2` hold guard holds on the block's trace when 2 <= h. -/
theorem hgd2_B (T segs h n : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    {Sig : Type} (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St)
    (h2 : 2 ≤ h) :
    ∀ r, (((((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).pp r 1) - (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).pp r 32)) - (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 4824)) * (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 2953) = 0 ∨ (((((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).pp r 1) - (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).pp r 32)) - (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 4824)) * (((traceOfFree T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A))).main r 2953) = 1 :=
  fun r => Specie.Machines.BridgeSelOneHot.holdGuard_scb2 segs h n T (selB H b h pl ld sel rest) h2
    (scb2_row1_B H b h pl ld sel rest h2) wired (pubB H parent hdr b A) r

/-- `PI_HAS2` is 1 exactly when the body has two coinbase coins. -/
theorem pubHas2_at_block (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) {Sig : Type}
    (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux) (h pl ld sel : Nat)
    (rest : SelData) :
    Specie.Machines.WitnessSel.PubHas2 (pubB H parent hdr b A) (selB H b h pl ld sel rest) h :=
  ⟨b.coinbase.length, rfl, by
    show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) 144 = _
    rw [Specie.Gen.PubOfBlock.pub_144]; rfl⟩

/-- The placement facts hold for the block's record. -/
theorem placeRec_at_block (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h pl ld sel : Nat) (rest : SelData) (hcb : 1 ≤ b.coinbase.length) (h19 : 19 ≤ h)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hcb2 : b.coinbase.length ≤ 2) :
    Specie.Machines.WitnessSel.PlaceRec (Specie.Machines.WitnessSel.segSpecsOf H b) h (selB H b h pl ld sel rest) := by
  obtain ⟨c, cs, hc⟩ : ∃ c cs, b.coinbase = c :: cs := by
    cases hb : b.coinbase with
    | nil => rw [hb] at hcb; simp at hcb
    | cons c cs => exact ⟨c, cs, rfl⟩
  refine ⟨h19, Specie.Machines.WitnessSel.otOf_segSpecsOf_zero H b h c cs hc,
    ⟨b.coinbase.length, rfl, fun hL => Specie.Machines.WitnessSel.ot1_segSpecsOf H b h (by omega) hL⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    change (if Specie.Machines.WitnessSel.hasBlockSlot (Specie.Machines.WitnessSel.segSpecsOf H b) h r
      then Specie.Machines.WitnessSel.slotBit (Specie.Machines.WitnessSel.segSpecsOf H b) h r else rest.pBIT r)
      = Specie.Machines.WitnessSel.slotBit (Specie.Machines.WitnessSel.segSpecsOf H b) h r
    simp [hr]
  · exact Specie.Machines.WitnessSel.segSpecsOf_cb0_txi H b hcb
  · intro r hs a ha
    have hs' : decide (r / h = 1 ∧ 2 ≤ b.coinbase.length) = true := hs
    simp only [decide_eq_true_eq] at hs'
    obtain ⟨hd, hl⟩ := hs'
    rw [hd] at ha
    exact Specie.Machines.WitnessSel.segSpecsOf_cb1_txi H b hl a ha
  · intro r r' e
    have key : Specie.Machines.WitnessSel.txVersionOf (Specie.Machines.WitnessSel.segSpecsOf H b) h b r
        = Specie.Machines.WitnessSel.txVersionOf (Specie.Machines.WitnessSel.segSpecsOf H b) h b r' := by
      unfold Specie.Machines.WitnessSel.txVersionOf; rw [e]
    exact ⟨by show decide (_ = some 2) = decide (_ = some 2); rw [key],
           by show decide (_ = some 3) = decide (_ = some 3); rw [key]⟩
  · intro r hr
    have key : Specie.Machines.WitnessSel.txVersionOf (Specie.Machines.WitnessSel.segSpecsOf H b) h b r = none := by
      unfold Specie.Machines.WitnessSel.txVersionOf
      rw [List.getElem?_eq_none hr]
    exact ⟨by show decide (_ = some 2) = false; rw [key]; rfl,
           by show decide (_ = some 3) = false; rw [key]; rfl⟩
  · obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := Specie.Machines.SegGrammar.seg_of_block H b htx hbr hcb2
    refine ⟨ver, hadj, hmono, hlast, fun r a ha => hs2 h r a ha, fun r a ha => hs3 h r a ha, hops, hcbpos, ?_⟩
    intro a ha hop htxi r hr
    have hl := hcb1 a ha hop htxi
    show decide (r / h = 1 ∧ 2 ≤ b.coinbase.length) = true
    simp [hr, hl]

/-- `SDIGFOLD` is 0/1 on the trace the block determines. -/
theorem hm3443_B (T segs h n : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    {Sig : Type} (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St)
    (hcb : 1 ≤ b.coinbase.length) (h19 : 19 ≤ h)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hcb2 : b.coinbase.length ≤ 2) :
    ∀ r, Specie.Machines.ColBuilder.c3443 (frB H b h pl ld sel rest wired)
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r = 0 ∨
      Specie.Machines.ColBuilder.c3443 (frB H b h pl ld sel rest wired)
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r = 1 :=
  fun r => Specie.Machines.Hm3443.sdigfold_01 segs h n (Specie.Machines.WitnessSel.segSpecsOf H b) (selB H b h pl ld sel rest)
    (opPreds_at_block H b h pl ld sel rest) (placeRec_at_block H b h pl ld sel rest hcb h19 htx hbr hcb2)
    (by omega) wired (pubB H parent hdr b A) r

/-- Every column the AIR declares boolean is 0/1 on the trace the block determines. -/
theorem hb_B (T segs h n : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    {Sig : Type} (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St)
    (hcb : 1 ≤ b.coinbase.length) (h19 : 19 ≤ h)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hcb2 : b.coinbase.length ≤ 2) :
    ∀ c, c ∈ Specie.Machines.LiftCore.boolColsList → ∀ r,
      Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired)
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r = 0 ∨
      Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired)
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r = 1 :=
  Specie.Machines.HbAtBlock.hb_rec segs h n (Specie.Machines.WitnessSel.segSpecsOf H b) (selB H b h pl ld sel rest)
    (opPreds_at_block H b h pl ld sel rest)
    (placeRec_at_block H b h pl ld sel rest hcb h19 htx hbr hcb2) (by omega) wired (pubB H parent hdr b A)

/-- The ledger's `Discharged` bundle at the block's trace. -/
theorem dischargedB (T segs h n : Nat)
    (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    {Sig : Type} (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St)
    (hT : Specie.Machines.WrapOf.LinkClear T n)
    (h4 : 4 ≤ h) (hcb : 1 ≤ b.coinbase.length) (h19 : 19 ≤ h)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hcb2 : b.coinbase.length ≤ 2)
    (hseg : (Specie.Machines.WitnessSel.segSpecsOf H b).length ≤ segs) (hpadT : segs * h < T)
    (welds : Specie.Machines.PubWeldSat.PubWelds (tB T segs h n H parent hdr b A pl ld sel rest wired)) :
    Specie.Machines.GateLedger.Discharged (frB H b h pl ld sel rest wired)
      (tB T segs h n H parent hdr b A pl ld sel rest wired) :=
  Specie.Machines.Completeness.discharged_of_free T segs h n
    (frB H b h pl ld sel rest wired) (pubB H parent hdr b A) hT
    (Specie.Machines.WitnessCond.free01_of (witOf (selB H b h pl ld sel rest)) wired
      (Specie.Gen.WitnessBool.bits_of _))
    (fun r c hc hne => by
      rcases Specie.Machines.HbSplit.bitCols_bool c hc with h1 | rfl | rfl | rfl
      · exact hb_B T segs h n H parent hdr b A pl ld sel rest wired hcb h19 htx hbr hcb2 c h1 r
      · exact (Specie.Gen.WitnessBool.bits_of (selB H b h pl ld sel rest)).b514 r
      · exact (Specie.Gen.WitnessBool.bits_of (selB H b h pl ld sel rest)).b8005 r
      · exact (Specie.Gen.WitnessBool.bits_of (selB H b h pl ld sel rest)).b8030 r)
    (hm3443_B T segs h n H parent hdr b A pl ld sel rest wired hcb h19 htx hbr hcb2) (hgd1_B T segs h n H parent hdr b A pl ld sel rest wired) (hgd2_B T segs h n H parent hdr b A pl ld sel rest wired (by omega))
    (Specie.Machines.WitnessCond.hpart_of (witOf (selB H b h pl ld sel rest)) wired
      (opFactsB H b h pl ld sel rest))
    (Specie.Machines.WitnessCond.hrel_of (witOf (selB H b h pl ld sel rest)) wired
      (opFactsB H b h pl ld sel rest))
    welds
    ⟨⟨T, segs, h, n, Specie.Machines.WitnessSel.segSpecsOf H b, selB H b h pl ld sel rest, wired,
      pubB H parent hdr b A, Specie.Machines.WitnessSel.txVersionOf (Specie.Machines.WitnessSel.segSpecsOf H b) h b,
      rfl, rfl, opPreds_at_block H b h pl ld sel rest, by omega, hseg, hpadT, rfl, rfl,
      placeRec_at_block H b h pl ld sel rest hcb h19 htx hbr hcb2,
      pubHas2_at_block H parent hdr b A h pl ld sel rest⟩⟩

/-- `ModPremises` at the block's own trace, with the block-derivable conditions removed. -/
theorem modPremises_at_block (T segs h n : Nat)
    (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    {Sig : Type} (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St)
    (hT : Specie.Machines.WrapOf.LinkClear T n)
    (welds : Specie.Machines.PubWeldSat.PubWelds (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (R : Specie.Machines.GateLedger.Residuals (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (canon_main : ∀ r c,
      0 ≤ (tB T segs h n H parent hdr b A pl ld sel rest wired).main r c ∧
      (tB T segs h n H parent hdr b A pl ld sel rest wired).main r c < Specie.Machines.LiftCore.P)
    (pcanon : Specie.Gen.PubOfBlock.PubCanon (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A))
    (hpos : 0 < segs * h)
    (hseg : (Specie.Machines.WitnessSel.segSpecsOf H b).length ≤ segs)
    (hpad : segs * h < (tB T segs h n H parent hdr b A pl ld sel rest wired).T)
    (h19 : 19 ≤ h) (h32 : h ≤ 32)
    (hT18 : (tB T segs h n H parent hdr b A pl ld sel rest wired).T ≤ 262144)
    (derivRest : Specie.Machines.BundlesFromProofs.DerivGatesRest (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (matRest : Specie.Machines.BundlesFromProofs.MatGatesRest (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (accRest : Specie.Machines.BundlesFromProofs.AccGatesRest (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (auth_path_idx : SatModP (tB T segs h n H parent hdr b A pl ld sel rest wired)
      Specie.Extracted.AuthPath.ogc1)
    (lane_mod : Specie.Machines.MsgLaneLift.LaneMod (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (expand_perm_block : Specie.Machines.ExpandLiftRaw.ExpandPermBlock (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (rail_perm_blocks : Specie.Machines.BlockPermLift.RailPermBlocks (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (block_perm_blocks : Specie.Machines.BlockPermLift.BlockPermBlocks (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (block_perm_blocks2 : Specie.Machines.BlockPermLift.BlockPermBlocks2 (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (matured_known : ∀ m ∈ b.matured, ∃ c : Specie.Protocol.Coin, Specie.Protocol.commit H c = m.1)
    (hcb : 1 ≤ b.coinbase.length)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hcb2 : b.coinbase.length ≤ 2) :
    ModPremises (tB T segs h n H parent hdr b A pl ld sel rest wired) segs h
      Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ :=
  Specie.Machines.WitnessComplete.completeness_of_block_sel T segs h n
    (selB H b h pl ld sel rest)
    (Specie.Machines.WitnessSel.otOf (Specie.Machines.WitnessSel.segSpecsOf H b) h)
    (opPreds_at_block H b h pl ld sel rest)
    wired H parent hdr b A (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) rfl
    hT
    (fun r c hc hne => by
      rcases Specie.Machines.HbSplit.bitCols_bool c hc with h1 | rfl | rfl | rfl
      · exact hb_B T segs h n H parent hdr b A pl ld sel rest wired hcb h19 htx hbr hcb2 c h1 r
      · exact (Specie.Gen.WitnessBool.bits_of (selB H b h pl ld sel rest)).b514 r
      · exact (Specie.Gen.WitnessBool.bits_of (selB H b h pl ld sel rest)).b8005 r
      · exact (Specie.Gen.WitnessBool.bits_of (selB H b h pl ld sel rest)).b8030 r)
    (hm3443_B T segs h n H parent hdr b A pl ld sel rest wired hcb h19 htx hbr hcb2) (hgd1_B T segs h n H parent hdr b A pl ld sel rest wired) (hgd2_B T segs h n H parent hdr b A pl ld sel rest wired (by omega)) (hb_B T segs h n H parent hdr b A pl ld sel rest wired hcb h19 htx hbr hcb2) welds
    ⟨⟨T, segs, h, n, Specie.Machines.WitnessSel.segSpecsOf H b, selB H b h pl ld sel rest, wired,
      pubB H parent hdr b A, Specie.Machines.WitnessSel.txVersionOf (Specie.Machines.WitnessSel.segSpecsOf H b) h b,
      rfl, rfl, opPreds_at_block H b h pl ld sel rest, by omega, hseg, hpad, rfl, rfl,
      placeRec_at_block H b h pl ld sel rest hcb h19 htx hbr hcb2,
      pubHas2_at_block H parent hdr b A h pl ld sel rest⟩⟩
    R canon_main pcanon hpos hpad h19 h32 hT18
    (Specie.Machines.BundlesFromProofs.derivGates_of (dischargedB T segs h n H parent hdr b A pl ld sel rest wired hT (by omega) hcb h19 htx hbr hcb2 hseg hpad welds) R derivRest)
    (Specie.Machines.BundlesFromProofs.matGates_of (dischargedB T segs h n H parent hdr b A pl ld sel rest wired hT (by omega) hcb h19 htx hbr hcb2 hseg hpad welds) matRest)
    (Specie.Machines.BundlesFromProofs.accGates_of (dischargedB T segs h n H parent hdr b A pl ld sel rest wired hT (by omega) hcb h19 htx hbr hcb2 hseg hpad welds) R accRest)
    (Specie.Machines.BundlesFromProofs.secAccGates_of (dischargedB T segs h n H parent hdr b A pl ld sel rest wired hT (by omega) hcb h19 htx hbr hcb2 hseg hpad welds) ⟨⟩)
    auth_path_idx lane_mod
    expand_perm_block rail_perm_blocks block_perm_blocks block_perm_blocks2

end Specie.Machines.CompletenessAtBlock
