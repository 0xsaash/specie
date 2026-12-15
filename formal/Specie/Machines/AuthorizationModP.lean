import Specie.Machines.ReleaseFeeDivision
import Specie.Machines.BridgeSuffix
import Specie.Gen.AirColumns
import Specie.Machines.DerivedRanges
import Specie.Machines.MaturationGates
import Specie.Machines.AccumulatorRanges
import Specie.Machines.LiftRailSeeds

import Specie.Gen.LiftSlfHost
import Specie.Gen.LiftHeadCounts
import Specie.Gen.LiftChangeWord
import Specie.Gen.LiftW0Mux
import Specie.Gen.LiftSloSeg
import Specie.Gen.LiftSlastOut
import Specie.Gen.LiftTxVersion
import Specie.Gen.LiftOpSelectors
import Specie.Gen.LiftPaddingTail
import Specie.Gen.LiftBlockLoad
import Specie.Gen.LiftAnyDel
import Specie.Gen.LiftLockContent
import Specie.Gen.LiftFeeCeilFull
import Specie.Gen.LiftExpiryFull
import Specie.Gen.LiftOpStructure
import Specie.Gen.LiftDigFold
import Specie.Gen.LiftBridgeWelds
import Specie.Gen.LiftStateRail
import Specie.Machines.BridgeFields
import Specie.Machines.HeadFields
import Specie.Gen.LiftAuthSeam
import Specie.Gen.LiftSalt
import Specie.Gen.LiftCap
import Specie.Gen.LiftAmount
import Specie.Gen.LiftOpDigest
import Specie.Machines.BlockPermLift
import Specie.Machines.ExpandLiftRaw
import Specie.Gen.LiftPlacement
import Specie.Gen.LiftFloor
import Specie.Gen.ExtractedLockFloor
import Specie.Gen.ExtractedCoinbaseCarry
import Specie.Gen.LiftSecDiv
import Specie.Gen.LiftLockFloor
import Specie.Gen.LiftBridgeOpDigest
import Specie.Gen.LiftAcbBind
import Specie.Gen.LiftEmission
import Specie.Gen.LiftFeeDeriv
import Specie.Gen.LiftTxSums
import Specie.Gen.LiftCons
import Specie.Gen.LiftMerkleRails
import Specie.Gen.LiftGrouping
import Specie.Gen.LiftBatchMsg
import Specie.Gen.LiftAuthPath
import Specie.Gen.LiftSig
import Specie.Machines.ReleaseFeeSum
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Field-level authorization wrappers. The three transaction authorization chains (spend, lock,
register) and the signed head fields are restated over modular constraint satisfaction: every
gate the chains consume is zero mod p on every row, which is what a verified STARK of the deployed
AIR yields. The remaining premises are canonical cells, the preprocessed layout, the exact-fill
terminal condition, the height bound, and Poseidon2 and lane faithfulness. No integer-gate premise
remains: booleanity, derived ranges and each region's integer form are lifted from the modular
gates, and the consumers' premise structures are assembled from those.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace Specie.AuthModP

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Machines.LiftCore Specie.Machines.LockAuth
variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- The 12 `RIGHTB` selector-mux gates of the op-digest region, which the generator cannot lift. -/
def rightbGates : List Gate := [Specie.Extracted.OpDigest.ogc48, Specie.Extracted.OpDigest.ogc49, Specie.Extracted.OpDigest.ogc50, Specie.Extracted.OpDigest.ogc51, Specie.Extracted.OpDigest.ogc52, Specie.Extracted.OpDigest.ogc53, Specie.Extracted.OpDigest.ogc54, Specie.Extracted.OpDigest.ogc55, Specie.Extracted.OpDigest.ogc56, Specie.Extracted.OpDigest.ogc57, Specie.Extracted.OpDigest.ogc58, Specie.Extracted.OpDigest.ogc59]

/-- Modular premise bundle: what a verified STARK yields plus structural and hash premises. -/
structure ModPremises (t : Trace) (segs h : Nat) (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word) : Prop where
  canon : CanonCells t
  layout : Layout segs h t.pp
  hpos : 0 < segs * h
  hpad : segs * h < t.T
  h19 : 19 ≤ h
  h32 : h ≤ 32
  hT18 : t.T ≤ 262144
  bools : ∀ c, c ∈ boolColsList → SatModP t (bgate c)
  deriv : Specie.Machines.DerivedRanges.DerivGates t
  mat_gates : Specie.Machines.MaturationGates.MatGates t
  salt_gates : SatAllModP t Specie.Gen.LiftSalt.gates
  salt1_gates : SatAllModP t Specie.Machines.MaturationGates.salt1Gates
  cap_gates : SatAllModP t Specie.Gen.LiftCap.gates
  amount_gates : SatAllModP t Specie.Gen.LiftAmount.gates
  opdigest_gates : SatAllModP t Specie.Gen.LiftOpDigest.gates
  rightb_gates : SatAllModP t rightbGates
  release_gross_gates : SatAllModP t [Specie.Extracted.ReleaseFeeAccum.ogc5, Specie.Extracted.ReleaseFeeAccum.ogc6]
  release_fee_range_gates : SatAllModP t Specie.Machines.ReleaseFeeRanges.rangeGates
  release_pricing_gates : SatAllModP t Specie.Machines.ReleaseFeeDivision.pricingGates
  bridge_suffix_gates : SatAllModP t Specie.Machines.BridgeSuffix.gates
  placement_gates : SatAllModP t Specie.Gen.LiftPlacement.gates
  floor_gates : SatAllModP t Specie.Gen.LiftFloor.gates
  floor_cmp : SatAllModP t [Specie.Extracted.Floor.ogc4, Specie.Extracted.Floor.ogc5]
  lock_floor_cmp : SatAllModP t [Specie.Extracted.LockFloor.ogc0, Specie.Extracted.LockFloor.ogc1]
  lock_floor_gates : SatAllModP t Specie.Gen.LiftLockFloor.gates
  bridge_opdigest_gates : SatAllModP t Specie.Gen.LiftBridgeOpDigest.gates
  acb_bind_gates : SatAllModP t Specie.Gen.LiftAcbBind.gates
  acb_cmp : SatAllModP t [Specie.Extracted.AcbBind.ogc4, Specie.Extracted.AcbBind.ogc5]
  sec_div : SatAllModP t Specie.Gen.LiftSecDiv.gates
  acc_gates : Specie.Machines.AccumulatorRanges.AccGates t
  sec_acc_gates : Specie.Machines.AccumulatorRanges.SecAccGates t
  carry_bools : SatAllModP t [Specie.Extracted.CoinbaseCarry.ogc0, Specie.Extracted.CoinbaseCarry.ogc1,
    Specie.Extracted.CoinbaseCarry.ogc2, Specie.Extracted.CoinbaseCarry.ogc3,
    Specie.Extracted.CoinbaseCarry.ogc4, Specie.Extracted.CoinbaseCarry.ogc5,
    Specie.Extracted.CoinbaseCarry.ogc6, Specie.Extracted.CoinbaseCarry.ogc7,
    Specie.Extracted.CoinbaseCarry.ogc8, Specie.Extracted.CoinbaseCarry.ogc9,
    Specie.Extracted.CoinbaseCarry.ogc10, Specie.Extracted.CoinbaseCarry.ogc11]
  emission_gates : SatAllModP t Specie.Gen.LiftEmission.gates
  emission_cmp : SatAllModP t [Specie.Extracted.Emission.ogc2, Specie.Extracted.Emission.ogc3,
                               Specie.Extracted.Emission.ogc4, Specie.Extracted.Emission.ogc32,
                               Specie.Extracted.Emission.ogc33]
  fee_deriv_gates : SatAllModP t Specie.Gen.LiftFeeDeriv.gates
  tx_sums_gates : SatAllModP t Specie.Gen.LiftTxSums.gates
  cons_gates : SatAllModP t Specie.Gen.LiftCons.gates
  merkle_rails_gates : SatAllModP t Specie.Gen.LiftMerkleRails.gates
  grouping_gates : SatAllModP t Specie.Gen.LiftGrouping.gates
  batch_msg_gates : SatAllModP t Specie.Gen.LiftBatchMsg.gates
  auth_path_gates : SatAllModP t Specie.Gen.LiftAuthPath.gates
  sig_gates : SatAllModP t Specie.Gen.LiftSig.gates
  auth_path_idx : SatModP t Specie.Extracted.AuthPath.ogc1

  slf_host : SatAllModP t Specie.Gen.LiftSlfHost.gates
  head_counts : SatAllModP t Specie.Gen.LiftHeadCounts.gates
  change_word : SatAllModP t Specie.Gen.LiftChangeWord.gates
  w0_mux : SatAllModP t Specie.Gen.LiftW0Mux.gates
  slo_seg : SatAllModP t Specie.Gen.LiftSloSeg.gates
  slastout : SatAllModP t Specie.Gen.LiftSlastOut.gates
  tx_version : SatAllModP t Specie.Gen.LiftTxVersion.gates
  op_selectors : SatAllModP t Specie.Gen.LiftOpSelectors.gates
  padding_tail : SatAllModP t Specie.Gen.LiftPaddingTail.gates
  anydel : SatAllModP t Specie.Gen.LiftAnyDel.gates
  block_load : SatAllModP t Specie.Gen.LiftBlockLoad.gates
  lock_content : SatAllModP t Specie.Gen.LiftLockContent.gates
  fee_ceiling : SatAllModP t Specie.Gen.LiftFeeCeilFull.gates
  fee_ceiling_unlifted : SatAllModP t Specie.Machines.FeeCeilingSumLift.unliftedGates
  expiry : SatAllModP t Specie.Gen.LiftExpiryFull.gates
  op_structure : SatAllModP t Specie.Gen.LiftOpStructure.gates
  dig_fold : SatAllModP t Specie.Gen.LiftDigFold.gates
  bridge_welds : SatAllModP t Specie.Gen.LiftBridgeWelds.gates
  state_rail : SatAllModP t Specie.Gen.LiftStateRail.gates
  state_rail_mux : SatAllModP t Specie.Gen.LiftStateRail.gatesOn2
  rail_seeds : SatAllModP t Specie.Machines.LiftRailSeeds.gates
  auth_seam : SatAllModP t Specie.Gen.LiftAuthSeam.gates
  lane_mod : Specie.Machines.MsgLaneLift.LaneMod t
  expand_perm_block : Specie.Machines.ExpandLiftRaw.ExpandPermBlock t
  hEZ : E = Specie.Machines.ExpandLiftRaw.EZ
  rail_perm_blocks : Specie.Machines.BlockPermLift.RailPermBlocks t
  block_perm_blocks : Specie.Machines.BlockPermLift.BlockPermBlocks t
  block_perm_blocks2 : Specie.Machines.BlockPermLift.BlockPermBlocks2 t
  hPZ : P = Specie.Poseidon2.PZ

/-- The proof-system height bound, implied by the trace-length bound of the bundle. -/
theorem ModPremises.hH {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) : t.T ≤ 1073741824 := le_trans M.hT18 (by norm_num)

theorem SatAll.of_sub {big small : List Gate} (H : SatAll t big) (hs : ∀ g, g ∈ small → g ∈ big) : SatAll t small :=
  fun g hg => H g (hs g hg)
theorem SatAllOn.of_sub {big small : List Gate} {c : Nat} (H : SatAllOn t big c) (hs : ∀ g, g ∈ small → g ∈ big) : SatAllOn t small c :=
  fun g hg => H g (hs g hg)


theorem hT (M : ModPremises t segs h E P) : segs * h ≤ t.T := le_of_lt M.hpad
theorem canon (M : ModPremises t segs h E P) : Canon t := canon_of_layout M.canon M.layout
theorem bools (M : ModPremises t segs h E P) : Bools t := bools_of_modp (canon M) M.bools
theorem dranges (M : ModPremises t segs h E P) : DRanges t :=
  Specie.Machines.DerivedRanges.derived (canon M) (bools M) M.layout M.deriv M.hpos (hT M) M.hH (Specie.Machines.DerivedRanges.terminal_of_padded M.layout M.hpad)
    (by have := M.h19; omega) M.h32 M.hpad M.h19 M.hT18

/-- The segment count is at most 13797, from the class bound alone. -/
theorem segs_le_class (M : ModPremises t segs h E P) : (segs : Int) ≤ 13797 := by
  have h1 := M.hpad; have h2 := M.hT18; have h3 := M.h19
  have hm : segs * 19 ≤ segs * h := Nat.mul_le_mul (le_refl segs) h3
  have : segs ≤ 13797 := by omega
  exact_mod_cast this

/-- Range of the release accumulator, in the shape the emission lift consumes. -/
theorem relacc_rng (M : ModPremises t segs h E P) :
    ∀ r, r < t.T → 0 ≤ t.main r c_BFN_COL_HI ∧ t.main r c_BFN_COL_HI ≤ (segs : Int) := by
  intro r hr
  obtain ⟨h1, _, h3⟩ := Specie.Machines.AccumulatorRanges.relacc_range (canon M) (bools M) M.layout M.acc_gates
    (by have := segs_le_class M; omega) r hr
  exact ⟨h1, h3⟩

/-- Range of the security-fee accumulator's low limb. -/
theorem secacc_lo_rng (M : ModPremises t segs h E P) :
    ∀ r, r < t.T → 0 ≤ t.main r c_ASEC ∧ t.main r c_ASEC ≤ 65535 * (segs : Int) :=
  Specie.Machines.AccumulatorRanges.secacc_lo_range (canon M) (bools M) (dranges M) M.layout M.sec_acc_gates
    (by have := segs_le_class M; omega)

/-- Range of the security-fee accumulator's high limb. -/
theorem secacc_hi_rng (M : ModPremises t segs h E P) :
    ∀ r, r < t.T → 0 ≤ t.main r c_ASEC_1 ∧ t.main r c_ASEC_1 ≤ 65535 * (segs : Int) :=
  Specie.Machines.AccumulatorRanges.secacc_hi_range (canon M) (bools M) (dranges M) M.layout M.sec_acc_gates
    (by have := segs_le_class M; omega)

-- The accumulator gates are an explicit argument, not a `ModPremises` field: adding a field
-- would strengthen the block-validity interface shared by every caller.
/-- Assembles the accumulator premises from `ModPremises` plus the accumulator gates. -/
theorem acc_premises (M : ModPremises t segs h E P) (G : Specie.Machines.AccumulatorRanges.AccGates t)
    (h32' : 32 ≤ h) (hsegs2 : 2 ≤ segs) :
    Specie.Machines.AccumulatorRanges.AccPremises t segs h :=
  { canon := canon M, bools := bools M, dranges := dranges M, layout := M.layout,
    gates := G, hpad := M.hpad, hT18 := M.hT18, h32' := h32', hsegs2 := hsegs2 }

theorem sat_slf_host (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftSlfHost.gates := Specie.Gen.LiftSlfHost.lift_all (canon M) (bools M) (dranges M) M.slf_host
theorem sat_sec_div (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftSecDiv.gates := Specie.Gen.LiftSecDiv.lift_all (canon M) (bools M) (dranges M) M.sec_div
theorem sat_head_counts (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftHeadCounts.gates := Specie.Gen.LiftHeadCounts.lift_all (canon M) (bools M) (dranges M) M.head_counts
theorem sat_change_word (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftChangeWord.gates := Specie.Gen.LiftChangeWord.lift_all (canon M) (bools M) (dranges M) M.change_word
theorem sat_w0_mux (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftW0Mux.gates := Specie.Gen.LiftW0Mux.lift_all (canon M) (bools M) (dranges M) M.w0_mux
theorem sat_slo_seg (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftSloSeg.gates := Specie.Gen.LiftSloSeg.lift_all (canon M) (bools M) (dranges M) M.slo_seg
theorem sat_slastout (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftSlastOut.gates := Specie.Gen.LiftSlastOut.lift_all (canon M) (bools M) (dranges M) M.slastout
theorem sat_tx_version (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftTxVersion.gates := Specie.Gen.LiftTxVersion.lift_all (canon M) (bools M) (dranges M) M.tx_version
theorem sat_op_selectors (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftOpSelectors.gates := Specie.Gen.LiftOpSelectors.lift_all (canon M) (bools M) (dranges M) M.op_selectors
/-- The three op-selector booleanity gates, two lifted and one taken directly from `Bools`. -/
theorem sat_op_bools (M : ModPremises t segs h E P) :
    SatAll t [Specie.Extracted.OpSelectors.ogc2, Specie.Extracted.OpSelectors.ogc8,
              Specie.Extracted.OpSelectors.ogc14] := by
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact sat_op_selectors M _ (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])
  · exact sat_op_selectors M _ (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])
  · exact fun r hr => by
      rcases (bools M).b 4376 (by decide) r hr with h | h <;>
        simp [Specie.Extracted.OpSelectors.ogc14, h]
/-- The two direct op-selector gates, lifted from mod p to the integers. -/
theorem sat_op_selectors_direct (M : ModPremises t segs h E P) :
    SatAll t [Specie.Extracted.OpSelectors.ogc6, Specie.Extracted.OpSelectors.ogc11] := by
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · intro r hr
    have hm := M.deriv.icm1 r hr
    simp only [Specie.Machines.DerivedRanges.g_icm1, Specie.Extracted.OpSelectors.ogc6] at hm ⊢
    have hc := (canon M).main r 2958
    have hp1 := (canon M).pp01 r 1 (by simp [pp01Cols])
    have hb := (bools M).b 2955 (by decide) r hr
    refine lift1 (canon M).prime hm ?_
    rcases hp1 with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2] <;> omega
  · intro r hr
    have hm := M.deriv.rel_ins r hr
    simp only [Specie.Machines.DerivedRanges.g_rel_ins, Specie.Extracted.OpSelectors.ogc11] at hm ⊢
    have hb1 := (bools M).b 4375 (by decide) r hr
    have hb2 := (bools M).b 2955 (by decide) r hr
    refine lift1 (canon M).prime hm ?_
    rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rw [h1, h2] <;> omega

theorem sat_padding_tail (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftPaddingTail.gates := Specie.Gen.LiftPaddingTail.lift_all (canon M) (bools M) (dranges M) M.padding_tail
/-- Faithfulness of the lock, digest, change-word and message-fold permutations, derived. -/
theorem perm_lock (M : ModPremises t segs h E P) : Specie.Machines.LockAuth.PermFaithful t P := by
  rw [M.hPZ]; exact Specie.Machines.BlockPermLift.lock_perm_of_blocks M.canon M.block_perm_blocks
theorem perm_dig (M : ModPremises t segs h E P) : Specie.Machines.DigFold.DigPermFaithful t P := by
  rw [M.hPZ]; exact Specie.Machines.BlockPermLift.dig_perm_of_blocks M.canon M.block_perm_blocks
theorem perm_cw (M : ModPremises t segs h E P) : V1.CwPermFaithful t P := by
  rw [M.hPZ]; exact Specie.Machines.BlockPermLift.cw_perm_of_blocks M.canon M.block_perm_blocks
theorem perm_mfold (M : ModPremises t segs h E P) : Specie.Machines.MsgLane.MFoldFaithful t P := by
  rw [M.hPZ]; exact Specie.Machines.BlockPermLift.mfold_perm_of_blocks M.canon M.block_perm_blocks

theorem perm_rprev (M : ModPremises t segs h E P) : Specie.Machines.RprevRail.RpPermFaithful t P := by
  rw [M.hPZ]; exact Specie.Machines.BlockPermLift.rprev_perm_of_blocks M.canon M.block_perm_blocks2
/-- Faithfulness of the message expansion, derived. -/
theorem perm_expand (M : ModPremises t segs h E P) : Specie.Machines.MsgLane.ExpandFaithful t E := by
  rw [M.hEZ]; exact Specie.Machines.ExpandLiftRaw.expand_of_blocks M.canon M.expand_perm_block
theorem perm_op (M : ModPremises t segs h E P) : Specie.Machines.OpDigest.OpPermFaithful t P := by
  rw [M.hPZ]; exact Specie.Machines.BlockPermLift.op_perm_of_blocks M.canon M.block_perm_blocks2
theorem perm_bd (M : ModPremises t segs h E P) : Specie.Machines.BridgeOpFold.BdPermFaithful t P := by
  rw [M.hPZ]; exact Specie.Machines.BlockPermLift.bd_perm_of_blocks M.canon M.block_perm_blocks2

/-- Faithfulness of the state rail's permutations, derived from the blocks' equations. -/
theorem perm_rail (M : ModPremises t segs h E P) : Specie.Machines.StateRail.RailPermFaithful t P := by
  rw [M.hPZ]; exact Specie.Machines.BlockPermLift.rail_perm_of_blocks M.canon M.rail_perm_blocks

theorem sat_salt (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftSalt.gates := Specie.Gen.LiftSalt.lift_all (canon M) (bools M) (dranges M) M.salt_gates
theorem sat_cap (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftCap.gates := Specie.Gen.LiftCap.lift_all (canon M) (bools M) (dranges M) M.cap_gates
theorem sat_amount (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftAmount.gates := Specie.Gen.LiftAmount.lift_all (canon M) (bools M) (dranges M) M.amount_gates
theorem sat_opdigest (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftOpDigest.gates := Specie.Gen.LiftOpDigest.lift_all (canon M) (bools M) (dranges M) M.opdigest_gates
theorem sat_placement (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftPlacement.gates := Specie.Gen.LiftPlacement.lift_all (canon M) (bools M) (dranges M) M.placement_gates
theorem sat_floor (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftFloor.gates := Specie.Gen.LiftFloor.lift_all (canon M) (bools M) (dranges M) M.floor_gates
theorem sat_lock_floor (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftLockFloor.gates := Specie.Gen.LiftLockFloor.lift_all (canon M) (bools M) (dranges M) M.lock_floor_gates
theorem sat_bridge_opdigest (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftBridgeOpDigest.gates := Specie.Gen.LiftBridgeOpDigest.lift_all (canon M) (bools M) (dranges M) M.bridge_opdigest_gates
theorem sat_acb_bind (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftAcbBind.gates := Specie.Gen.LiftAcbBind.lift_all (canon M) (bools M) (dranges M) M.acb_bind_gates
theorem sat_emission (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftEmission.gates := Specie.Gen.LiftEmission.lift_all (canon M) (bools M) (dranges M) M.emission_gates
theorem sat_fee_deriv (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftFeeDeriv.gates := Specie.Gen.LiftFeeDeriv.lift_all (canon M) (bools M) (dranges M) M.fee_deriv_gates
theorem sat_tx_sums (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftTxSums.gates := Specie.Gen.LiftTxSums.lift_all (canon M) (bools M) (dranges M) M.tx_sums_gates
theorem sat_cons (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftCons.gates := Specie.Gen.LiftCons.lift_all (canon M) (bools M) (dranges M) M.cons_gates
theorem sat_merkle_rails (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftMerkleRails.gates := Specie.Gen.LiftMerkleRails.lift_all (canon M) (bools M) (dranges M) M.merkle_rails_gates
theorem sat_grouping (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftGrouping.gates := Specie.Gen.LiftGrouping.lift_all (canon M) (bools M) (dranges M) M.grouping_gates
theorem sat_anydel (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftAnyDel.gates := Specie.Gen.LiftAnyDel.lift_all (canon M) (bools M) (dranges M) M.anydel
theorem sat_lock_content (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftLockContent.gates := Specie.Gen.LiftLockContent.lift_all (canon M) (bools M) (dranges M) M.lock_content
theorem sat_fee_ceiling (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftFeeCeilFull.gates := Specie.Gen.LiftFeeCeilFull.lift_all (canon M) (bools M) (dranges M) M.fee_ceiling
theorem sat_expiry (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftExpiryFull.gates := Specie.Gen.LiftExpiryFull.lift_all (canon M) (bools M) (dranges M) M.expiry
theorem sat_op_structure (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftOpStructure.gates := Specie.Gen.LiftOpStructure.lift_all (canon M) (bools M) (dranges M) M.op_structure
theorem sat_dig_fold (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftDigFold.gates := Specie.Gen.LiftDigFold.lift_all (canon M) (bools M) (dranges M) M.dig_fold
theorem sat_bridge_welds (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftBridgeWelds.gates := Specie.Gen.LiftBridgeWelds.lift_all (canon M) (bools M) (dranges M) M.bridge_welds
theorem sat_state_rail (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftStateRail.gates := Specie.Gen.LiftStateRail.lift_all (canon M) (bools M) (dranges M) M.state_rail
theorem sat_auth_seam (M : ModPremises t segs h E P) : SatAll t Specie.Gen.LiftAuthSeam.gates := Specie.Gen.LiftAuthSeam.lift_all (canon M) (bools M) (dranges M) M.auth_seam
theorem sat_state_rail_mux (M : ModPremises t segs h E P) : SatAllOn t Specie.Gen.LiftStateRail.gatesOn2 2 := Specie.Gen.LiftStateRail.liftOn2 (canon M) (bools M) (dranges M) M.state_rail_mux
theorem seed_facts (M : ModPremises t segs h E P) : Specie.Machines.LiftRailSeeds.SeedFacts t :=
  ⟨sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])⟩
theorem sat_rail_seeds (M : ModPremises t segs h E P) : SatAll t Specie.Machines.LiftRailSeeds.gates :=
  Specie.Machines.LiftRailSeeds.lift_all M.layout (canon M) (bools M) (dranges M) (seed_facts M) M.rail_seeds

theorem parseSat (M : ModPremises t segs h E P) : Specie.Machines.TxParse.ParseSat t :=
  ⟨SatAll.of_sub (sat_op_structure M) (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), SatAll.of_sub (sat_op_structure M) (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])⟩
theorem pinSat (M : ModPremises t segs h E P) : Specie.Machines.TxParse.PinSat t :=
  ⟨sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])⟩
theorem hostSat (M : ModPremises t segs h E P) : SlfOwn.HostSat t :=
  ⟨sat_slf_host M _ (by simp [Specie.Gen.LiftSlfHost.gates, Specie.Gen.LiftSlfHost.gates0]), sat_slf_host M _ (by simp [Specie.Gen.LiftSlfHost.gates, Specie.Gen.LiftSlfHost.gates0]), sat_slf_host M _ (by simp [Specie.Gen.LiftSlfHost.gates, Specie.Gen.LiftSlfHost.gates0]),
   sat_slf_host M _ (by simp [Specie.Gen.LiftSlfHost.gates, Specie.Gen.LiftSlfHost.gates0]), sat_slf_host M _ (by simp [Specie.Gen.LiftSlfHost.gates, Specie.Gen.LiftSlfHost.gates0]),
   sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]), sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2]),
   sat_tx_version M _ (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0])⟩
theorem v1Sat (M : ModPremises t segs h E P) : V1.V1Sat t :=
  ⟨sat_tx_version M _ (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]), sat_tx_version M _ (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]), sat_tx_version M _ (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]),
   sat_tx_version M _ (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]), sat_tx_version M _ (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]), sat_tx_version M _ (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]),
   sat_tx_version M _ (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]), sat_tx_version M _ (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]),
   sat_slastout M _ (by simp [Specie.Gen.LiftSlastOut.gates, Specie.Gen.LiftSlastOut.gates0, Specie.Gen.LiftSlastOut.gates1]), sat_slastout M _ (by simp [Specie.Gen.LiftSlastOut.gates, Specie.Gen.LiftSlastOut.gates0, Specie.Gen.LiftSlastOut.gates1]), sat_slastout M _ (by simp [Specie.Gen.LiftSlastOut.gates, Specie.Gen.LiftSlastOut.gates0, Specie.Gen.LiftSlastOut.gates1]),
   SatAll.of_sub (sat_slastout M) (by simp [Specie.Gen.LiftSlastOut.gates, Specie.Gen.LiftSlastOut.gates0, Specie.Gen.LiftSlastOut.gates1]), SatAll.of_sub (sat_slastout M) (by simp [Specie.Gen.LiftSlastOut.gates, Specie.Gen.LiftSlastOut.gates0, Specie.Gen.LiftSlastOut.gates1])⟩
theorem railSat (M : ModPremises t segs h E P) : Specie.Machines.StateRail.RailSat t :=
  ⟨SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]), SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]),
   SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]), SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]),
   SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]), SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]),
   SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]),
   SatAllOn.of_sub (sat_state_rail_mux M) (by simp [Specie.Gen.LiftStateRail.gatesOn2, Specie.Gen.LiftStateRail.gatesOn2_0, Specie.Gen.LiftStateRail.gatesOn2_1, Specie.Gen.LiftStateRail.gatesOn2_2]), SatAllOn.of_sub (sat_state_rail_mux M) (by simp [Specie.Gen.LiftStateRail.gatesOn2, Specie.Gen.LiftStateRail.gatesOn2_0, Specie.Gen.LiftStateRail.gatesOn2_1, Specie.Gen.LiftStateRail.gatesOn2_2]),
   SatAllOn.of_sub (sat_state_rail_mux M) (by simp [Specie.Gen.LiftStateRail.gatesOn2, Specie.Gen.LiftStateRail.gatesOn2_0, Specie.Gen.LiftStateRail.gatesOn2_1, Specie.Gen.LiftStateRail.gatesOn2_2]), SatAllOn.of_sub (sat_state_rail_mux M) (by simp [Specie.Gen.LiftStateRail.gatesOn2, Specie.Gen.LiftStateRail.gatesOn2_0, Specie.Gen.LiftStateRail.gatesOn2_1, Specie.Gen.LiftStateRail.gatesOn2_2]),
   SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]), SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]),
   SatAll.of_sub (sat_state_rail M) (by simp [Specie.Gen.LiftStateRail.gates, Specie.Gen.LiftStateRail.gates0, Specie.Gen.LiftStateRail.gates1, Specie.Gen.LiftStateRail.gates2, Specie.Gen.LiftStateRail.gates3, Specie.Gen.LiftStateRail.gates4, Specie.Gen.LiftStateRail.gates5, Specie.Gen.LiftStateRail.gates6, Specie.Gen.LiftStateRail.gates7]), SatAll.of_sub (sat_rail_seeds M) (by simp [Specie.Machines.LiftRailSeeds.gates])⟩
theorem laneCanon (M : ModPremises t segs h E P) : Specie.Machines.MsgLaneLift.LaneCanon t :=
  ⟨M.canon.main, fun r c hc => (canon M).pp01 r c (by simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide),
   fun r hr => (Specie.Machines.DerivedRanges.stxs_eq (canon M) (bools M) M.deriv r hr).2, fun r _ => (canon M).pp01 r 0 (by decide)⟩
theorem premises (M : ModPremises t segs h E P) : Specie.Machines.LockAuthorization.Premises t segs h E P :=
  ⟨M.layout, M.h19, hT M,
   SatAll.of_sub (sat_tx_version M) (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]), sat_w0_mux M _ (by simp [Specie.Gen.LiftW0Mux.gates, Specie.Gen.LiftW0Mux.gates0]),
   SatAll.of_sub (sat_lock_content M) (by simp [Specie.Gen.LiftLockContent.gates, Specie.Gen.LiftLockContent.gates0, Specie.Gen.LiftLockContent.gates1, Specie.Gen.LiftLockContent.gates2, Specie.Gen.LiftLockContent.gates3]), SatAll.of_sub (sat_slo_seg M) (by simp [Specie.Gen.LiftSloSeg.gates, Specie.Gen.LiftSloSeg.gates0]),
   SatAll.of_sub (sat_slastout M) (by simp [Specie.Gen.LiftSlastOut.gates, Specie.Gen.LiftSlastOut.gates0, Specie.Gen.LiftSlastOut.gates1]), sat_op_bools M,
   sat_padding_tail M _ (by simp [Specie.Gen.LiftPaddingTail.gates, Specie.Gen.LiftPaddingTail.gates0]), SatAll.of_sub (sat_bridge_welds M) (by simp [Specie.Machines.LockAuth.bridgeGates, Specie.Gen.LiftBridgeWelds.gates, Specie.Gen.LiftBridgeWelds.gates0, Specie.Gen.LiftBridgeWelds.gates1, Specie.Gen.LiftBridgeWelds.gates2, Specie.Gen.LiftBridgeWelds.gates3, Specie.Gen.LiftBridgeWelds.gates4]),
   SatAll.of_sub (sat_dig_fold M) (by simp [Specie.Machines.DigFold.digGates, Specie.Gen.LiftDigFold.gates, Specie.Gen.LiftDigFold.gates0, Specie.Gen.LiftDigFold.gates1, Specie.Gen.LiftDigFold.gates2]), sat_anydel M _ (by simp [Specie.Gen.LiftAnyDel.gates, Specie.Gen.LiftAnyDel.gates0]),
   M.lane_mod, laneCanon M, M.canon.prime, (perm_lock M), (perm_dig M), (perm_expand M), (perm_mfold M),
   fun f hf => (bools M).b 4379 (by decide) f hf,
   fun f hf => by
     have p := b01_range ((canon M).pp01 f 1 (by decide)); have d := b01_range ((bools M).b 2954 (by decide) f hf)
     have o := b01_range ((dranges M).b01 2959 (by decide) f hf); have a := b01_range ((dranges M).b01 2961 (by decide) f hf)
     have := mul_nonneg o.1 a.1; have := add_nonneg d.1 this; exact mul_nonneg p.1 this⟩
theorem sat_w0 (M : ModPremises t segs h E P) : SatAll t V1.w0Gates := SatAll.of_sub (sat_w0_mux M) (by simp [V1.w0Gates, Specie.Gen.LiftW0Mux.gates, Specie.Gen.LiftW0Mux.gates0])
theorem sat_cw (M : ModPremises t segs h E P) : SatAll t V1.cwGates := SatAll.of_sub (sat_change_word M) (by simp [V1.cwGates, Specie.Gen.LiftChangeWord.gates, Specie.Gen.LiftChangeWord.gates0])
theorem sat_hc (M : ModPremises t segs h E P) : SatAll t Head.hcGates := SatAll.of_sub (sat_head_counts M) (by simp [Head.hcGates, Specie.Gen.LiftHeadCounts.gates, Specie.Gen.LiftHeadCounts.gates0])
theorem sat_fc (M : ModPremises t segs h E P) : SatAll t Head.fcCarryGates := SatAll.of_sub (sat_fee_ceiling M) (by simp [Head.fcCarryGates, Specie.Gen.LiftFeeCeilFull.gates, Specie.Gen.LiftFeeCeilFull.gates0, Specie.Gen.LiftFeeCeilFull.gates1])

/-- The five gates the fee ceiling consumes, mod p. -/
theorem satmodp_fc_ceil (M : ModPremises t segs h E P) : SatAllModP t Specie.Machines.FeeCeilingSumLift.ceilGates := by
  intro g hg
  simp only [Specie.Machines.FeeCeilingSumLift.ceilGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact M.fee_ceiling_unlifted _ (by simp [Specie.Machines.FeeCeilingSumLift.unliftedGates])
  · exact M.fee_ceiling_unlifted _ (by simp [Specie.Machines.FeeCeilingSumLift.unliftedGates])
  · exact Specie.Machines.FeeCeilingSumLift.satModP_of_sat (sat_fee_ceiling M _ (by simp [Specie.Gen.LiftFeeCeilFull.gates, Specie.Gen.LiftFeeCeilFull.gates0, Specie.Gen.LiftFeeCeilFull.gates1]))
  · exact M.fee_ceiling_unlifted _ (by simp [Specie.Machines.FeeCeilingSumLift.unliftedGates])
  · exact Specie.Machines.FeeCeilingSumLift.satModP_of_sat (sat_fee_ceiling M _ (by simp [Specie.Gen.LiftFeeCeilFull.gates, Specie.Gen.LiftFeeCeilFull.gates0, Specie.Gen.LiftFeeCeilFull.gates1]))
theorem sat_fdb (M : ModPremises t segs h E P) : SatAll t Head.fdbGates := SatAll.of_sub (sat_fee_ceiling M) (by simp [Head.fdbGates, Specie.Gen.LiftFeeCeilFull.gates, Specie.Gen.LiftFeeCeilFull.gates0, Specie.Gen.LiftFeeCeilFull.gates1])
theorem sat_ex (M : ModPremises t segs h E P) : SatAll t Head.exGates := SatAll.of_sub (sat_expiry M) (by simp [Head.exGates, Specie.Gen.LiftExpiryFull.gates, Specie.Gen.LiftExpiryFull.gates0, Specie.Gen.LiftExpiryFull.gates1])
theorem sat_edb (M : ModPremises t segs h E P) : SatAll t Head.edbGates := SatAll.of_sub (sat_expiry M) (by simp [Head.edbGates, Specie.Gen.LiftExpiryFull.gates, Specie.Gen.LiftExpiryFull.gates0, Specie.Gen.LiftExpiryFull.gates1])
theorem sat_htx (M : ModPremises t segs h E P) : SatAll t [Specie.Extracted.TxVersion.ogc53, Specie.Extracted.TxVersion.ogc72] := SatAll.of_sub (sat_tx_version M) (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0])

/-- Spend authorization from modular satisfaction. -/
theorem v1_authorized_modp (M : ModPremises t segs h E P) (h3 : 3 ≤ h) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (hjeT : (je + 1) * h < t.T) :
    let r0 := j0 * h; let a := j0 * h + 1; let s := je * h
    word t r0 1520 = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i))))
    ∧ (∀ j, j0 ≤ j → j < je →
        word t (j * h + 1) 3431 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
        ∧ word t (j * h + 1) 263 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12))
    ∧ word t (s + 1) 3431 = P (P Specie.Machines.LockAuth.lastOutW (word t s 12)) (word t (s + 1) 12)
    ∧ word t (s + 1) 263 = P (P (word t s 0) (word t s 12)) (word t (s + 1) 12)
    ∧ (∀ r, a ≤ r → r ≤ (je + 1) * h - 1 → t.main r c_SLKTX = 0 ∧ t.main r c_SRGTX = 0) ∧ t.main ((je + 1) * h - 1) 2963 = 1 :=
  V1.v1_authorized_fields (premises M) (parseSat M) (pinSat M) (v1Sat M) (hostSat M) (sat_w0 M) (sat_cw M) (perm_cw M) (perm_rail M) (railSat M) h3 Sh hje hjeT

/-- Spend authorization from a spend transaction end; the window shape is derived. -/
theorem v1_authorized_modp_of_end (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (je : Nat) (hje : (je + 1) * h ≤ segs * h)
    (hend : t.main ((je + 1) * h - 1) 2963 = 1) (hlk : t.main ((je + 1) * h - 1) 4378 = 0) (hrg : t.main ((je + 1) * h - 1) 4380 = 0) :
    ∃ j0 jd, V1.ShapeV1 t h j0 jd je ∧
      (let r0 := j0 * h; let a := j0 * h + 1; let s := je * h
       word t r0 1520 = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i))))
       ∧ (∀ j, j0 ≤ j → j < je →
           word t (j * h + 1) 3431 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
           ∧ word t (j * h + 1) 263 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12))
       ∧ word t (s + 1) 3431 = P (P Specie.Machines.LockAuth.lastOutW (word t s 12)) (word t (s + 1) 12)
       ∧ word t (s + 1) 263 = P (P (word t s 0) (word t s 12)) (word t (s + 1) 12)
       ∧ (∀ r, a ≤ r → r ≤ (je + 1) * h - 1 → t.main r c_SLKTX = 0 ∧ t.main r c_SRGTX = 0) ∧ t.main ((je + 1) * h - 1) 2963 = 1) := by
  have hjeT : (je + 1) * h < t.T := lt_of_le_of_lt hje M.hpad
  obtain ⟨j0, jd, Sh⟩ := V1.shape_of_v1_end M.layout (parseSat M) (pinSat M) (v1Sat M) (hT M) je hje hjeT hend hlk hrg
  exact ⟨j0, jd, Sh, v1_authorized_modp M h3 Sh hje hjeT⟩

/-- Signed head fields of a spend from modular satisfaction. -/
theorem v1_head_fields_modp (M : ModPremises t segs h E P) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hjeT : (je + 1) * h < t.T) :
    let a := j0 * h + 1; let e := (je + 1) * h - 1
    (t.main e c_FEEG = t.main a c_W0F ∧ t.main e c_NOUT = t.main a c_W0F_1)
    ∧ (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI)
       ≤ t.main a c_W0F_2 + 65536 * t.main a c_W0F_3
    ∧ t.pub_ 118 + 65536 * t.pub_ 119 ≤ t.main a c_W0F_4 + 65536 * t.main a c_W0F_5 :=
  Head.v1_head_fields M.layout (parseSat M) (pinSat M) (v1Sat M) (canon M) (bools M) (dranges M) (sat_hc M) (sat_fc M) (satmodp_fc_ceil M) (sat_ex M) (sat_edb M)
    (fun r hr => (bools M).b 4379 (by decide) r hr) (sat_htx M) Sh hje (hT M) hjeT

/-- Signed head fields from a spend transaction end; the shape is derived. -/
theorem v1_head_fields_modp_of_end (M : ModPremises t segs h E P) (je : Nat) (hje : (je + 1) * h ≤ segs * h)
    (hend : t.main ((je + 1) * h - 1) 2963 = 1) (hlk : t.main ((je + 1) * h - 1) 4378 = 0) (hrg : t.main ((je + 1) * h - 1) 4380 = 0) :
    ∃ j0 jd, V1.ShapeV1 t h j0 jd je ∧
      (let a := j0 * h + 1; let e := (je + 1) * h - 1
       (t.main e c_FEEG = t.main a c_W0F ∧ t.main e c_NOUT = t.main a c_W0F_1)
       ∧ (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI)
       ≤ t.main a c_W0F_2 + 65536 * t.main a c_W0F_3
       ∧ t.pub_ 118 + 65536 * t.pub_ 119 ≤ t.main a c_W0F_4 + 65536 * t.main a c_W0F_5) := by
  have hjeT : (je + 1) * h < t.T := lt_of_le_of_lt hje M.hpad
  obtain ⟨j0, jd, Sh⟩ := V1.shape_of_v1_end M.layout (parseSat M) (pinSat M) (v1Sat M) (hT M) je hje hjeT hend hlk hrg
  exact ⟨j0, jd, Sh, v1_head_fields_modp M Sh hje hjeT⟩

/-- Lock authorization from modular satisfaction, or a concrete fold collision. -/
theorem lock_authorized_modp (M : ModPremises t segs h E P) (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hlock : t.main (js * h) c_SLOCKW = 1) :
    (∃ j0 jd, Specie.Machines.TxParse.Shape t h j0 jd js ∧
      (let r0 := j0 * h; let a := j0 * h + 1; let s := js * h; let e := js * h - 1
       word t r0 1520 = Specie.Machines.MsgLane.txMessage E P
         ((V1.segWords t h j0 (js - j0) ++ [word t s 12, word t (s + 1) 12, word t s 0]).foldl P
           (LockSeq.seedV2 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i))))
       ∧ (∀ j, j0 ≤ j → j < js →
           word t (j * h + 1) 3431 = (if j + 1 = js ∧ jd < j then Specie.Machines.BridgeFields.changeW t P h j else Specie.Machines.BridgeFields.leafC t P h j)
           ∧ word t (j * h + 1) 263 = Specie.Machines.BridgeFields.leafC t P h j)
       ∧ (t.main e c_FEEG = t.main a c_W0F ∧ t.main e c_NOUT = t.main a c_W0F_1)
       ∧ (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI)
       ≤ t.main a c_W0F_2 + 65536 * t.main a c_W0F_3
       ∧ t.pub_ 118 + 65536 * t.pub_ 119 ≤ t.main a c_W0F_4 + 65536 * t.main a c_W0F_5))
    ∨ Specie.Machines.LockAuth.FoldCollision t P := by
  by_cases hnc : Specie.Machines.LockAuth.FoldCollision t P
  · exact Or.inr hnc
  · exact Or.inl (Specie.Machines.BridgeFields.lock_authorized_fields (premises M) hnc (parseSat M) (pinSat M) (v1Sat M) (hostSat M) (sat_w0 M) (perm_cw M) (sat_cw M)
      (perm_rail M) (railSat M) (canon M) (bools M) (dranges M) (sat_hc M) (sat_fc M) (satmodp_fc_ceil M) (sat_ex M) (sat_edb M) js hjs hpos hlock)

/-- Register authorization from modular satisfaction, or a concrete fold collision. -/
theorem register_authorized_modp (M : ModPremises t segs h E P) (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hreg : t.main (js * h) c_SREGW = 1) :
    (∃ j0 jd, V3.ShapeV3 t h j0 jd js ∧
      (let r0 := j0 * h; let a := j0 * h + 1; let s := js * h; let e := js * h - 1
       word t r0 1520 = Specie.Machines.MsgLane.txMessage E P
         ((V1.segWords t h j0 (js - j0) ++ [word t s 12]).foldl P (LockSeq.seedV3 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i))))
       ∧ (∀ j, j0 ≤ j → j < js →
           word t (j * h + 1) 3431 = (if j + 1 = js ∧ jd < j then Specie.Machines.BridgeFields.changeW t P h j else Specie.Machines.BridgeFields.leafC t P h j)
           ∧ word t (j * h + 1) 263 = Specie.Machines.BridgeFields.leafC t P h j)
       ∧ (t.main e c_FEEG = t.main a c_W0F ∧ t.main e c_NOUT = t.main a c_W0F_1)
       ∧ (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI)
       ≤ t.main a c_W0F_2 + 65536 * t.main a c_W0F_3
       ∧ t.pub_ 118 + 65536 * t.pub_ 119 ≤ t.main a c_W0F_4 + 65536 * t.main a c_W0F_5))
    ∨ Specie.Machines.LockAuth.FoldCollision t P := by
  by_cases hnc : Specie.Machines.LockAuth.FoldCollision t P
  · exact Or.inr hnc
  · exact Or.inl (Specie.Machines.BridgeFields.register_authorized_fields (premises M) hnc (parseSat M) (pinSat M) (v1Sat M) (hostSat M) (sat_w0 M) (perm_cw M) (sat_cw M)
      (perm_rail M) (railSat M) (canon M) (bools M) (dranges M) (sat_hc M) (sat_fc M) (satmodp_fc_ceil M) (sat_ex M) (sat_edb M) js hjs hpos hreg)

end Specie.AuthModP
