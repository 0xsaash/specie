import Specie.Machines.LiftCore
import Specie.Machines.CanonicalLayout
import Specie.Gen.ExtractedAcbBind
import Specie.Gen.ExtractedAmount
import Specie.Gen.ExtractedAnyDel
import Specie.Gen.ExtractedBaseFeeNext
import Specie.Gen.ExtractedCap
import Specie.Gen.ExtractedEmission
import Specie.Gen.ExtractedGrouping
import Specie.Gen.ExtractedLastRowStxe
import Specie.Gen.ExtractedLockContent
import Specie.Gen.ExtractedOpSelectors
import Specie.Gen.ExtractedOpStructure
import Specie.Gen.ExtractedPaddingTail
import Specie.Gen.ExtractedPlacement
import Specie.Gen.ExtractedSlastOut
import Specie.Gen.ExtractedTxEndCount
import Specie.Gen.ExtractedTxSums
import Specie.Gen.ExtractedTxVersion
import Specie.Gen.ExtractedConservation
import Specie.Gen.ExtractedExpiryFull
import Specie.Gen.ExtractedFeeCeilFull
import Specie.Gen.ExtractedFeeCeiling
import Specie.Gen.ExtractedSloSeg
import Specie.Gen.ExtractedPathBit
import Specie.Gen.ExtractedSecAccum
import Mathlib.Tactic

-- deployed AIR one of two ways: an `-- IDENTITY:` line and an alias of an extracted region, pinned to its
-- it, written out here under a `-- GOLDEN:` line compared against `extracted/block_tx24_all_small_gates.txt`.
/-!
Derives every `DRanges` fact from the AIR's own gates, satisfied modulo p (`SatModP`).

Covers the 0/1-ness of columns without a booleanity gate of their own, the small ranges (SDIGFOLD,
per-tx counts), the fold-row path bit, selector-gated 16-bit cells, the version exclusion and the op
one-hot. Inputs are canonical cells (`Canon`), the boolean facts (`Bools`) and the
preprocessed Layout.
Each defining gate names a gate of the deployed AIR either by an `IDENTITY:` line (an alias of an
extracted region, pinned by that region's golden) or by a `GOLDEN:` line compared against
`extracted/block_tx24_all_small_gates.txt`; `ci/lean/check_derived_gates.py` checks both forms.
On an exact-fill trace (segs*h = T) the last row's STXEW and HASNEXT are read by no transition pin;
that is the explicit `Terminal` premise. The height bound t.T <= 2^30 comes from the proof system:
the FRI domain is a subgroup of the field's 2^24-adic part.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.DerivedRanges
open Specie.Trace Specie.Machines.LiftCore Specie.Layout
variable {t : Trace} {segs h : Nat}

-- IDENTITY: block_tx24_path_bit ogc0
def g_bit : Gate := Specie.Extracted.PathBit.ogc0
-- IDENTITY: block_tx24_slo_seg ogc81
def g_excl : Gate := Specie.Extracted.SloSeg.ogc81
-- IDENTITY: block_tx24_slastout ogc0
def g_part : Gate := Specie.Extracted.SlastOut.ogc0
-- IDENTITY: block_tx24_op_selectors ogc5
def g_dcm1 : Gate := Specie.Extracted.OpSelectors.ogc5
-- IDENTITY: block_tx24_op_selectors ogc6
def g_icm1 : Gate := Specie.Extracted.OpSelectors.ogc6
-- IDENTITY: block_tx24_op_selectors ogc9
def g_matc1 : Gate := Specie.Extracted.OpSelectors.ogc9
-- IDENTITY: block_tx24_op_structure ogc477
def g_scb2c1 : Gate := Specie.Extracted.OpStructure.ogc477
-- IDENTITY: block_tx24_slastout ogc48
def g_out : Gate := Specie.Extracted.SlastOut.ogc48
-- IDENTITY: block_tx24_op_structure ogc479
def g_pin4 : Gate := Specie.Extracted.OpStructure.ogc479
-- IDENTITY: block_tx24_op_structure ogc473
def g_pin5 : Gate := Specie.Extracted.OpStructure.ogc473
-- IDENTITY: block_tx24_op_structure ogc475
def g_seg1 : Gate := Specie.Extracted.OpStructure.ogc475
-- IDENTITY: block_tx24_tx_version ogc0
def g_sdigrst : Gate := Specie.Extracted.TxVersion.ogc0
-- IDENTITY: block_tx24_tx_version ogc84
def g_stxs : Gate := Specie.Extracted.TxVersion.ogc84
-- IDENTITY: block_tx24_op_structure ogc166
def g_prevdel0 : Gate := Specie.Extracted.OpStructure.ogc166
-- IDENTITY: block_tx24_op_structure ogc307
def g_prevdel_hold : Gate := Specie.Extracted.OpStructure.ogc307
-- IDENTITY: block_tx24_op_structure ogc408
def g_prevdel_set : Gate := Specie.Extracted.OpStructure.ogc408
-- IDENTITY: block_tx24_anydel ogc2
def g_anydel0 : Gate := Specie.Extracted.AnyDel.ogc2
-- IDENTITY: block_tx24_anydel ogc3
def g_anydel_hold : Gate := Specie.Extracted.AnyDel.ogc3
-- IDENTITY: block_tx24_anydel ogc4
def g_anydel_set : Gate := Specie.Extracted.AnyDel.ogc4
-- IDENTITY: block_tx24_op_structure ogc168
def g_prevout0 : Gate := Specie.Extracted.OpStructure.ogc168
-- IDENTITY: block_tx24_op_structure ogc309
def g_prevout_hold : Gate := Specie.Extracted.OpStructure.ogc309
-- IDENTITY: block_tx24_slastout ogc45
def g_prevout_set : Gate := Specie.Extracted.SlastOut.ogc45
-- IDENTITY: block_tx24_last_row_stxe ogc45
def g_stxe_set : Gate := Specie.Extracted.LastRowStxe.ogc45
-- IDENTITY: block_tx24_last_row_stxe ogc27
def g_stxe_off : Gate := Specie.Extracted.LastRowStxe.ogc27
-- IDENTITY: block_tx24_last_row_stxe ogc14
def g_stxe_last : Gate := Specie.Extracted.LastRowStxe.ogc14
-- IDENTITY: block_tx24_slastout ogc40
def g_hasnext_hold : Gate := Specie.Extracted.SlastOut.ogc40
-- IDENTITY: block_tx24_slastout ogc44
def g_hasnext_set : Gate := Specie.Extracted.SlastOut.ogc44
-- IDENTITY: block_tx24_slastout ogc52
def g_slastout : Gate := Specie.Extracted.SlastOut.ogc52
-- IDENTITY: block_tx24_anydel ogc1
def g_sdigfold : Gate := Specie.Extracted.AnyDel.ogc1
-- IDENTITY: block_tx24_padding_tail ogc127
def g_isact_tail0 : Gate := Specie.Extracted.PaddingTail.ogc127
-- IDENTITY: block_tx24_padding_tail ogc64
def g_isact_hold : Gate := Specie.Extracted.PaddingTail.ogc64
-- IDENTITY: block_tx24_fee_ceiling ogc1
def g_recon_fmax_lo : Gate := Specie.Extracted.FeeCeil.ogc1
-- IDENTITY: block_tx24_fee_ceiling_full ogc3
def g_recon_fmax_hi : Gate := Specie.Extracted.FeeCeilFull.ogc3
-- IDENTITY: block_tx24_conservation ogc0
def g_recon_fee_lo : Gate := Specie.Extracted.Cons.ogc0
-- IDENTITY: block_tx24_conservation ogc1
def g_recon_fee_hi : Gate := Specie.Extracted.Cons.ogc1
-- IDENTITY: block_tx24_expiry_full ogc0
def g_recon_exp_lo : Gate := Specie.Extracted.ExpiryFull.ogc0
-- IDENTITY: block_tx24_expiry_full ogc1
def g_recon_exp_hi : Gate := Specie.Extracted.ExpiryFull.ogc1
-- IDENTITY: block_tx24_op_selectors ogc18
def g_nin0 : Gate := Specie.Extracted.OpSelectors.ogc18
-- IDENTITY: block_tx24_tx_sums ogc2
def g_nin_step : Gate := Specie.Extracted.TxSums.ogc2
-- IDENTITY: block_tx24_tx_sums ogc15
def g_nout0 : Gate := Specie.Extracted.TxSums.ogc15
-- IDENTITY: block_tx24_tx_sums ogc3
def g_nout_step : Gate := Specie.Extracted.TxSums.ogc3
-- IDENTITY: block_tx24_op_selectors ogc16
def g_cb_ins : Gate := Specie.Extracted.OpSelectors.ogc16
-- IDENTITY: block_tx24_op_selectors ogc15
def g_scb2_ins : Gate := Specie.Extracted.OpSelectors.ogc15
-- IDENTITY: block_tx24_op_selectors ogc11
def g_rel_ins : Gate := Specie.Extracted.OpSelectors.ogc11
-- IDENTITY: block_tx24_sec_accum ogc8
def g_recon_sec_lo : Gate := Specie.Extracted.SecAccum.ogc8
-- IDENTITY: block_tx24_sec_accum ogc9
def g_recon_sec_hi : Gate := Specie.Extracted.SecAccum.ogc9
-- IDENTITY: block_tx24_expiry_full ogc2
def g_recon_h_lo : Gate := Specie.Extracted.ExpiryFull.ogc2
-- IDENTITY: block_tx24_expiry_full ogc3
def g_recon_h_hi : Gate := Specie.Extracted.ExpiryFull.ogc3

-- IDENTITY: block_tx24_placement ogc8
def g_idxlo_hold : Gate := Specie.Extracted.Placement.ogc8
-- IDENTITY: block_tx24_placement ogc9
def g_idxhi_hold : Gate := Specie.Extracted.Placement.ogc9
-- IDENTITY: block_tx24_placement ogc10
def g_idxlo_step : Gate := Specie.Extracted.Placement.ogc10
-- IDENTITY: block_tx24_placement ogc11
def g_idxhi_step : Gate := Specie.Extracted.Placement.ogc11
-- IDENTITY: block_tx24_placement ogc12
def g_sopw : Gate := Specie.Extracted.Placement.ogc12
-- IDENTITY: block_tx24_placement ogc13
def g_idxlo0 : Gate := Specie.Extracted.Placement.ogc13
-- IDENTITY: block_tx24_placement ogc14
def g_idxhi0 : Gate := Specie.Extracted.Placement.ogc14
-- IDENTITY: block_tx24_slastout ogc50
def g_ocm0 : Gate := Specie.Extracted.SlastOut.ogc50
-- IDENTITY: block_tx24_slastout ogc51
def g_sflrw : Gate := Specie.Extracted.SlastOut.ogc51

-- IDENTITY: block_tx24_amount ogc0
def g_amt_lo : Gate := Specie.Extracted.Amount.ogc0
-- IDENTITY: block_tx24_amount ogc1
def g_amt_hi : Gate := Specie.Extracted.Amount.ogc1
-- IDENTITY: block_tx24_acb_bind ogc0
def g_acb_step_lo : Gate := Specie.Extracted.AcbBind.ogc0
-- IDENTITY: block_tx24_acb_bind ogc1
def g_acb_step_hi : Gate := Specie.Extracted.AcbBind.ogc1
-- IDENTITY: block_tx24_acb_bind ogc2
def g_acb_seed_lo : Gate := Specie.Extracted.AcbBind.ogc2
-- IDENTITY: block_tx24_acb_bind ogc3
def g_acb_seed_hi : Gate := Specie.Extracted.AcbBind.ogc3
-- IDENTITY: block_tx24_emission ogc106
def g_em_pub24 : Gate := Specie.Extracted.Emission.ogc106
-- IDENTITY: block_tx24_emission ogc107
def g_em_pub25 : Gate := Specie.Extracted.Emission.ogc107
-- IDENTITY: block_tx24_base_fee_next ogc338
def g_bf_lo : Gate := Specie.Extracted.BaseFeeNext.ogc338
-- IDENTITY: block_tx24_base_fee_next ogc344
def g_bf_hi : Gate := Specie.Extracted.BaseFeeNext.ogc344
-- IDENTITY: block_tx24_tx_cap ogc0
def g_cap_nin : Gate := Specie.Extracted.Cap.ogc0
-- IDENTITY: block_tx24_tx_cap ogc1
def g_cap_nout : Gate := Specie.Extracted.Cap.ogc1
-- IDENTITY: block_tx24_last_row_stxe ogc66
def g_stxlock_def : Gate := Specie.Extracted.LastRowStxe.ogc66
-- IDENTITY: block_tx24_last_row_stxe ogc40
def g_slktx_next : Gate := Specie.Extracted.LastRowStxe.ogc40
-- IDENTITY: block_tx24_lock_content ogc72
def g_lka_lo : Gate := Specie.Extracted.LockContent.ogc72
-- IDENTITY: block_tx24_lock_content ogc73
def g_lka_hi : Gate := Specie.Extracted.LockContent.ogc73
-- IDENTITY: block_tx24_tx_sums ogc8
def g_tsin_lo_step : Gate := Specie.Extracted.TxSums.ogc8
-- IDENTITY: block_tx24_tx_sums ogc9
def g_tsin_hi_step : Gate := Specie.Extracted.TxSums.ogc9
-- IDENTITY: block_tx24_tx_sums ogc10
def g_tsout_lo_step : Gate := Specie.Extracted.TxSums.ogc10
-- IDENTITY: block_tx24_tx_sums ogc11
def g_tsout_hi_step : Gate := Specie.Extracted.TxSums.ogc11
-- IDENTITY: block_tx24_tx_sums ogc20
def g_tsin_lo0 : Gate := Specie.Extracted.TxSums.ogc20
-- IDENTITY: block_tx24_tx_sums ogc21
def g_tsin_hi0 : Gate := Specie.Extracted.TxSums.ogc21
-- IDENTITY: block_tx24_tx_sums ogc22
def g_tsout_lo0 : Gate := Specie.Extracted.TxSums.ogc22
-- IDENTITY: block_tx24_tx_sums ogc23
def g_tsout_hi0 : Gate := Specie.Extracted.TxSums.ogc23
-- IDENTITY: block_tx24_tx_sums ogc4
def g_bsin_lo_step : Gate := Specie.Extracted.TxSums.ogc4
-- IDENTITY: block_tx24_tx_sums ogc5
def g_bsin_hi_step : Gate := Specie.Extracted.TxSums.ogc5
-- IDENTITY: block_tx24_tx_sums ogc6
def g_bsout_lo_step : Gate := Specie.Extracted.TxSums.ogc6
-- IDENTITY: block_tx24_tx_sums ogc7
def g_bsout_hi_step : Gate := Specie.Extracted.TxSums.ogc7
-- IDENTITY: block_tx24_tx_sums ogc16
def g_bsin_lo0 : Gate := Specie.Extracted.TxSums.ogc16
-- IDENTITY: block_tx24_tx_sums ogc17
def g_bsin_hi0 : Gate := Specie.Extracted.TxSums.ogc17
-- IDENTITY: block_tx24_tx_sums ogc18
def g_bsout_lo0 : Gate := Specie.Extracted.TxSums.ogc18
-- IDENTITY: block_tx24_tx_sums ogc19
def g_bsout_hi0 : Gate := Specie.Extracted.TxSums.ogc19
-- IDENTITY: block_tx24_grouping ogc13
def g_txi0 : Gate := Specie.Extracted.Grouping.ogc13
-- IDENTITY: block_tx24_grouping ogc26
def g_txi_hold : Gate := Specie.Extracted.Grouping.ogc26
-- IDENTITY: block_tx24_tx_version ogc76
def g_txi_step : Gate := Specie.Extracted.TxVersion.ogc76
-- IDENTITY: block_tx24_tx_end_count ogc0
def g_txend0 : Gate := Specie.Extracted.TxEndCount.ogc0
-- IDENTITY: block_tx24_tx_end_count ogc1
def g_txend_hold : Gate := Specie.Extracted.TxEndCount.ogc1
-- IDENTITY: block_tx24_tx_end_count ogc2
def g_txend_step : Gate := Specie.Extracted.TxEndCount.ogc2
-- IDENTITY: block_tx24_tx_end_count ogc3
def g_txend_weld : Gate := Specie.Extracted.TxEndCount.ogc3
-- GOLDEN-FAMILY: (l[2963] * l[{c}]) for c in fdloHighCols
def gpin_stxe (c : Nat) : Gate := fun l n lp np pub_ FIRST LAST TRANS => ((l 2963) * (l c))

structure DerivGates (t : Trace) : Prop where
  bit : SatModP t g_bit
  excl : SatModP t g_excl
  part : SatModP t g_part
  dcm1 : SatModP t g_dcm1
  icm1 : SatModP t g_icm1
  matc1 : SatModP t g_matc1
  scb2c1 : SatModP t g_scb2c1
  out : SatModP t g_out
  pin4 : SatModP t g_pin4
  pin5 : SatModP t g_pin5
  seg1 : SatModP t g_seg1
  cb_ins : SatModP t g_cb_ins
  scb2_ins : SatModP t g_scb2_ins
  rel_ins : SatModP t g_rel_ins
  sdigrst : SatModP t g_sdigrst
  stxs : SatModP t g_stxs
  prevdel0 : SatModP t g_prevdel0
  prevdel_hold : SatModP t g_prevdel_hold
  prevdel_set : SatModP t g_prevdel_set
  anydel0 : SatModP t g_anydel0
  anydel_hold : SatModP t g_anydel_hold
  anydel_set : SatModP t g_anydel_set
  prevout0 : SatModP t g_prevout0
  prevout_hold : SatModP t g_prevout_hold
  prevout_set : SatModP t g_prevout_set
  stxe_set : SatModP t g_stxe_set
  stxe_off : SatModP t g_stxe_off
  stxe_last : SatModP t g_stxe_last
  hasnext_hold : SatModP t g_hasnext_hold
  hasnext_set : SatModP t g_hasnext_set
  slastout : SatModP t g_slastout
  sdigfold : SatModP t g_sdigfold
  isact_tail0 : SatModP t g_isact_tail0
  isact_hold : SatModP t g_isact_hold
  recon_fmax_lo : SatModP t g_recon_fmax_lo
  recon_fmax_hi : SatModP t g_recon_fmax_hi
  recon_fee_lo : SatModP t g_recon_fee_lo
  recon_fee_hi : SatModP t g_recon_fee_hi
  recon_exp_lo : SatModP t g_recon_exp_lo
  recon_exp_hi : SatModP t g_recon_exp_hi
  recon_sec_lo : SatModP t g_recon_sec_lo
  recon_sec_hi : SatModP t g_recon_sec_hi
  recon_h_lo : SatModP t g_recon_h_lo
  recon_h_hi : SatModP t g_recon_h_hi
  nin0 : SatModP t g_nin0
  nin_step : SatModP t g_nin_step
  nout0 : SatModP t g_nout0
  nout_step : SatModP t g_nout_step
  idxlo_hold : SatModP t g_idxlo_hold
  idxhi_hold : SatModP t g_idxhi_hold
  idxlo_step : SatModP t g_idxlo_step
  idxhi_step : SatModP t g_idxhi_step
  sopw : SatModP t g_sopw
  idxlo0 : SatModP t g_idxlo0
  idxhi0 : SatModP t g_idxhi0
  ocm0 : SatModP t g_ocm0
  sflrw : SatModP t g_sflrw
  amt_lo : SatModP t g_amt_lo
  amt_hi : SatModP t g_amt_hi
  acb_step_lo : SatModP t g_acb_step_lo
  acb_step_hi : SatModP t g_acb_step_hi
  acb_seed_lo : SatModP t g_acb_seed_lo
  acb_seed_hi : SatModP t g_acb_seed_hi
  em_pub24 : SatModP t g_em_pub24
  em_pub25 : SatModP t g_em_pub25
  bf_lo : SatModP t g_bf_lo
  bf_hi : SatModP t g_bf_hi
  cap_nin : SatModP t g_cap_nin
  cap_nout : SatModP t g_cap_nout
  stxlock_def : SatModP t g_stxlock_def
  slktx_next : SatModP t g_slktx_next
  lka_lo : SatModP t g_lka_lo
  lka_hi : SatModP t g_lka_hi
  tsin_lo_step : SatModP t g_tsin_lo_step
  tsin_hi_step : SatModP t g_tsin_hi_step
  tsout_lo_step : SatModP t g_tsout_lo_step
  tsout_hi_step : SatModP t g_tsout_hi_step
  tsin_lo0 : SatModP t g_tsin_lo0
  tsin_hi0 : SatModP t g_tsin_hi0
  tsout_lo0 : SatModP t g_tsout_lo0
  tsout_hi0 : SatModP t g_tsout_hi0
  fdlo_pins : ∀ c, c ∈ fdloHighCols → SatModP t (gpin_stxe c)
  txi0 : SatModP t g_txi0
  txi_hold : SatModP t g_txi_hold
  txi_step : SatModP t g_txi_step
  txend0 : SatModP t g_txend0
  txend_hold : SatModP t g_txend_hold
  txend_step : SatModP t g_txend_step
  txend_weld : SatModP t g_txend_weld
  bsin_lo_step : SatModP t g_bsin_lo_step
  bsin_hi_step : SatModP t g_bsin_hi_step
  bsout_lo_step : SatModP t g_bsout_lo_step
  bsout_hi_step : SatModP t g_bsout_hi_step
  bsin_lo0 : SatModP t g_bsin_lo0
  bsin_hi0 : SatModP t g_bsin_hi0
  bsout_lo0 : SatModP t g_bsout_lo0
  bsout_hi0 : SatModP t g_bsout_hi0

/-- Premise for exact-fill traces: STXEW and HASNEXT are 0/1 on the last row. -/
def Terminal (t : Trace) : Prop :=
  t.pp (t.T - 1) 3 = 1 → (t.main (t.T - 1) 2963 = 0 ∨ t.main (t.T - 1) 2963 = 1) ∧ (t.main (t.T - 1) 2966 = 0 ∨ t.main (t.T - 1) 2966 = 1)

theorem modp_interior {g : Gate} (hg : SatModP t g) (r : Nat) (hr : r + 1 < t.T) :
    g (t.main r) (t.main (r + 1)) (t.pp r) (t.pp (r + 1)) t.pub_ (first r) 0 1 % 2130706433 = 0 := by
  have h := hg r (by omega)
  rw [nextRow_of_lt hr, last_of_lt hr, trans_of_lt hr] at h
  exact h
theorem modp_last {g : Gate} (hg : SatModP t g) (r : Nat) (hr : r + 1 = t.T) :
    g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_ (first r) 1 0 % 2130706433 = 0 := by
  have h := hg r (by omega)
  rw [last_of_eq hr, trans_of_eq hr] at h
  exact h
theorem modp_first {g : Gate} (hg : SatModP t g) (h0 : 0 < t.T) :
    g (t.main 0) (t.main (nextRow t.T 0)) (t.pp 0) (t.pp (nextRow t.T 0)) t.pub_ 1 (last t.T 0) (trans t.T 0) % 2130706433 = 0 := by
  have h := hg 0 h0
  rw [first_zero] at h
  exact h

theorem b01_of_mul_eq_zero {x : Int} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · left; exact h
  · right; linarith

/-- The Merkle path bit is 0/1 on fold rows. -/
theorem bit_gated (C : Canon t) (G : DerivGates t) (r : Nat) (hr : r < t.T) (hsm : t.pp r 2 = 1) :
    t.main r 514 = 0 ∨ t.main r 514 = 1 := by
  have h := G.bit r hr
  simp only [g_bit, Specie.Extracted.PathBit.ogc0, hsm] at h
  have hc := C.main r 514
  have hz := lift2 C.prime h (by omega) (by omega)
  rw [one_mul] at hz
  exact b01_of_mul_eq_zero hz

/-- SLKTX * SRGTX = 0. -/
theorem excl_zero (C : Canon t) (G : DerivGates t) (r : Nat) (hr : r < t.T) : t.main r 4378 * t.main r 4380 = 0 := by
  have h := G.excl r hr
  simp only [g_excl, Specie.Extracted.SloSeg.ogc81] at h
  have h1 := C.main r 4378; have h2 := C.main r 4380
  exact lift2 C.prime h (by omega) (by omega)

/-- The op partition over the integers: DEL + INS + SLOCKW + SREGW + MAT = ISACT. -/
theorem partition (C : Canon t) (B : Bools t) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    t.main r 2954 + t.main r 2955 + t.main r 4374 + t.main r 4376 + t.main r 2969 = t.main r 2953 := by
  have h := G.part r hr
  simp only [g_part, Specie.Extracted.SlastOut.ogc0] at h
  have b1 := b01_range (B.b 2954 (by decide) r hr); have b2 := b01_range (B.b 2955 (by decide) r hr)
  have b3 := b01_range (B.b 4374 (by decide) r hr); have b4 := b01_range (B.b 4376 (by decide) r hr)
  have b5 := b01_range (B.b 2969 (by decide) r hr); have c := C.main r 2953
  have hz := lift1 C.prime h (by omega)
  linarith

theorem onehot (C : Canon t) (B : Bools t) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    t.main r 2954 + t.main r 2955 + t.main r 2969 + t.main r 4374 + t.main r 4376 ≤ 1 := by
  have hp := partition C B G r hr
  have b := b01_range (B.b 2953 (by decide) r hr)
  linarith

theorem sc1_helper (C : Canon t) (B : Bools t) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    (t.main r 2957 = 0 ∨ t.main r 2957 = 1) ∧ (t.main r 2958 = 0 ∨ t.main r 2958 = 1) ∧
    (t.main r 2970 = 0 ∨ t.main r 2970 = 1) ∧ (t.main r 4824 = 0 ∨ t.main r 4824 = 1) := by
  have h1 := G.dcm1 r hr; have h2 := G.icm1 r hr; have h3 := G.matc1 r hr; have h4 := G.scb2c1 r hr
  simp only [g_dcm1, Specie.Extracted.OpSelectors.ogc5, g_icm1, Specie.Extracted.OpSelectors.ogc6, g_matc1, Specie.Extracted.OpSelectors.ogc9, g_scb2c1, Specie.Extracted.OpStructure.ogc477] at h1 h2 h3 h4
  have p1 := C.pp01 r 1 (by decide)
  have b1 := B.b 2954 (by decide) r hr; have b2 := B.b 2955 (by decide) r hr
  have b3 := B.b 2969 (by decide) r hr; have b4 := B.b 4608 (by decide) r hr
  have c1 := C.main r 2957; have c2 := C.main r 2958; have c3 := C.main r 2970; have c4 := C.main r 4824
  have hr1 := b01_range p1
  have z1 := lift1 C.prime h1 (by rcases p1 with e | e <;> rcases b1 with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul] <;> omega)
  have z2 := lift1 C.prime h2 (by rcases p1 with e | e <;> rcases b2 with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul] <;> omega)
  have z3 := lift1 C.prime h3 (by rcases p1 with e | e <;> rcases b3 with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul] <;> omega)
  have z4 := lift1 C.prime h4 (by rcases p1 with e | e <;> rcases b4 with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul] <;> omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases p1 with e | e <;> [rcases b1 with f | f; rcases b1 with f | f; rcases b2 with f | f; rcases b2 with f | f; rcases b3 with f | f; rcases b3 with f | f; rcases b4 with f | f; rcases b4 with f | f] <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul] at z1 z2 z3 z4 <;> omega

/-- The coinbase segment is an insert. -/
theorem cb_ins (C : Canon t) (B : Bools t) (G : DerivGates t) (r : Nat) (hr : r < t.T) : t.pp r 6 * (1 - t.main r 2955) = 0 := by
  have h := G.cb_ins r hr
  simp only [g_cb_ins, Specie.Extracted.OpSelectors.ogc16] at h
  have p6 := b01_range (C.pp01 r 6 (by decide)); have b := b01_range (B.b 2955 (by decide) r hr)
  exact lift2 C.prime h (by omega) (by omega)

/-- A second coinbase and a release are each an insert. -/
theorem ins_impl (C : Canon t) (B : Bools t) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    t.main r 4608 * (1 - t.main r 2955) = 0 ∧ t.main r 4375 * (1 - t.main r 2955) = 0 := by
  have h1 := G.scb2_ins r hr; have h2 := G.rel_ins r hr
  simp only [g_scb2_ins, Specie.Extracted.OpSelectors.ogc15, g_rel_ins, Specie.Extracted.OpSelectors.ogc11] at h1 h2
  have b1 := b01_range (B.b 4608 (by decide) r hr); have b2 := b01_range (B.b 4375 (by decide) r hr); have b := b01_range (B.b 2955 (by decide) r hr)
  exact ⟨lift2 C.prime h1 (by omega) (by omega), lift2 C.prime h2 (by omega) (by omega)⟩

/-- The coinbase and release flags are pairwise exclusive. -/
theorem cb_excl (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    t.pp r 6 * t.main r 4375 = 0 ∧ t.main r 4608 * t.main r 4375 = 0 ∧ t.pp r 6 * t.main r 4608 = 0 := by
  have h4 := G.pin4 r hr; have h5 := G.pin5 r hr; have h6 := G.seg1 r hr
  simp only [g_pin4, Specie.Extracted.OpStructure.ogc479, g_pin5, Specie.Extracted.OpStructure.ogc473, g_seg1, Specie.Extracted.OpStructure.ogc475] at h4 h5 h6
  have q6 := C.pp01 r 6 (by decide); have q36 := C.pp01 r 36 (by decide)
  have d3 := B.b 4375 (by decide) r hr; have d6 := B.b 4608 (by decide) r hr
  have b1 := b01_range (B.b 4374 (by decide) r hr); have b2 := b01_range (B.b 4376 (by decide) r hr)
  have b4 := b01_range (B.b 2969 (by decide) r hr); have b5 := b01_range (B.b 2954 (by decide) r hr)
  have r6 := b01_range q6; have r36 := b01_range q36; have r3 := b01_range d3; have r4 := b01_range d6
  have z4 := lift2 C.prime h4 (by omega) (by omega)
  have z5 := lift2 C.prime h5 (by omega) (by omega)
  have z6 := lift2 C.prime h6 (by omega) (by omega)
  have hx := L.scb_seg1_excl r
  clear h4 h5 h6
  rcases q6 with e | e <;> rcases q36 with f | f <;> rcases d3 with g | g <;> rcases d6 with k | k <;>
    simp only [e, f, g, k, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self, and_self, true_and, and_true, eq_self_iff_true] at z4 z5 z6 hx ⊢ <;> omega

/-- OUT = INS * (1 - SCB - SCB2 - SREL) over the integers, hence 0/1. -/
theorem out_eq (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    t.main r 2959 = t.main r 2955 * (1 - t.pp r 6 - t.main r 4608 - t.main r 4375) ∧ (t.main r 2959 = 0 ∨ t.main r 2959 = 1) := by
  have h := G.out r hr
  simp only [g_out, Specie.Extracted.SlastOut.ogc48] at h
  obtain ⟨x1, x2, x3⟩ := cb_excl C B L G r hr
  have p6 := C.pp01 r 6 (by decide)
  have b1 := B.b 2955 (by decide) r hr; have b2 := B.b 4608 (by decide) r hr; have b3 := B.b 4375 (by decide) r hr
  have c := C.main r 2959
  have hb : t.main r 2955 * (((1 - t.pp r 6) - t.main r 4608) - t.main r 4375) = 0 ∨ t.main r 2955 * (((1 - t.pp r 6) - t.main r 4608) - t.main r 4375) = 1 := by
    clear h
    rcases p6 with e | e <;> rcases b1 with f | f <;> rcases b2 with g | g <;> rcases b3 with k | k <;>
      simp only [e, f, g, k, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self, true_or, or_true, eq_self_iff_true] at x1 x2 x3 ⊢ <;> omega
  have hz := lift1 C.prime h (by omega)
  constructor
  · linarith
  · omega

/-- A column held across non-smlast transitions keeps its value, over the integers. -/
theorem hold_step (C : Canon t) {c : Nat} {g : Gate} (hg : SatModP t g)
    (hdef : g = fun l n lp np pub_ FIRST LAST TRANS => (TRANS * (((1) - (lp 3)) * ((n c) - (l c)))))
    (r : Nat) (hr : r + 1 < t.T) (h3 : t.pp r 3 = 0) : t.main (r + 1) c = t.main r c := by
  have h := modp_interior hg r hr
  subst hdef
  simp only [h3] at h
  have c1 := C.main (r + 1) c; have c2 := C.main r c
  have hz := lift3 C.prime h (by omega) (by omega) (by omega)
  simp only [one_mul, sub_zero] at hz
  linarith

theorem first_zero_of (C : Canon t) {c : Nat} {g : Gate} (hg : SatModP t g)
    (hdef : g = fun l n lp np pub_ FIRST LAST TRANS => (FIRST * (l c))) (h0 : 0 < t.T) : t.main 0 c = 0 := by
  have h := modp_first hg h0
  subst hdef
  simp only at h
  have c1 := C.main 0 c
  have hz := lift1 C.prime h (by omega)
  linarith

theorem prevdel_bool (C : Canon t) (B : Bools t) (G : DerivGates t) : ∀ r, r < t.T → t.main r 2960 = 0 ∨ t.main r 2960 = 1 := by
  intro r
  induction r with
  | zero => intro h0; left; exact first_zero_of C G.prevdel0 rfl h0
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    rcases C.pp01 r 3 (by decide) with h3 | h3
    · rw [hold_step C G.prevdel_hold rfl r hr h3]; exact ih
    · have h := modp_interior G.prevdel_set r hr
      simp only [g_prevdel_set, Specie.Extracted.OpStructure.ogc408, h3] at h
      have c1 := C.main (r + 1) 2960; have b := b01_range (B.b 2954 (by decide) r (by omega))
      have hz := lift3 C.prime h (by omega) (by omega) (by omega)
      simp only [one_mul] at hz
      omega

theorem anydel_bool (C : Canon t) (B : Bools t) (G : DerivGates t) : ∀ r, r < t.T → t.main r 2961 = 0 ∨ t.main r 2961 = 1 := by
  intro r
  induction r with
  | zero => intro h0; left; exact first_zero_of C G.anydel0 rfl h0
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    rcases C.pp01 r 3 (by decide) with h3 | h3
    · rw [hold_step C G.anydel_hold rfl r hr h3]; exact ih
    · have h := modp_interior G.anydel_set r hr
      simp only [g_anydel_set, Specie.Extracted.AnyDel.ogc4, h3] at h
      have c1 := C.main (r + 1) 2961; have b := B.b 2954 (by decide) r (by omega)
      have hz := lift3 C.prime h (by omega) (by omega) (by
        rcases ih with e | e <;> rcases b with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul, sub_zero, add_zero, zero_add, sub_self] <;> omega)
      simp only [one_mul] at hz
      rcases ih with e | e <;> rcases b with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul, sub_zero, add_zero, zero_add, sub_self] at hz <;> omega

-- GOLDEN-FAMILY: (LAST * ((1 - ((l[2961] + l[2954]) - (l[2961] * l[2954]))) * pub[{c}])) for c in spentCinPis
def g_spent_pin (c : Nat) : Gate := fun l n lp np pub_ FIRST LAST TRANS => (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ c)))

/-- With no active delete on any row, the ANYDEL carry is zero on every row. -/
theorem anydel_zero_of_no_active_delete (C : Canon t) (B : Bools t) (G : DerivGates t)
    (hno : ∀ r, r < t.T → t.main r 2954 = 0) : ∀ r, r < t.T → t.main r 2961 = 0 := by
  intro r
  induction r with
  | zero => intro h0; exact first_zero_of C G.anydel0 rfl h0
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    rcases C.pp01 r 3 (by decide) with h3 | h3
    · rw [hold_step C G.anydel_hold rfl r hr h3]; exact ih
    · have h := modp_interior G.anydel_set r hr
      simp only [g_anydel_set, Specie.Extracted.AnyDel.ogc4, h3, ih, hno r (by omega)] at h
      have c1 := C.main (r + 1) 2961
      have hz := lift3 C.prime h (by omega) (by omega) (by omega)
      omega

/-- With no active delete, every spent_cin public input limb is zero. -/
theorem spent_cin_zero_of_no_active_delete (C : Canon t) (B : Bools t) (G : DerivGates t)
    (hpub : ∀ c, 0 ≤ t.pub_ c ∧ t.pub_ c < 2130706433)
    (hno : ∀ r, r < t.T → t.main r 2954 = 0)
    (c : Nat) (hpin : SatModP t (g_spent_pin c)) (r : Nat) (hlast : r + 1 = t.T) :
    t.pub_ c = 0 := by
  have hrT : r < t.T := by omega
  have ha : t.main r 2961 = 0 := anydel_zero_of_no_active_delete C B G hno r hrT
  have hd : t.main r 2954 = 0 := hno r hrT
  have h := modp_last hpin r hlast
  simp only [g_spent_pin, ha, hd] at h
  have hb := hpub c
  have hz := lift3 C.prime h (by omega) (by omega) (by omega)
  omega

theorem prevout_bool (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) : ∀ r, r < t.T → t.main r 2965 = 0 ∨ t.main r 2965 = 1 := by
  intro r
  induction r with
  | zero => intro h0; left; exact first_zero_of C G.prevout0 rfl h0
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    rcases C.pp01 r 3 (by decide) with h3 | h3
    · rw [hold_step C G.prevout_hold rfl r hr h3]; exact ih
    · have hh := modp_interior G.prevout_set r hr
      simp only [g_prevout_set, Specie.Extracted.SlastOut.ogc45, h3] at hh
      have c1 := C.main (r + 1) 2965; have b := b01_range (out_eq C B L G r (by omega)).2
      have hz := lift3 C.prime hh (by omega) (by omega) (by omega)
      simp only [one_mul] at hz
      omega

/-- STXSW = DEL * (1 - PREVDEL), and it is 0/1. -/
theorem stxs_eq (C : Canon t) (B : Bools t) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    t.main r 2962 = t.main r 2954 * (1 - t.main r 2960) ∧ (t.main r 2962 = 0 ∨ t.main r 2962 = 1) := by
  have h := G.stxs r hr
  simp only [g_stxs, Specie.Extracted.TxVersion.ogc84] at h
  have c := C.main r 2962; have b := B.b 2954 (by decide) r hr; have p := prevdel_bool C B G r hr
  rcases b with e | e <;> rcases p with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self] at h ⊢ <;>
    have hz := lift1 C.prime h (by omega) <;> omega

/-- SDIGRST is 0 or 1. -/
theorem sdigrst_bool (C : Canon t) (B : Bools t) (G : DerivGates t) (r : Nat) (hr : r < t.T) : t.main r 3444 = 0 ∨ t.main r 3444 = 1 := by
  have h := G.sdigrst r hr
  simp only [g_sdigrst, Specie.Extracted.TxVersion.ogc0] at h
  have c := C.main r 3444; have p := C.pp01 r 1 (by decide); have s := (stxs_eq C B G r hr).2
  rcases p with e | e <;> rcases s with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul] at h ⊢ <;>
    have hz := lift1 C.prime h (by omega) <;> omega

/-- SDIGFOLD = sc1 * (DEL + OUT * ANYDEL) + STXLOCK, and lies in [0, 2]. -/
theorem sdigfold_eq (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    t.main r 3443 = t.pp r 1 * (t.main r 2954 + t.main r 2959 * t.main r 2961) + t.main r 4379 ∧ (0 ≤ t.main r 3443 ∧ t.main r 3443 ≤ 2) := by
  have h := G.sdigfold r hr
  simp only [g_sdigfold, Specie.Extracted.AnyDel.ogc1] at h
  have c := C.main r 3443; have p := C.pp01 r 1 (by decide); have d := B.b 2954 (by decide) r hr
  have ⟨oe, o⟩ := out_eq C B L G r hr; have a := anydel_bool C B G r hr; have k := b01_range (B.b 4379 (by decide) r hr)
  have hdo : t.main r 2959 = 1 → t.main r 2954 = 0 := by
    intro h1
    have hp := partition C B G r hr; have oh := onehot C B G r hr
    have b1 := b01_range (B.b 2954 (by decide) r hr); have b3 := b01_range (B.b 4374 (by decide) r hr)
    have b4 := b01_range (B.b 4376 (by decide) r hr); have b5 := b01_range (B.b 2969 (by decide) r hr)
    have hins : t.main r 2955 = 1 := by
      rcases B.b 2955 (by decide) r hr with f | f
      · rw [f, zero_mul] at oe; omega
      · exact f
    omega
  have hz := lift1 C.prime h (by
    rcases p with e | e <;> rcases d with f | f <;> rcases o with g | g <;> rcases a with i | i <;>
      simp only [e, f, g, i, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, eq_self_iff_true, true_implies, zero_ne_one, false_implies] at hdo ⊢ <;> omega)
  rcases p with e | e <;> rcases d with f | f <;> rcases o with g | g <;> rcases a with i | i <;>
    simp only [e, f, g, i, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, eq_self_iff_true, true_implies, zero_ne_one, false_implies] at hz hdo ⊢ <;> (clear h; omega)

/-- ISACT is 0 on every padding row. -/
theorem isact_tail (C : Canon t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) :
    ∀ k, segs * h + k < t.T → t.main (segs * h + k) 2953 = 0 := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hfin : t.pp (segs * h - 1) 8 = 1 := L.sfin_last_real hpos
    have hh := modp_interior G.isact_tail0 (segs * h - 1) (by omega)
    simp only [g_isact_tail0, Specie.Extracted.PaddingTail.ogc127, hfin] at hh
    rw [show segs * h - 1 + 1 = segs * h + 0 by omega] at hh
    have c := C.main (segs * h + 0) 2953
    have hz := lift3 C.prime hh (by omega) (by omega) (by omega)
    simp only [one_mul] at hz
    exact hz
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have h3 : t.pp (segs * h + k) 3 = 0 := by rw [L.smlast]; split <;> omega
    rw [show segs * h + (k + 1) = segs * h + k + 1 by omega, hold_step C G.isact_hold rfl (segs * h + k) hk h3]
    exact ih

/-- An active row (ISACT nonzero) is a real row. -/
theorem real_of_active (C : Canon t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) (r : Nat) (hr : r < t.T)
    (ha : t.main r 2953 ≠ 0) : r < segs * h := by
  by_contra hge
  exact ha (by have := isact_tail C L G hpos (r - segs * h) (by omega); rwa [show segs * h + (r - segs * h) = r by omega] at this)

theorem stxe_bool (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hT : Terminal t) (r : Nat) (hr : r < t.T) :
    t.main r 2963 = 0 ∨ t.main r 2963 = 1 := by
  have c := C.main r 2963
  by_cases hlt : r + 1 < t.T
  · rcases C.pp01 r 3 (by decide) with h3 | h3
    · have hh := modp_interior G.stxe_off r hlt
      simp only [g_stxe_off, Specie.Extracted.LastRowStxe.ogc27, h3] at hh
      have hz := lift3 C.prime hh (by omega) (by omega) (by omega)
      simp only [one_mul, sub_zero] at hz; left; exact hz
    · have hh := modp_interior G.stxe_set r hlt
      simp only [g_stxe_set, Specie.Extracted.LastRowStxe.ogc45, h3] at hh
      have o := (out_eq C B L G r hr).2; have o' := (out_eq C B L G (r + 1) hlt).2; have k := B.b 4377 (by decide) r hr
      have c' := C.main (r + 1) 2959
      have hz := lift3 C.prime hh (by omega) (by omega) (by
        rcases o with e | e <;> rcases o' with f | f <;> rcases k with g | g <;> simp only [e, f, g, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self, add_zero] <;> omega)
      simp only [one_mul] at hz
      rcases o with e | e <;> rcases o' with f | f <;> rcases k with g | g <;>
        simp only [e, f, g, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self, add_zero] at hz <;> omega
  · have hlast : r + 1 = t.T := by omega
    rcases C.pp01 r 3 (by decide) with h3 | h3
    · have hh := modp_last G.stxe_last r hlast
      simp only [g_stxe_last, Specie.Extracted.LastRowStxe.ogc14, h3] at hh
      have hz := lift3 C.prime hh (by omega) (by omega) (by omega)
      simp only [one_mul, sub_zero] at hz; left; exact hz
    · have := (hT (by rw [show t.T - 1 = r by omega]; exact h3)).1
      rwa [show t.T - 1 = r by omega] at this

/-- HASNEXT is constant along a segment up to its smlast row. -/
theorem hasnext_const (C : Canon t) (L : Layout segs h t.pp) (G : DerivGates t) (q : Nat) (hq : (q + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ m, q * h ≤ m → m ≤ q * h + (h - 1) → t.main m 2966 = t.main (q * h) 2966 := by
  have h2 := L.two_le
  have hqh : (q + 1) * h = q * h + h := Nat.succ_mul q h
  intro m hm
  induction m with
  | zero => intro _; have : q * h = 0 := by omega
            rw [this]
  | succ m ih =>
    intro hle
    by_cases hqm : q * h ≤ m
    · have hmod : m % h = m - q * h := by
        have e : m = q * h + (m - q * h) := by omega
        have hc : h * q = q * h := Nat.mul_comm h q
        conv_lhs => rw [e]
        rw [Nat.mul_comm q h, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      have h3 : t.pp m 3 = 0 := by rw [L.smlast]; split <;> omega
      rw [hold_step C G.hasnext_hold rfl m (by omega) h3]
      exact ih hqm (by omega)
    · have : m + 1 = q * h := by omega
      rw [this]

theorem hasnext_out (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) (hT : segs * h ≤ t.T)
    (hTerm : Terminal t) (r : Nat) (hr : r < t.T) (ho : t.main r 2959 ≠ 0) : t.main r 2966 = 0 ∨ t.main r 2966 = 1 := by
  have h2 := L.two_le
  have hact : t.main r 2953 ≠ 0 := by
    have ⟨oe, ob⟩ := out_eq C B L G r hr
    have hp := partition C B G r hr
    have b1 := b01_range (B.b 2954 (by decide) r hr); have b2 := b01_range (B.b 2955 (by decide) r hr)
    have b3 := b01_range (B.b 4374 (by decide) r hr); have b4 := b01_range (B.b 4376 (by decide) r hr)
    have b5 := b01_range (B.b 2969 (by decide) r hr)
    have hins : t.main r 2955 ≠ 0 := by
      intro hz; rw [hz, zero_mul] at oe; exact ho oe
    omega
  have hreal := real_of_active C L G hpos r hr hact
  have hdm := Nat.div_add_mod r h
  have hml := Nat.mod_lt r (by omega : h > 0)
  set q := r / h with hq
  have hcm : h * q = q * h := Nat.mul_comm h q
  have hqr : q * h ≤ r := by omega
  have hrq : r < q * h + h := by omega
  have hqh : (q + 1) * h = q * h + h := Nat.succ_mul q h
  have hq1 : (q + 1) * h ≤ segs * h := by
    have : q < segs := by
      by_contra hc; push_neg at hc; have := Nat.mul_le_mul_right h hc; omega
    exact Nat.mul_le_mul_right h this
  have e1 := hasnext_const C L G q hq1 hT r hqr (by omega)
  have e2 := hasnext_const C L G q hq1 hT (q * h + (h - 1)) (by omega) le_rfl
  have hsm : t.pp (q * h + (h - 1)) 3 = 1 := by
    rw [L.smlast]; have : (q * h + (h - 1)) % h = h - 1 := by rw [Nat.mul_comm q h, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [this]; split <;> omega
  rw [e1, ← e2]
  by_cases hlt : q * h + (h - 1) + 1 < t.T
  · have hh := modp_interior G.hasnext_set (q * h + (h - 1)) hlt
    simp only [g_hasnext_set, Specie.Extracted.SlastOut.ogc44, hsm] at hh
    have c1 := C.main (q * h + (h - 1)) 2966; have o := b01_range (out_eq C B L G (q * h + (h - 1) + 1) hlt).2
    have hz := lift3 C.prime hh (by omega) (by omega) (by omega)
    simp only [one_mul] at hz
    omega
  · have hl : t.T - 1 = q * h + (h - 1) := by omega
    have := (hTerm (by rw [hl]; exact hsm)).2
    rwa [hl] at this

/-- SLASTOUT is 0 or 1. -/
theorem slastout_bool (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) (hT : segs * h ≤ t.T)
    (hTerm : Terminal t) (r : Nat) (hr : r < t.T) : t.main r 3445 = 0 ∨ t.main r 3445 = 1 := by
  have hh := G.slastout r hr
  simp only [g_slastout, Specie.Extracted.SlastOut.ogc52] at hh
  have c := C.main r 3445
  have ⟨oe, ob⟩ := out_eq C B L G r hr
  rcases ob with e | e
  · simp only [e, mul_zero, zero_mul, sub_zero] at hh
    left; exact lift1 C.prime hh (by omega)
  · have hn := hasnext_out C B L G hpos hT hTerm r hr (by rw [e]; decide)
    have ⟨fe, flo, fhi⟩ := sdigfold_eq C B L G r hr
    have k := b01_range (B.b 4379 (by decide) r hr)
    have hp := partition C B G r hr; have oh := onehot C B G r hr
    have b1 := b01_range (B.b 2954 (by decide) r hr); have b2 := b01_range (B.b 2955 (by decide) r hr)
    have b3 := b01_range (B.b 4374 (by decide) r hr); have b4 := b01_range (B.b 4376 (by decide) r hr)
    have b5 := b01_range (B.b 2969 (by decide) r hr)
    have hins : t.main r 2955 = 1 := by
      have p6 := b01_range (C.pp01 r 6 (by decide)); have b6 := b01_range (B.b 4608 (by decide) r hr); have b7 := b01_range (B.b 4375 (by decide) r hr)
      rcases B.b 2955 (by decide) r hr with f | f
      · rw [f, zero_mul] at oe; omega
      · exact f
    have hdel : t.main r 2954 = 0 := by omega
    have p1 := C.pp01 r 1 (by decide); have a := anydel_bool C B G r hr
    rcases p1 with p | p <;> rcases a with g | g <;> rcases hn with i | i <;>
      simp only [e, p, g, i, hdel, fe, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self, add_zero, zero_add, add_sub_cancel_right] at hh ⊢ <;>
      have hz := lift1 C.prime hh (by omega) <;> omega

/-- A selected 16-bit reconstruction gate bounds the reconstructed value to [0, 65535]. -/
theorem recon_range (C : Canon t) (B : Bools t) {g : Gate} (hg : SatModP t g) (sel x b0 : Nat)
    (hdef : g = fun l n lp np pub_ FIRST LAST TRANS => ((l sel) * ((((((((((((((((((0) + ((l b0) * (1))) + ((l (b0+1)) * (2))) + ((l (b0+2)) * (4))) + ((l (b0+3)) * (8))) + ((l (b0+4)) * (16))) + ((l (b0+5)) * (32))) + ((l (b0+6)) * (64))) + ((l (b0+7)) * (128))) + ((l (b0+8)) * (256))) + ((l (b0+9)) * (512))) + ((l (b0+10)) * (1024))) + ((l (b0+11)) * (2048))) + ((l (b0+12)) * (4096))) + ((l (b0+13)) * (8192))) + ((l (b0+14)) * (16384))) + ((l (b0+15)) * (32768))) - (l x))))
    (hb : ∀ k, k < 16 → t.main r (b0 + k) = 0 ∨ t.main r (b0 + k) = 1)
    (hr : r < t.T) (hs : t.main r sel ≠ 0) : 0 ≤ t.main r x ∧ t.main r x ≤ 65535 := by
  have h := hg r hr
  subst hdef
  simp only at h
  have cs := C.main r sel; have cx := C.main r x
  have b := fun k hk => b01_range (hb k hk)
  have b0' := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega); have b3 := b 3 (by omega)
  have b4 := b 4 (by omega); have b5 := b 5 (by omega); have b6 := b 6 (by omega); have b7 := b 7 (by omega)
  have b8 := b 8 (by omega); have b9 := b 9 (by omega); have b10 := b 10 (by omega); have b11 := b 11 (by omega)
  have b12 := b 12 (by omega); have b13 := b 13 (by omega); have b14 := b 14 (by omega); have b15 := b 15 (by omega)
  simp only [add_zero] at b0' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  have hz := mul_liftable_gated C.prime (bounded_liftable _ (by omega)) (fun _ => bounded_liftable _ (by omega)) h
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact absurd h0 hs
  · omega

/-- The input counter NIN satisfies 0 <= NIN r <= r + 1. -/
theorem nin_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hH : t.T ≤ 1073741824) :
    ∀ r, r < t.T → 0 ≤ t.main r 4827 ∧ t.main r 4827 ≤ r + 1 := by
  intro r
  induction r with
  | zero =>
    intro h0
    have hh := G.nin0 0 h0
    simp only [g_nin0, Specie.Extracted.OpSelectors.ogc18, L.sgen_zero] at hh
    have c := C.main 0 4827; have b := b01_range (B.b 2954 (by decide) 0 h0)
    have hz := lift2 C.prime hh (by omega) (by omega)
    simp only [one_mul] at hz
    constructor <;> push_cast <;> omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have hh := modp_interior G.nin_step r hr
    simp only [g_nin_step, Specie.Extracted.TxSums.ogc2] at hh
    have c := C.main (r + 1) 4827; have p := C.pp01 (r + 1) 0 (by decide)
    have d := B.b 2954 (by decide) (r + 1) hr; have s := (stxs_eq C B G (r + 1) hr).2
    have hz := lift2 C.prime hh (by omega) (by
      rcases p with e | e <;> rcases d with f | f <;> rcases s with g | g <;>
        simp only [e, f, g, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] <;> omega)
    simp only [one_mul] at hz
    rcases p with e | e <;> rcases d with f | f <;> rcases s with g | g <;>
      simp only [e, f, g, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] at hz <;> push_cast <;> omega

/-- The output counter NOUT satisfies 0 <= NOUT r <= r + 1. -/
theorem nout_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hH : t.T ≤ 1073741824) :
    ∀ r, r < t.T → 0 ≤ t.main r 4828 ∧ t.main r 4828 ≤ r + 1 := by
  intro r
  induction r with
  | zero =>
    intro h0
    have hh := G.nout0 0 h0
    simp only [g_nout0, Specie.Extracted.TxSums.ogc15, L.sgen_zero] at hh
    have c := C.main 0 4828; have b1 := b01_range (B.b 2955 (by decide) 0 h0); have b2 := b01_range (B.b 4608 (by decide) 0 h0)
    have b3 := b01_range (B.b 4375 (by decide) 0 h0); have p6 := b01_range (C.pp01 0 6 (by decide))
    obtain ⟨x1, x2, x3⟩ := cb_excl C B L G 0 h0
    have x4 := cb_ins C B G 0 h0
    obtain ⟨x5, x6⟩ := ins_impl C B G 0 h0
    have hz := lift2 C.prime hh (by omega) (by
      rcases C.pp01 0 6 (by decide) with e | e <;> rcases B.b 4608 (by decide) 0 h0 with f | f <;> rcases B.b 4375 (by decide) 0 h0 with g | g <;>
        rcases B.b 2955 (by decide) 0 h0 with i | i <;> simp only [e, f, g, i, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self] at x1 x2 x3 x4 x5 x6 ⊢ <;> omega)
    simp only [one_mul] at hz
    rcases C.pp01 0 6 (by decide) with e | e <;> rcases B.b 4608 (by decide) 0 h0 with f | f <;> rcases B.b 4375 (by decide) 0 h0 with g | g <;>
      rcases B.b 2955 (by decide) 0 h0 with i | i <;> simp only [e, f, g, i, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self] at x1 x2 x3 x4 x5 x6 hz <;> push_cast <;> omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have hh := modp_interior G.nout_step r hr
    simp only [g_nout_step, Specie.Extracted.TxSums.ogc3] at hh
    have c := C.main (r + 1) 4828; have p := C.pp01 (r + 1) 0 (by decide)
    have s := (stxs_eq C B G (r + 1) hr).2
    have b1 := B.b 2955 (by decide) (r + 1) hr; have b2 := B.b 4608 (by decide) (r + 1) hr; have b3 := B.b 4375 (by decide) (r + 1) hr
    have h6 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 6 = 0 := by
      intro h0; rw [L.sc0] at h0; rw [L.scb]; split <;> [skip; rfl]
      exfalso; split at h0 <;> [skip; omega]
      have h2 := L.two_le
      have : (r + 1) % h = 0 := by omega
      have : r + 1 < h := by omega
      have := Nat.mod_eq_of_lt this; omega
    obtain ⟨x1, x2, x3⟩ := cb_excl C B L G (r + 1) hr
    obtain ⟨x5, x6⟩ := ins_impl C B G (r + 1) hr
    have p6 := C.pp01 (r + 1) 6 (by decide)
    have hz := lift2 C.prime hh (by omega) (by
      rcases p with e | e <;> rcases s with g | g <;> rcases b1 with i | i <;> rcases b2 with j | j <;> rcases b3 with k | k <;> rcases p6 with m | m <;>
        simp only [e, g, i, j, k, m, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self, eq_self_iff_true, true_implies, zero_ne_one, one_ne_zero, false_implies] at x1 x2 x3 x5 x6 h6 ⊢ <;> omega)
    simp only [one_mul] at hz
    rcases p with e | e <;> rcases s with g | g <;> rcases b1 with i | i <;> rcases b2 with j | j <;> rcases b3 with k | k <;> rcases p6 with m | m <;>
      simp only [e, g, i, j, k, m, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self, eq_self_iff_true, true_implies, zero_ne_one, one_ne_zero, false_implies] at x1 x2 x3 x5 x6 h6 hz <;> push_cast <;> omega

/-- A selected 16-bit reconstruction gate bounds a public input to [0, 65535]. -/
theorem recon_pub_range (C : Canon t) (B : Bools t) {g : Gate} (hg : SatModP t g) (sel i b0 : Nat)
    (hdef : g = fun l n lp np pub_ FIRST LAST TRANS => ((l sel) * ((((((((((((((((((0) + ((l b0) * (1))) + ((l (b0+1)) * (2))) + ((l (b0+2)) * (4))) + ((l (b0+3)) * (8))) + ((l (b0+4)) * (16))) + ((l (b0+5)) * (32))) + ((l (b0+6)) * (64))) + ((l (b0+7)) * (128))) + ((l (b0+8)) * (256))) + ((l (b0+9)) * (512))) + ((l (b0+10)) * (1024))) + ((l (b0+11)) * (2048))) + ((l (b0+12)) * (4096))) + ((l (b0+13)) * (8192))) + ((l (b0+14)) * (16384))) + ((l (b0+15)) * (32768))) - (pub_ i))))
    (hb : ∀ k, k < 16 → t.main r (b0 + k) = 0 ∨ t.main r (b0 + k) = 1)
    (hr : r < t.T) (hs : t.main r sel ≠ 0) : 0 ≤ t.pub_ i ∧ t.pub_ i ≤ 65535 := by
  have h := hg r hr
  subst hdef
  simp only at h
  have cs := C.main r sel; have cx := C.pub i
  have b := fun k hk => b01_range (hb k hk)
  have b0' := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega); have b3 := b 3 (by omega)
  have b4 := b 4 (by omega); have b5 := b 5 (by omega); have b6 := b 6 (by omega); have b7 := b 7 (by omega)
  have b8 := b 8 (by omega); have b9 := b 9 (by omega); have b10 := b 10 (by omega); have b11 := b 11 (by omega)
  have b12 := b 12 (by omega); have b13 := b 13 (by omega); have b14 := b 14 (by omega); have b15 := b 15 (by omega)
  simp only [add_zero] at b0' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  have hz := mul_liftable_gated C.prime (bounded_liftable _ (by omega)) (fun _ => bounded_liftable _ (by omega)) h
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact absurd h0 hs
  · omega

theorem terminal_of_padded (L : Layout segs h t.pp) (hpad : segs * h < t.T) : Terminal t := by
  intro hl
  exfalso
  rw [L.smlast] at hl
  split at hl <;> omega

/-- FMID rows are fold rows. -/
theorem fmid_sm (L : Layout segs h t.pp) (r : Nat) (h39 : t.pp r 39 = 1) : t.pp r 2 = 1 := by
  rw [L.fmid] at h39; rw [L.sm]
  split at h39
  · rename_i hc; rw [if_pos ⟨hc.1, hc.2.1⟩]
  · exact absurd h39 (by norm_num)

/-- SMLAST rows are fold rows when h >= 3. -/
theorem smlast_sm (L : Layout segs h t.pp) (h3 : 3 ≤ h) (r : Nat) (hs : t.pp r 3 = 1) : t.pp r 2 = 1 := by
  rw [L.smlast] at hs; rw [L.sm]
  split at hs
  · rename_i hc; rw [if_pos ⟨hc.1, by omega⟩]
  · exact absurd hs (by norm_num)

/-- PLO is 2^l on levels l < 16 and 0 otherwise, so at most 2^15. -/
theorem plo_range (L : Layout segs h t.pp) (r : Nat) : 0 ≤ t.pp r 37 ∧ t.pp r 37 ≤ 32768 := by
  rw [L.plo]; split
  · rename_i hc
    have hk : r % h - 2 ≤ 15 := by omega
    have h1 : ((2 ^ (r % h - 2) : Nat) : Int) ≤ ((2 ^ 15 : Nat) : Int) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
    push_cast at h1; norm_num at h1
    exact ⟨by positivity, h1⟩
  · norm_num

/-- PHI is 2^(l-16) on levels 16 <= l <= h-3, so at most 2^13. -/
theorem phi_range (L : Layout segs h t.pp) (h32 : h ≤ 32) (r : Nat) : 0 ≤ t.pp r 38 ∧ t.pp r 38 ≤ 8192 := by
  have h2 := L.two_le
  rw [L.phi]; split
  · rename_i hc
    have hlt : r % h < h := Nat.mod_lt _ (by omega)
    have hk : r % h - 18 ≤ 13 := by omega
    have h1 : ((2 ^ (r % h - 18) : Nat) : Int) ≤ ((2 ^ 13 : Nat) : Int) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
    push_cast at h1; norm_num at h1
    exact ⟨by positivity, h1⟩
  · norm_num

/-- SOPW = ISACT * (1 - SCB - SCB2 - SLOCKW - SREGW) over the integers, hence 0/1. -/
theorem sopw_eq (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    t.main r 5395 = t.main r 2953 * ((((1 - t.pp r 6) - t.main r 4608) - t.main r 4374) - t.main r 4376) ∧
      (t.main r 5395 = 0 ∨ t.main r 5395 = 1) := by
  have h := G.sopw r hr
  simp only [g_sopw, Specie.Extracted.Placement.ogc12] at h
  obtain ⟨x1, x2, x3⟩ := cb_excl C B L G r hr
  have h4 := G.pin4 r hr; have h5 := G.pin5 r hr
  simp only [g_pin4, Specie.Extracted.OpStructure.ogc479, g_pin5, Specie.Extracted.OpStructure.ogc473] at h4 h5
  have oh := onehot C B G r hr
  have p6 := C.pp01 r 6 (by decide)
  have b0 := B.b 2953 (by decide) r hr; have b1 := B.b 4608 (by decide) r hr
  have b2 := B.b 4374 (by decide) r hr; have b3 := B.b 4376 (by decide) r hr
  have r3 := b01_range (B.b 4375 (by decide) r hr); have r4 := b01_range (B.b 2969 (by decide) r hr)
  have r5 := b01_range (B.b 2954 (by decide) r hr); have r8 := b01_range (B.b 2955 (by decide) r hr)
  have r6 := b01_range p6; have r1 := b01_range b1; have r2 := b01_range b2; have r7 := b01_range b3
  have z4 := lift2 C.prime h4 (by omega) (by omega)
  have z5 := lift2 C.prime h5 (by omega) (by omega)
  have c := C.main r 5395
  have hb : t.main r 2953 * ((((1 - t.pp r 6) - t.main r 4608) - t.main r 4374) - t.main r 4376) = 0 ∨
      t.main r 2953 * ((((1 - t.pp r 6) - t.main r 4608) - t.main r 4374) - t.main r 4376) = 1 := by
    clear h h4 h5
    rcases p6 with e | e <;> rcases b0 with f | f <;> rcases b1 with g | g <;> rcases b2 with k | k <;> rcases b3 with m | m <;>
      simp only [e, f, g, k, m, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self, zero_sub, add_zero, zero_add,
        true_or, or_true, eq_self_iff_true] at x1 x2 x3 z4 z5 oh ⊢ <;> omega
  have hz := lift1 C.prime h (by omega)
  constructor
  · linarith
  · omega

/-- OCM0 = sc0 * OUT over the integers, hence 0/1. -/
theorem ocm0_eq (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    t.main r 2967 = t.pp r 0 * t.main r 2959 ∧ (t.main r 2967 = 0 ∨ t.main r 2967 = 1) := by
  have h := G.ocm0 r hr
  simp only [g_ocm0, Specie.Extracted.SlastOut.ogc50] at h
  have p0 := C.pp01 r 0 (by decide); have b := (out_eq C B L G r hr).2
  have c := C.main r 2967
  have hb : t.pp r 0 * t.main r 2959 = 0 ∨ t.pp r 0 * t.main r 2959 = 1 := by
    rcases p0 with e | e <;> rcases b with f | f <;> simp [e, f]
  have hz := lift1 C.prime h (by omega)
  constructor
  · linarith
  · omega

/-- SFLRW is 0 or 1. -/
theorem sflrw_bool (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) (hT : segs * h ≤ t.T)
    (hTerm : Terminal t) (r : Nat) (hr : r < t.T) : t.main r 2968 = 0 ∨ t.main r 2968 = 1 := by
  have h := G.sflrw r hr
  simp only [g_sflrw, Specie.Extracted.SlastOut.ogc51] at h
  obtain ⟨he, ho⟩ := ocm0_eq C B L G r hr
  have c := C.main r 2968
  rcases ho with o | o
  · rw [o] at h; simp only [zero_mul, sub_zero] at h
    left; exact lift1 C.prime h (by omega)
  · have hout : t.main r 2959 ≠ 0 := by
      intro hz; rw [o, hz, mul_zero] at he; omega
    have hn := hasnext_out C B L G hpos hT hTerm r hr hout
    have hp := prevout_bool C B L G r hr
    rw [o] at h; simp only [one_mul] at h
    have hb : (t.main r 2965 + t.main r 2966) - t.main r 2965 * t.main r 2966 = 0 ∨
        (t.main r 2965 + t.main r 2966) - t.main r 2965 * t.main r 2966 = 1 := by
      rcases hn with e | e <;> rcases hp with f | f <;> simp [e, f]
    have hz := lift1 C.prime h (by omega)
    omega

/-- A row with SFLRW nonzero is an sc0 row of an output. -/
theorem sflrw_row (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (r : Nat) (hr : r < t.T)
    (hs : t.main r 2968 ≠ 0) : t.pp r 0 = 1 ∧ t.main r 2955 = 1 := by
  have h := G.sflrw r hr
  simp only [g_sflrw, Specie.Extracted.SlastOut.ogc51] at h
  obtain ⟨he, ho⟩ := ocm0_eq C B L G r hr
  have c := C.main r 2968
  have ho1 : t.main r 2967 = 1 := by
    rcases ho with o | o
    · rw [o] at h; simp only [zero_mul, sub_zero] at h; exact absurd (lift1 C.prime h (by omega)) hs
    · exact o
  rw [ho1] at he
  have p0 := C.pp01 r 0 (by decide); have b := out_eq C B L G r hr
  have hout : t.main r 2959 = 1 ∧ t.pp r 0 = 1 := by
    rcases p0 with e | e <;> rcases b.2 with f | f <;> simp [e, f] at he ⊢
  have hins : t.main r 2955 = 1 := by
    rcases B.b 2955 (by decide) r hr with f | f
    · rw [f, zero_mul] at b; omega
    · exact f
  exact ⟨hout.2, hins⟩

theorem idx_bounds (C : Canon t) (L : Layout segs h t.pp) (G : DerivGates t) (h3 : 3 ≤ h) (h32 : h ≤ 32) (hT : segs * h ≤ t.T)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    ∀ k, k ≤ h - 3 →
      (0 ≤ t.main (j * h + 2 + k) 5391 ∧ t.main (j * h + 2 + k) 5391 ≤ 65535 ∧
        (k < 16 → t.main (j * h + 2 + k) 5391 ≤ 2 ^ k - 1)) ∧
      (0 ≤ t.main (j * h + 2 + k) 5392 ∧ t.main (j * h + 2 + k) 5392 ≤ 16383 ∧
        (k < 16 → t.main (j * h + 2 + k) 5392 = 0) ∧ (16 ≤ k → t.main (j * h + 2 + k) 5392 ≤ 2 ^ (k - 16) - 1)) := by
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hsc0 : t.pp (j * h) 0 = 1 := by rw [L.sc0]; simp [Nat.mul_mod_left]; omega
  have hsc01 : t.pp (j * h) 1 = 0 := by rw [L.sc1]; simp [Nat.mul_mod_left]
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by rw [L.sc1]; simp [hmod 1 (by omega)]; omega
  have hsc1' : t.pp (j * h + 1) 0 = 0 := by rw [L.sc0]; simp [hmod 1 (by omega)]
  have r0 : t.main (j * h) 5391 = 0 ∧ t.main (j * h) 5392 = 0 := by
    have g1 := G.idxlo0 (j * h) (by omega); have g2 := G.idxhi0 (j * h) (by omega)
    simp only [g_idxlo0, Specie.Extracted.Placement.ogc13, g_idxhi0, Specie.Extracted.Placement.ogc14, hsc0, one_mul] at g1 g2
    have c1 := C.main (j * h) 5391; have c2 := C.main (j * h) 5392
    exact ⟨lift1 C.prime g1 (by omega), lift1 C.prime g2 (by omega)⟩
  have r1 : t.main (j * h + 1) 5391 = 0 ∧ t.main (j * h + 1) 5392 = 0 := by
    have g1 := modp_interior G.idxlo_hold (j * h) (by omega); have g2 := modp_interior G.idxhi_hold (j * h) (by omega)
    simp only [g_idxlo_hold, Specie.Extracted.Placement.ogc8, g_idxhi_hold, Specie.Extracted.Placement.ogc9, hsc0, hsc01, add_zero, one_mul] at g1 g2
    have c1 := C.main (j * h + 1) 5391; have c2 := C.main (j * h + 1) 5392
    have z1 := lift1 C.prime g1 (by omega); have z2 := lift1 C.prime g2 (by omega)
    omega
  have r2 : t.main (j * h + 2) 5391 = 0 ∧ t.main (j * h + 2) 5392 = 0 := by
    have g1 := modp_interior G.idxlo_hold (j * h + 1) (by omega); have g2 := modp_interior G.idxhi_hold (j * h + 1) (by omega)
    simp only [g_idxlo_hold, Specie.Extracted.Placement.ogc8, g_idxhi_hold, Specie.Extracted.Placement.ogc9, hsc1, hsc1', zero_add, one_mul] at g1 g2
    rw [show j * h + 1 + 1 = j * h + 2 by omega] at g1 g2
    have c1 := C.main (j * h + 2) 5391; have c2 := C.main (j * h + 2) 5392
    have z1 := lift1 C.prime g1 (by omega); have z2 := lift1 C.prime g2 (by omega)
    omega
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.add_zero]
    rw [r2.1, r2.2]; norm_num
  | succ k ih =>
    intro hk
    obtain ⟨⟨lo0, lo1, lo2⟩, hi0, hi1, hi2, hi3⟩ := ih (by omega)
    have hf : t.pp (j * h + 2 + k) 39 = 1 := by
      rw [L.fmid]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp [hmod (2 + k) (by omega)]; omega
    have hb := bit_gated C G (j * h + 2 + k) (by omega) (fmid_sm L _ hf)
    have hplo : t.pp (j * h + 2 + k) 37 = if k < 16 then 2 ^ k else 0 := by
      rw [L.plo]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp only [hmod (2 + k) (by omega)]
      by_cases hk16 : k < 16
      · rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos hk16]; congr 1; omega
      · rw [if_neg (by omega), if_neg hk16]
    have hphi : t.pp (j * h + 2 + k) 38 = if 16 ≤ k then 2 ^ (k - 16) else 0 := by
      rw [L.phi]; rw [show j * h + 2 + k = j * h + (2 + k) by omega]; simp only [hmod (2 + k) (by omega)]
      by_cases hk16 : 16 ≤ k
      · rw [if_pos ⟨by omega, by omega⟩, if_pos hk16]; congr 1; omega
      · rw [if_neg (by omega), if_neg hk16]
    have a1 := modp_interior G.idxlo_step (j * h + 2 + k) (by omega)
    have a2 := modp_interior G.idxhi_step (j * h + 2 + k) (by omega)
    simp only [g_idxlo_step, Specie.Extracted.Placement.ogc10, g_idxhi_step, Specie.Extracted.Placement.ogc11, hf, one_mul, hplo, hphi] at a1 a2
    rw [show j * h + 2 + (k + 1) = j * h + 2 + k + 1 by omega]
    have c1 := C.main (j * h + 2 + k + 1) 5391; have c2 := C.main (j * h + 2 + k + 1) 5392
    by_cases hk16 : k < 16
    · simp only [if_pos hk16, if_neg (show ¬ 16 ≤ k by omega), mul_zero, sub_zero] at a1 a2
      have hpk : (0:Int) < 2 ^ k := by positivity
      have hk2 : ((2 ^ k : Nat) : Int) ≤ ((2 ^ 15 : Nat) : Int) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show k ≤ 15 by omega)
      push_cast at hk2; norm_num at hk2
      have e2 : (2:Int) ^ (k + 1) = 2 * 2 ^ k := by ring
      have hl2 := lo2 hk16
      have z2 := lift1 C.prime a2 (by omega)
      have hz2 := hi2 hk16
      rcases hb with e | e <;> simp only [e, zero_mul, one_mul, sub_zero] at a1 <;> have z1 := lift1 C.prime a1 (by omega) <;>
        refine ⟨⟨by omega, by omega, fun _ => by omega⟩, by omega, by omega, fun _ => by omega, fun h16 => ?_⟩ <;>
        rw [show k + 1 - 16 = 0 by omega, pow_zero] <;> omega
    · simp only [if_neg hk16, if_pos (show 16 ≤ k by omega), mul_zero, sub_zero] at a1 a2
      have hpk : (0:Int) < 2 ^ (k - 16) := by positivity
      have hk2 : ((2 ^ (k - 16) : Nat) : Int) ≤ ((2 ^ 13 : Nat) : Int) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show k - 16 ≤ 13 by omega)
      push_cast at hk2; norm_num at hk2
      have e2 : (2:Int) ^ (k + 1 - 16) = 2 * 2 ^ (k - 16) := by rw [show k + 1 - 16 = k - 16 + 1 by omega]; ring
      have hh3 := hi3 (by omega)
      have z1 := lift1 C.prime a1 (by omega)
      rcases hb with e | e <;> simp only [e, zero_mul, one_mul, sub_zero] at a2 <;> have z2 := lift1 C.prime a2 (by omega) <;>
        exact ⟨⟨by omega, by omega, fun _ => by omega⟩, by omega, by omega, fun _ => by omega, fun _ => by omega⟩

/-- The slot accumulators are bounded on a real fold row. -/
theorem idx_gated (C : Canon t) (L : Layout segs h t.pp) (G : DerivGates t) (h3 : 3 ≤ h) (h32 : h ≤ 32) (hT : segs * h ≤ t.T)
    (r : Nat) (hreal : r < segs * h) (h2 : 2 ≤ r % h) :
    (0 ≤ t.main r 5391 ∧ t.main r 5391 ≤ 65535) ∧ (0 ≤ t.main r 5392 ∧ t.main r 5392 ≤ 16383) := by
  have hpos : 0 < h := by omega
  have hlt : r % h < h := Nat.mod_lt _ hpos
  have hdm := Nat.div_add_mod r h
  have hj : r / h < segs := by rw [Nat.div_lt_iff_lt_mul hpos]; exact hreal
  have hj' : (r / h + 1) * h ≤ segs * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hj)
  have e : r / h * h + 2 + (r % h - 2) = r := by rw [Nat.mul_comm]; omega
  have := idx_bounds C L G h3 h32 hT (r / h) hj' (r % h - 2) (by omega)
  rw [e] at this
  exact ⟨⟨this.1.1, this.1.2.1⟩, this.2.1, this.2.2.1⟩

/-- A row with a preprocessed fold selector is a real row of level at least 2. -/
theorem fmid_real (L : Layout segs h t.pp) (r : Nat) (h39 : t.pp r 39 = 1) : r < segs * h ∧ 2 ≤ r % h := by
  rw [L.fmid] at h39; split at h39
  · rename_i hc; exact ⟨hc.1, hc.2.1⟩
  · exact absurd h39 (by norm_num)
theorem smlast_real (L : Layout segs h t.pp) (h3 : 3 ≤ h) (r : Nat) (hs : t.pp r 3 = 1) : r < segs * h ∧ 2 ≤ r % h := by
  rw [L.smlast] at hs; split at hs
  · rename_i hc; exact ⟨hc.1, by omega⟩
  · exact absurd hs (by norm_num)


/-- Amount limbs are 16-bit on an sc0 row that is not a register. -/
theorem amt16_of_sc0 (C : Canon t) (B : Bools t) (G : DerivGates t) (r : Nat) (hr : r < t.T) (h0 : t.pp r 0 = 1)
    (hreg : t.main r 4376 = 0) : (0 ≤ t.main r 0 ∧ t.main r 0 ≤ 65535) ∧ (0 ≤ t.main r 1 ∧ t.main r 1 ≤ 65535) := by
  have a0 := G.amt_lo r hr; have a1 := G.amt_hi r hr
  simp only [g_amt_lo, Specie.Extracted.Amount.ogc0, g_amt_hi, Specie.Extracted.Amount.ogc1, h0, hreg, sub_zero, one_mul, mul_one] at a0 a1
  have c0 := C.main r 0; have c1 := C.main r 1
  have b2887 := b01_range (B.b 2887 (by decide) r hr)
  have b2888 := b01_range (B.b 2888 (by decide) r hr)
  have b2889 := b01_range (B.b 2889 (by decide) r hr)
  have b2890 := b01_range (B.b 2890 (by decide) r hr)
  have b2891 := b01_range (B.b 2891 (by decide) r hr)
  have b2892 := b01_range (B.b 2892 (by decide) r hr)
  have b2893 := b01_range (B.b 2893 (by decide) r hr)
  have b2894 := b01_range (B.b 2894 (by decide) r hr)
  have b2895 := b01_range (B.b 2895 (by decide) r hr)
  have b2896 := b01_range (B.b 2896 (by decide) r hr)
  have b2897 := b01_range (B.b 2897 (by decide) r hr)
  have b2898 := b01_range (B.b 2898 (by decide) r hr)
  have b2899 := b01_range (B.b 2899 (by decide) r hr)
  have b2900 := b01_range (B.b 2900 (by decide) r hr)
  have b2901 := b01_range (B.b 2901 (by decide) r hr)
  have b2902 := b01_range (B.b 2902 (by decide) r hr)
  have b2903 := b01_range (B.b 2903 (by decide) r hr)
  have b2904 := b01_range (B.b 2904 (by decide) r hr)
  have b2905 := b01_range (B.b 2905 (by decide) r hr)
  have b2906 := b01_range (B.b 2906 (by decide) r hr)
  have b2907 := b01_range (B.b 2907 (by decide) r hr)
  have b2908 := b01_range (B.b 2908 (by decide) r hr)
  have b2909 := b01_range (B.b 2909 (by decide) r hr)
  have b2910 := b01_range (B.b 2910 (by decide) r hr)
  have b2911 := b01_range (B.b 2911 (by decide) r hr)
  have b2912 := b01_range (B.b 2912 (by decide) r hr)
  have b2913 := b01_range (B.b 2913 (by decide) r hr)
  have b2914 := b01_range (B.b 2914 (by decide) r hr)
  have b2915 := b01_range (B.b 2915 (by decide) r hr)
  have b2916 := b01_range (B.b 2916 (by decide) r hr)
  have b2917 := b01_range (B.b 2917 (by decide) r hr)
  have b2918 := b01_range (B.b 2918 (by decide) r hr)
  have z0 := lift1 C.prime a0 (by omega); have z1 := lift1 C.prime a1 (by omega)
  omega

/-- The amount limbs on row 0 (SGEN) are 16-bit. -/
theorem amt_row0 (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) (r : Nat) (hr : r < t.T)
    (h7 : t.pp r 7 = 1) : (0 ≤ t.main r 0 ∧ t.main r 0 ≤ 65535) ∧ (0 ≤ t.main r 1 ∧ t.main r 1 ≤ 65535) := by
  have hr0 : r = 0 := by rw [L.sgen] at h7; split at h7 <;> [assumption; exact absurd h7 (by norm_num)]
  subst hr0
  have hsc0 := L.sc0_zero hpos
  have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by have := L.two_le; omega)]
  have h4 := G.pin4 0 hr
  simp only [g_pin4, Specie.Extracted.OpStructure.ogc479, h6, one_mul] at h4
  have r1 := b01_range (B.b 4374 (by decide) 0 hr); have r2 := b01_range (B.b 4376 (by decide) 0 hr)
  have r3 := b01_range (B.b 4375 (by decide) 0 hr); have r4 := b01_range (B.b 2969 (by decide) 0 hr)
  have z4 := lift1 C.prime h4 (by omega)
  exact amt16_of_sc0 C B G 0 hr hsc0 (by omega)

/-- On the sc0 row of a coinbase segment the amount limbs are 16-bit. -/
theorem cb_row_amt (C : Canon t) (B : Bools t) (G : DerivGates t) (r : Nat) (hr : r < t.T) (h0 : t.pp r 0 = 1)
    (hsel : t.pp r 6 = 1 ∨ t.main r 4608 = 1) :
    (0 ≤ t.main r 0 ∧ t.main r 0 ≤ 65535) ∧ (0 ≤ t.main r 1 ∧ t.main r 1 ≤ 65535) := by
  have r1 := b01_range (B.b 4374 (by decide) r hr); have r2 := b01_range (B.b 4376 (by decide) r hr)
  have r3 := b01_range (B.b 4375 (by decide) r hr); have r4 := b01_range (B.b 2969 (by decide) r hr)
  have r5 := b01_range (B.b 2954 (by decide) r hr)
  rcases hsel with h6 | h6
  · have h4 := G.pin4 r hr
    simp only [g_pin4, Specie.Extracted.OpStructure.ogc479, h6, one_mul] at h4
    have z4 := lift1 C.prime h4 (by omega)
    exact amt16_of_sc0 C B G r hr h0 (by omega)
  · have h5 := G.pin5 r hr
    simp only [g_pin5, Specie.Extracted.OpStructure.ogc473, h6, one_mul] at h5
    have z5 := lift1 C.prime h5 (by omega)
    exact amt16_of_sc0 C B G r hr h0 (by omega)

/-- The coinbase-sum accumulator limbs are sums of at most two 16-bit summands. -/
theorem acb_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) :
    ∀ r, r < t.T →
      (0 ≤ t.main r 531 ∧ t.main r 531 ≤ 131070 ∧ (r < h → t.main r 531 ≤ 65535)) ∧
      (0 ≤ t.main r 532 ∧ t.main r 532 ≤ 131070 ∧ (r < h → t.main r 532 ≤ 65535)) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.acb_seed_lo 0 h0; have g2 := G.acb_seed_hi 0 h0
    have h7 := L.sgen_zero; have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    obtain ⟨-, -, x3⟩ := cb_excl C B L G 0 h0
    have hscb2 : t.main 0 4608 = 0 := by rw [h6, one_mul] at x3; exact x3
    simp only [g_acb_seed_lo, Specie.Extracted.AcbBind.ogc2, g_acb_seed_hi, Specie.Extracted.AcbBind.ogc3, h7, h6, hscb2, add_zero, one_mul] at g1 g2
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 531; have c2 := C.main 0 532
    have z1 := lift1 C.prime g1 (by omega); have z2 := lift1 C.prime g2 (by omega)
    omega
  | succ r ih =>
    intro hr
    obtain ⟨⟨l0, l1, l2⟩, m0, m1, m2⟩ := ih (by omega)
    have g1 := modp_interior G.acb_step_lo r hr; have g2 := modp_interior G.acb_step_hi r hr
    simp only [g_acb_step_lo, Specie.Extracted.AcbBind.ogc0, g_acb_step_hi, Specie.Extracted.AcbBind.ogc1, one_mul] at g1 g2
    have c1 := C.main (r + 1) 531; have c2 := C.main (r + 1) 532
    have p0 := C.pp01 (r + 1) 0 (by decide); have p6 := C.pp01 (r + 1) 6 (by decide)
    have b6 := B.b 4608 (by decide) (r + 1) hr
    have hp6 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 6 = 0 := by
      intro hs; rw [L.sc0] at hs; rw [L.scb]
      split at hs
      · rename_i hc; rw [if_neg]; intro hlt; have := Nat.mod_eq_of_lt hlt; omega
      · exact absurd hs (by norm_num)
    have hamt : t.pp (r + 1) 0 = 1 → t.main (r + 1) 4608 = 1 →
        (0 ≤ t.main (r + 1) 0 ∧ t.main (r + 1) 0 ≤ 65535) ∧ (0 ≤ t.main (r + 1) 1 ∧ t.main (r + 1) 1 ≤ 65535) := by
      intro hs hb
      have h5 := G.pin5 (r + 1) hr
      simp only [g_pin5, Specie.Extracted.OpStructure.ogc473, hb, one_mul] at h5
      have r1 := b01_range (B.b 4374 (by decide) (r + 1) hr); have r2 := b01_range (B.b 4376 (by decide) (r + 1) hr)
      have r3 := b01_range (B.b 4375 (by decide) (r + 1) hr); have r4 := b01_range (B.b 2969 (by decide) (r + 1) hr)
      have r5 := b01_range (B.b 2954 (by decide) (r + 1) hr)
      have z5 := lift1 C.prime h5 (by omega)
      exact amt16_of_sc0 C B G (r + 1) hr hs (by omega)
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, add_zero] at g1 g2
      have z1 := lift1 C.prime g1 (by omega); have z2 := lift1 C.prime g2 (by omega)
      refine ⟨⟨by omega, by omega, fun hlt => by have := l2 (by omega); omega⟩, by omega, by omega, fun hlt => by have := m2 (by omega); omega⟩
    · have e6 := hp6 e0
      have hsc : r + 1 < segs * h ∧ (r + 1) % h = 0 := by
        have hs := e0; rw [L.sc0] at hs; split at hs
        · rename_i hc; exact hc
        · exact absurd hs (by norm_num)
      have hge : h ≤ r + 1 := by
        by_contra hlt; push_neg at hlt; have := Nat.mod_eq_of_lt hlt; omega
      have hseg1 : t.main (r + 1) 4608 = 1 → r < h := by
        intro hs
        have h6' := G.seg1 (r + 1) hr
        simp only [g_seg1, Specie.Extracted.OpStructure.ogc475, hs, one_mul] at h6'
        have q36 := C.pp01 (r + 1) 36 (by decide)
        have z := lift1 C.prime h6' (by rcases q36 with e | e <;> simp [e])
        have e36 : t.pp (r + 1) 36 = 1 := by omega
        rw [L.is_seg1] at e36; split at e36
        · rename_i hc
          have hm := Nat.mod_eq_sub_mod hge
          rw [Nat.mod_eq_of_lt (by omega : r + 1 - h < h)] at hm
          omega
        · exact absurd e36 (by norm_num)
      rcases b6 with e4 | e4
      · simp only [e0, e6, e4, zero_add, add_zero, one_mul, mul_zero, zero_mul] at g1 g2
        have z1 := lift1 C.prime g1 (by omega); have z2 := lift1 C.prime g2 (by omega)
        refine ⟨⟨by omega, by omega, fun hlt => by omega⟩, by omega, by omega, fun hlt => by omega⟩
      · obtain ⟨a0, a1⟩ := hamt e0 e4
        have hlt := hseg1 e4
        have l2' := l2 hlt; have m2' := m2 hlt
        simp only [e0, e6, e4, zero_add, add_zero, one_mul, mul_one] at g1 g2
        have z1 := lift1 C.prime g1 (by omega); have z2 := lift1 C.prime g2 (by omega)
        refine ⟨⟨by omega, by omega, fun hlt => by omega⟩, by omega, by omega, fun hlt => by omega⟩

set_option maxRecDepth 16000 in
/-- The coinbase-sum public input limbs are pinned on the SFIN row to bounded constants. -/
theorem pub24_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) (hT : segs * h ≤ t.T) :
    (0 ≤ t.pub_ 24 ∧ t.pub_ 24 ≤ 581876) ∧ (0 ≤ t.pub_ 25 ∧ t.pub_ 25 ≤ 1517) := by
  have hf : segs * h - 1 < t.T := by omega
  have h8 := L.sfin_last_real hpos
  have g1 := G.em_pub24 (segs * h - 1) hf; have g2 := G.em_pub25 (segs * h - 1) hf
  simp only [g_em_pub24, Specie.Extracted.Emission.ogc106, g_em_pub25, Specie.Extracted.Emission.ogc107, h8, one_mul] at g1 g2
  have u24 := C.pub 24; have u25 := C.pub 25
  have e0 := b01_range (B.b 5766 (by decide) _ hf)
  have e1 := b01_range (B.b 5767 (by decide) _ hf)
  have e2 := b01_range (B.b 5768 (by decide) _ hf)
  have e3 := b01_range (B.b 5769 (by decide) _ hf)
  have e4 := b01_range (B.b 5770 (by decide) _ hf)
  have e5 := b01_range (B.b 5771 (by decide) _ hf)
  have e6 := b01_range (B.b 5772 (by decide) _ hf)
  have e7 := b01_range (B.b 5773 (by decide) _ hf)
  have e8 := b01_range (B.b 5774 (by decide) _ hf)
  have e9 := b01_range (B.b 5775 (by decide) _ hf)
  have e10 := b01_range (B.b 5776 (by decide) _ hf)
  have e11 := b01_range (B.b 5777 (by decide) _ hf)
  have e12 := b01_range (B.b 5778 (by decide) _ hf)
  have e13 := b01_range (B.b 5779 (by decide) _ hf)
  have e14 := b01_range (B.b 5780 (by decide) _ hf)
  have e15 := b01_range (B.b 5781 (by decide) _ hf)
  have e16 := b01_range (B.b 5782 (by decide) _ hf)
  have e17 := b01_range (B.b 5783 (by decide) _ hf)
  have e18 := b01_range (B.b 5784 (by decide) _ hf)
  have e19 := b01_range (B.b 5785 (by decide) _ hf)
  have e20 := b01_range (B.b 5786 (by decide) _ hf)
  have e21 := b01_range (B.b 5787 (by decide) _ hf)
  have e22 := b01_range (B.b 5788 (by decide) _ hf)
  have e23 := b01_range (B.b 5789 (by decide) _ hf)
  have e24 := b01_range (B.b 5790 (by decide) _ hf)
  have e25 := b01_range (B.b 5791 (by decide) _ hf)
  have e26 := b01_range (B.b 5792 (by decide) _ hf)
  have z1 := lift1 C.prime g1 (by omega); have z2 := lift1 C.prime g2 (by omega)
  omega

set_option maxRecDepth 16000 in
theorem pub_bf_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) (hT : segs * h ≤ t.T) :
    (0 ≤ t.pub_ 90 ∧ t.pub_ 90 ≤ 65537) ∧ (0 ≤ t.pub_ 91 ∧ t.pub_ 91 ≤ 65535) := by
  have hf : segs * h - 1 < t.T := by omega
  have h8 := L.sfin_last_real hpos
  have g1 := G.bf_lo (segs * h - 1) hf; have g2 := G.bf_hi (segs * h - 1) hf
  simp only [g_bf_lo, Specie.Extracted.BaseFeeNext.ogc338, g_bf_hi, Specie.Extracted.BaseFeeNext.ogc344, h8, one_mul] at g1 g2
  have u90 := C.pub 90; have u91 := C.pub 91
  have b5329 := b01_range (B.b 5329 (by decide) (segs * h - 1) hf)
  have b5330 := b01_range (B.b 5330 (by decide) (segs * h - 1) hf)
  have b5331 := b01_range (B.b 5331 (by decide) (segs * h - 1) hf)
  have b5332 := b01_range (B.b 5332 (by decide) (segs * h - 1) hf)
  have b5333 := b01_range (B.b 5333 (by decide) (segs * h - 1) hf)
  have b5334 := b01_range (B.b 5334 (by decide) (segs * h - 1) hf)
  have b5335 := b01_range (B.b 5335 (by decide) (segs * h - 1) hf)
  have b5336 := b01_range (B.b 5336 (by decide) (segs * h - 1) hf)
  have b5337 := b01_range (B.b 5337 (by decide) (segs * h - 1) hf)
  have b5338 := b01_range (B.b 5338 (by decide) (segs * h - 1) hf)
  have b5339 := b01_range (B.b 5339 (by decide) (segs * h - 1) hf)
  have b5340 := b01_range (B.b 5340 (by decide) (segs * h - 1) hf)
  have b5341 := b01_range (B.b 5341 (by decide) (segs * h - 1) hf)
  have b5342 := b01_range (B.b 5342 (by decide) (segs * h - 1) hf)
  have b5343 := b01_range (B.b 5343 (by decide) (segs * h - 1) hf)
  have b5344 := b01_range (B.b 5344 (by decide) (segs * h - 1) hf)
  have b5345 := b01_range (B.b 5345 (by decide) (segs * h - 1) hf)
  have b5346 := b01_range (B.b 5346 (by decide) (segs * h - 1) hf)
  have b5347 := b01_range (B.b 5347 (by decide) (segs * h - 1) hf)
  have b5348 := b01_range (B.b 5348 (by decide) (segs * h - 1) hf)
  have b5349 := b01_range (B.b 5349 (by decide) (segs * h - 1) hf)
  have b5350 := b01_range (B.b 5350 (by decide) (segs * h - 1) hf)
  have b5351 := b01_range (B.b 5351 (by decide) (segs * h - 1) hf)
  have b5352 := b01_range (B.b 5352 (by decide) (segs * h - 1) hf)
  have b5353 := b01_range (B.b 5353 (by decide) (segs * h - 1) hf)
  have b5354 := b01_range (B.b 5354 (by decide) (segs * h - 1) hf)
  have b5355 := b01_range (B.b 5355 (by decide) (segs * h - 1) hf)
  have b5356 := b01_range (B.b 5356 (by decide) (segs * h - 1) hf)
  have b5357 := b01_range (B.b 5357 (by decide) (segs * h - 1) hf)
  have b5358 := b01_range (B.b 5358 (by decide) (segs * h - 1) hf)
  have b5359 := b01_range (B.b 5359 (by decide) (segs * h - 1) hf)
  have b5360 := b01_range (B.b 5360 (by decide) (segs * h - 1) hf)
  have s6 := B.b 5386 (by decide) (segs * h - 1) hf; have s7 := B.b 5387 (by decide) (segs * h - 1) hf
  rcases s6 with e6 | e6 <;> rcases s7 with e7 | e7 <;>
    simp only [e6, e7, zero_mul, one_mul, sub_zero, add_zero, mul_zero] at g1 g2 <;>
    have z1 := lift1 C.prime g1 (by omega) <;> have z2 := lift1 C.prime g2 (by omega) <;> omega

set_option maxRecDepth 16000 in
/-- On a tx-end row the per-tx input and output counts are at most 32. -/
theorem count_cap (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hH : t.T ≤ 1073741824)
    (r : Nat) (hr : r < t.T) (hs : t.main r 2963 ≠ 0) :
    (0 ≤ t.main r 4827 ∧ t.main r 4827 ≤ 32) ∧ (0 ≤ t.main r 4828 ∧ t.main r 4828 ≤ 32) := by
  have g1 := G.cap_nin r hr; have g2 := G.cap_nout r hr
  simp only [g_cap_nin, Specie.Extracted.Cap.ogc0, g_cap_nout, Specie.Extracted.Cap.ogc1] at g1 g2
  have cs := C.main r 2963
  have n1 := nin_range C B L G hH r hr; have n2 := nout_range C B L G hH r hr
  have b4829 := b01_range (B.b 4829 (by decide) r hr)
  have b4830 := b01_range (B.b 4830 (by decide) r hr)
  have b4831 := b01_range (B.b 4831 (by decide) r hr)
  have b4832 := b01_range (B.b 4832 (by decide) r hr)
  have b4833 := b01_range (B.b 4833 (by decide) r hr)
  have b4834 := b01_range (B.b 4834 (by decide) r hr)
  have b4835 := b01_range (B.b 4835 (by decide) r hr)
  have b4836 := b01_range (B.b 4836 (by decide) r hr)
  have b4837 := b01_range (B.b 4837 (by decide) r hr)
  have b4838 := b01_range (B.b 4838 (by decide) r hr)
  have b4839 := b01_range (B.b 4839 (by decide) r hr)
  have b4840 := b01_range (B.b 4840 (by decide) r hr)
  have z1 : (t.main r 2963 * ((t.main r 4827 + (((((((0) + (t.main r 4829 * (1))) + (t.main r 4830 * (2))) + (t.main r 4831 * (4))) + (t.main r 4832 * (8))) + (t.main r 4833 * (16))) + (t.main r 4834 * (32)))) - (32))) = 0 :=
    mul_liftable_gated C.prime (bounded_liftable _ (by omega)) (fun _ => bounded_liftable _ (by omega)) g1
  have z2 : (t.main r 2963 * ((t.main r 4828 + (((((((0) + (t.main r 4835 * (1))) + (t.main r 4836 * (2))) + (t.main r 4837 * (4))) + (t.main r 4838 * (8))) + (t.main r 4839 * (16))) + (t.main r 4840 * (32)))) - (32))) = 0 :=
    mul_liftable_gated C.prime (bounded_liftable _ (by omega)) (fun _ => bounded_liftable _ (by omega)) g2
  rcases mul_eq_zero.mp z1 with h0 | h0
  · exact absurd h0 hs
  rcases mul_eq_zero.mp z2 with h0' | h0'
  · exact absurd h0' hs
  omega

/-- The per-tx output selector is 0 or 1, and 1 only on an active non-register output row. -/
theorem out_sel01 (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    ((t.main r 2955 - t.pp r 6) - t.main r 4608) - t.main r 4375 = 0 ∨
      (((t.main r 2955 - t.pp r 6) - t.main r 4608) - t.main r 4375 = 1 ∧ t.main r 2955 = 1 ∧ t.main r 4376 = 0) := by
  have hins := cb_ins C B G r hr; obtain ⟨x5, x6⟩ := ins_impl C B G r hr
  obtain ⟨x1, x2, x3⟩ := cb_excl C B L G r hr
  have bi := B.b 2955 (by decide) r hr; have b3 := B.b 4375 (by decide) r hr; have b6 := B.b 4608 (by decide) r hr
  have p6 := C.pp01 r 6 (by decide)
  have oh := onehot C B G r hr
  have r0 := b01_range (B.b 2954 (by decide) r hr); have r2 := b01_range (B.b 2969 (by decide) r hr)
  have r3 := b01_range (B.b 4374 (by decide) r hr); have r4 := b01_range (B.b 4376 (by decide) r hr)
  rcases bi with e | e <;> rcases b3 with f | f <;> rcases b6 with g | g <;> rcases p6 with k | k <;>
    simp only [e, f, g, k, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self, zero_sub, true_or, or_true, true_and, and_true,
      false_or, or_false] at hins x1 x2 x3 x5 x6 ⊢ <;> omega

/-- The block output selector is 0 or 1, and 1 only on a non-register row. -/
theorem bout_sel01 (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (r : Nat) (hr : r < t.T) :
    (((t.main r 2955 - t.pp r 6) - t.main r 4608) + t.main r 4374) - t.main r 4375 = 0 ∨
      ((((t.main r 2955 - t.pp r 6) - t.main r 4608) + t.main r 4374) - t.main r 4375 = 1 ∧ t.main r 4376 = 0) := by
  have hins := cb_ins C B G r hr; obtain ⟨x5, x6⟩ := ins_impl C B G r hr
  obtain ⟨x1, x2, x3⟩ := cb_excl C B L G r hr
  have h4 := G.pin4 r hr
  simp only [g_pin4, Specie.Extracted.OpStructure.ogc479] at h4
  have bi := B.b 2955 (by decide) r hr; have b3 := B.b 4375 (by decide) r hr; have b6 := B.b 4608 (by decide) r hr
  have bl := B.b 4374 (by decide) r hr; have p6 := C.pp01 r 6 (by decide)
  have oh := onehot C B G r hr
  have r0 := b01_range (B.b 2954 (by decide) r hr); have r2 := b01_range (B.b 2969 (by decide) r hr)
  have r4 := b01_range (B.b 4376 (by decide) r hr); have r3 := b01_range b3; have rl := b01_range bl; have r6 := b01_range p6
  have z4 := lift2 C.prime h4 (by omega) (by omega)
  rcases bi with e | e <;> rcases b3 with f | f <;> rcases b6 with g | g <;> rcases p6 with k | k <;> rcases bl with m | m <;>
    simp only [e, f, g, k, m, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self, zero_sub, add_zero, zero_add, true_or, or_true,
      true_and, and_true, false_or, or_false] at hins x1 x2 x3 x5 x6 z4 ⊢ <;> omega

/-- Under the class height bound, 65535 * (r / h + 1) is at most 904264930. -/
theorem txsum_bound (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) (r : Nat) (hr : r < t.T) :
    (65535:Int) * ((r / h : Nat) + 1) ≤ 904264930 := by
  have h1 : r / h ≤ 262143 / 19 := Nat.div_le_div (by omega) h19 (by norm_num)
  norm_num at h1
  omega

theorem tsin_lo_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 538 ∧ t.main r 538 ≤ 65535 * ((r / h : Nat) + 1) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.tsin_lo0 0 h0
    have h7 := L.sgen_zero; have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 538
    simp only [Nat.zero_div, Nat.zero_add, mul_one]
    have bd := B.b 2954 (by decide) 0 h0
    simp only [g_tsin_lo0, Specie.Extracted.TxSums.ogc20, h7, one_mul] at g1
    have hz := lift1 C.prime g1 (by rcases bd with e | e <;> simp only [e, zero_mul, one_mul, sub_zero] <;> omega)
    rcases bd with e | e <;> simp only [e, zero_mul, one_mul] at hz <;> omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have g1 := modp_interior G.tsin_lo_step r hr
    simp only [g_tsin_lo_step, Specie.Extracted.TxSums.ogc8, one_mul] at g1
    have c1 := C.main (r + 1) 538; have ca := C.main (r + 1) 0
    have p0 := C.pp01 (r + 1) 0 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hsc : t.pp (r + 1) 0 = 1 → (r + 1) < segs * h ∧ (r + 1) % h = 0 := by
      intro hs; rw [L.sc0] at hs; split at hs
      · rename_i hc; exact hc
      · exact absurd hs (by norm_num)
    have hsucc : t.pp (r + 1) 0 = 1 → (r + 1) / h = r / h + 1 := fun hs =>
      Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (hsc hs).2)
    have hsc0 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 0 = 1 := fun hs => hs
    have hm : (65535:Int) * ((r / h : Nat) + 1) ≤ 65535 * (((r + 1) / h : Nat) + 1) := by
      have := hmono; omega
    have hb1 := txsum_bound hT18 h19 r (by omega); have hb2 := txsum_bound hT18 h19 (r + 1) hr
    have bd := B.b 2954 (by decide) (r + 1) hr
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    · have hsucc := hsucc e0
      have hst := (stxs_eq C B G (r + 1) hr).2
      rcases bd with e | e
      · simp only [e0, e, one_mul, zero_mul, mul_zero, add_zero] at g1
        rcases hst with f | f <;> simp only [f, mul_zero, mul_one, sub_zero, sub_self] at g1 <;>
          have hz := lift1 C.prime g1 (by omega) <;> omega
      ·
        have oh := onehot C B G (r + 1) hr
        have r1 := b01_range (B.b 2955 (by decide) (r + 1) hr); have r2 := b01_range (B.b 2969 (by decide) (r + 1) hr)
        have r3 := b01_range (B.b 4374 (by decide) (r + 1) hr); have r4 := b01_range (B.b 4376 (by decide) (r + 1) hr)
        obtain ⟨a0, a1⟩ := amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) (by omega)
        simp only [e0, e, one_mul, mul_one] at g1
        rcases hst with f | f <;> simp only [f, mul_zero, mul_one, sub_zero, sub_self] at g1 <;>
          have hz := lift1 C.prime g1 (by omega) <;> omega

theorem tsin_hi_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 539 ∧ t.main r 539 ≤ 65535 * ((r / h : Nat) + 1) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.tsin_hi0 0 h0
    have h7 := L.sgen_zero; have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 539
    simp only [Nat.zero_div, Nat.zero_add, mul_one]
    have bd := B.b 2954 (by decide) 0 h0
    simp only [g_tsin_hi0, Specie.Extracted.TxSums.ogc21, h7, one_mul] at g1
    have hz := lift1 C.prime g1 (by rcases bd with e | e <;> simp only [e, zero_mul, one_mul, sub_zero] <;> omega)
    rcases bd with e | e <;> simp only [e, zero_mul, one_mul] at hz <;> omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have g1 := modp_interior G.tsin_hi_step r hr
    simp only [g_tsin_hi_step, Specie.Extracted.TxSums.ogc9, one_mul] at g1
    have c1 := C.main (r + 1) 539; have ca := C.main (r + 1) 1
    have p0 := C.pp01 (r + 1) 0 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hsc : t.pp (r + 1) 0 = 1 → (r + 1) < segs * h ∧ (r + 1) % h = 0 := by
      intro hs; rw [L.sc0] at hs; split at hs
      · rename_i hc; exact hc
      · exact absurd hs (by norm_num)
    have hsucc : t.pp (r + 1) 0 = 1 → (r + 1) / h = r / h + 1 := fun hs =>
      Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (hsc hs).2)
    have hsc0 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 0 = 1 := fun hs => hs
    have hm : (65535:Int) * ((r / h : Nat) + 1) ≤ 65535 * (((r + 1) / h : Nat) + 1) := by
      have := hmono; omega
    have hb1 := txsum_bound hT18 h19 r (by omega); have hb2 := txsum_bound hT18 h19 (r + 1) hr
    have bd := B.b 2954 (by decide) (r + 1) hr
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    · have hsucc := hsucc e0
      have hst := (stxs_eq C B G (r + 1) hr).2
      rcases bd with e | e
      · simp only [e0, e, one_mul, zero_mul, mul_zero, add_zero] at g1
        rcases hst with f | f <;> simp only [f, mul_zero, mul_one, sub_zero, sub_self] at g1 <;>
          have hz := lift1 C.prime g1 (by omega) <;> omega
      ·
        have oh := onehot C B G (r + 1) hr
        have r1 := b01_range (B.b 2955 (by decide) (r + 1) hr); have r2 := b01_range (B.b 2969 (by decide) (r + 1) hr)
        have r3 := b01_range (B.b 4374 (by decide) (r + 1) hr); have r4 := b01_range (B.b 4376 (by decide) (r + 1) hr)
        obtain ⟨a0, a1⟩ := amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) (by omega)
        simp only [e0, e, one_mul, mul_one] at g1
        rcases hst with f | f <;> simp only [f, mul_zero, mul_one, sub_zero, sub_self] at g1 <;>
          have hz := lift1 C.prime g1 (by omega) <;> omega

set_option maxRecDepth 16000 in
/-- The per-tx input sum is at most 65535 times the per-tx input count on every row. -/
theorem tsin_le_nin (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hH : t.T ≤ 1073741824) (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → t.main r 538 ≤ 65535 * t.main r 4827 ∧ t.main r 539 ≤ 65535 * t.main r 4827 := by
  have h2 := L.two_le
  have aL := tsin_lo_range C B L G hpos hT18 h19
  have aH := tsin_hi_range C B L G hpos hT18 h19
  have aN := nin_range C B L G hH
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.tsin_lo0 0 h0; have g2 := G.tsin_hi0 0 h0; have g3 := G.nin0 0 h0
    have h7 := L.sgen_zero
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 538; have c2 := C.main 0 539; have c3 := C.main 0 4827
    simp only [g_tsin_lo0, Specie.Extracted.TxSums.ogc20, g_tsin_hi0, Specie.Extracted.TxSums.ogc21, g_nin0, Specie.Extracted.OpSelectors.ogc18, h7, one_mul] at g1 g2 g3
    have bd := B.b 2954 (by decide) 0 h0
    have z1 := lift1 C.prime g1 (by rcases bd with e | e <;> simp only [e, zero_mul, one_mul] <;> omega)
    have z2 := lift1 C.prime g2 (by rcases bd with e | e <;> simp only [e, zero_mul, one_mul] <;> omega)
    have z3 := lift1 C.prime g3 (by rcases bd with e | e <;> simp only [e] <;> omega)
    rcases bd with e | e <;> simp only [e, zero_mul, one_mul] at z1 z2 z3 <;> omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have g1 := modp_interior G.tsin_lo_step r hr
    have g2 := modp_interior G.tsin_hi_step r hr
    have g3 := modp_interior G.nin_step r hr
    simp only [g_tsin_lo_step, Specie.Extracted.TxSums.ogc8, g_tsin_hi_step, Specie.Extracted.TxSums.ogc9, g_nin_step, Specie.Extracted.TxSums.ogc2, one_mul] at g1 g2 g3
    have c1 := C.main (r + 1) 538; have c2 := C.main (r + 1) 539; have c3 := C.main (r + 1) 4827
    have hb1 := txsum_bound hT18 h19 r (by omega)
    have aLr := aL r (by omega); have aHr := aH r (by omega); have aNr := aN r (by omega)
    have p0 := C.pp01 (r + 1) 0 (by decide)
    have hst := (stxs_eq C B G (r + 1) hr).2
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero] at g1 g2 g3
      have z1 := lift1 C.prime g1 (by omega)
      have z2 := lift1 C.prime g2 (by omega)
      have z3 := lift1 C.prime g3 (by omega)
      omega
    · have bd := B.b 2954 (by decide) (r + 1) hr
      rcases bd with e | e
      · simp only [e0, e, one_mul, zero_mul, mul_zero, add_zero] at g1 g2 g3
        rcases hst with f | f <;>
          simp only [f, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self] at g1 g2 g3 <;>
          have z1 := lift1 C.prime g1 (by omega) <;>
          have z2 := lift1 C.prime g2 (by omega) <;>
          have z3 := lift1 C.prime g3 (by omega) <;> omega
      ·
        have oh := onehot C B G (r + 1) hr
        have r1 := b01_range (B.b 2955 (by decide) (r + 1) hr)
        have r2 := b01_range (B.b 2969 (by decide) (r + 1) hr)
        have r3 := b01_range (B.b 4374 (by decide) (r + 1) hr)
        have r4 := b01_range (B.b 4376 (by decide) (r + 1) hr)
        obtain ⟨a0, a1⟩ := amt16_of_sc0 C B G (r + 1) hr e0 (by omega)
        simp only [e0, e, one_mul, mul_one] at g1 g2 g3
        rcases hst with f | f <;>
          simp only [f, mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self] at g1 g2 g3 <;>
          have z1 := lift1 C.prime g1 (by omega) <;>
          have z2 := lift1 C.prime g2 (by omega) <;>
          have z3 := lift1 C.prime g3 (by omega) <;> omega

/-- On a tx-end row the per-tx input sum is at most 65535 * 32. -/
theorem tsin_at_stxe (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hH : t.T ≤ 1073741824) (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h)
    (r : Nat) (hr : r < t.T) (hs : t.main r 2963 ≠ 0) :
    (0 ≤ t.main r 538 ∧ t.main r 538 ≤ 2097120) ∧ (0 ≤ t.main r 539 ∧ t.main r 539 ≤ 2097120) := by
  obtain ⟨hlo, hhi⟩ := tsin_le_nin C B L G hpos hH hT18 h19 r hr
  obtain ⟨⟨hn0, hn32⟩, -⟩ := count_cap C B L G hH r hr hs
  have l0 := (tsin_lo_range C B L G hpos hT18 h19 r hr).1
  have l1 := (tsin_hi_range C B L G hpos hT18 h19 r hr).1
  exact ⟨⟨l0, by omega⟩, ⟨l1, by omega⟩⟩


theorem tsout_lo_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 540 ∧ t.main r 540 ≤ 65535 * ((r / h : Nat) + 1) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.tsout_lo0 0 h0
    have h7 := L.sgen_zero; have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 540
    simp only [Nat.zero_div, Nat.zero_add, mul_one]
    have hins := cb_ins C B G 0 h0
    obtain ⟨x1, -, x3⟩ := cb_excl C B L G 0 h0
    rw [h6, one_mul] at hins x1 x3
    have bi := B.b 2955 (by decide) 0 h0; have b3 := b01_range (B.b 4375 (by decide) 0 h0); have b6 := b01_range (B.b 4608 (by decide) 0 h0)
    have hsel : (t.main 0 2955 - t.pp 0 6) - t.main 0 4608 - t.main 0 4375 = 0 := by rw [h6]; omega
    simp only [g_tsout_lo0, Specie.Extracted.TxSums.ogc22, h7, one_mul] at g1
    have hz0 : (((t.main 0 2955 - t.pp 0 6) - t.main 0 4608) - t.main 0 4375) * t.main 0 0 = 0 := by rw [hsel, zero_mul]
    have hz := lift1 C.prime g1 (by omega)
    omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have g1 := modp_interior G.tsout_lo_step r hr
    simp only [g_tsout_lo_step, Specie.Extracted.TxSums.ogc10, one_mul] at g1
    have c1 := C.main (r + 1) 540; have ca := C.main (r + 1) 0
    have p0 := C.pp01 (r + 1) 0 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hsc : t.pp (r + 1) 0 = 1 → (r + 1) < segs * h ∧ (r + 1) % h = 0 := by
      intro hs; rw [L.sc0] at hs; split at hs
      · rename_i hc; exact hc
      · exact absurd hs (by norm_num)
    have hsucc : t.pp (r + 1) 0 = 1 → (r + 1) / h = r / h + 1 := fun hs =>
      Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (hsc hs).2)
    have hsc0 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 0 = 1 := fun hs => hs
    have hm : (65535:Int) * ((r / h : Nat) + 1) ≤ 65535 * (((r + 1) / h : Nat) + 1) := by
      have := hmono; omega
    have hb1 := txsum_bound hT18 h19 r (by omega); have hb2 := txsum_bound hT18 h19 (r + 1) hr
    have hsel := out_sel01 C B L G (r + 1) hr
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    · have hsucc := hsucc e0
      have hst := (stxs_eq C B G (r + 1) hr).2
      rcases hsel with hs0 | ⟨hs1, hi1, hreg⟩
      · simp only [e0, hs0, one_mul, zero_mul, add_zero] at g1
        rcases hst with f | f <;> simp only [f, mul_zero, mul_one, sub_zero, sub_self] at g1 <;>
          have hz := lift1 C.prime g1 (by omega) <;> omega
      · obtain ⟨a0, -⟩ := amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) hreg
        have a1 := (amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) hreg).2
        simp only [e0, hs1, one_mul] at g1
        rcases hst with f | f <;> simp only [f, mul_zero, mul_one, sub_zero, sub_self] at g1 <;>
          have hz := lift1 C.prime g1 (by omega) <;> omega

theorem tsout_hi_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 541 ∧ t.main r 541 ≤ 65535 * ((r / h : Nat) + 1) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.tsout_hi0 0 h0
    have h7 := L.sgen_zero; have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 541
    simp only [Nat.zero_div, Nat.zero_add, mul_one]
    have hins := cb_ins C B G 0 h0
    obtain ⟨x1, -, x3⟩ := cb_excl C B L G 0 h0
    rw [h6, one_mul] at hins x1 x3
    have bi := B.b 2955 (by decide) 0 h0; have b3 := b01_range (B.b 4375 (by decide) 0 h0); have b6 := b01_range (B.b 4608 (by decide) 0 h0)
    have hsel : (t.main 0 2955 - t.pp 0 6) - t.main 0 4608 - t.main 0 4375 = 0 := by rw [h6]; omega
    simp only [g_tsout_hi0, Specie.Extracted.TxSums.ogc23, h7, one_mul] at g1
    have hz0 : (((t.main 0 2955 - t.pp 0 6) - t.main 0 4608) - t.main 0 4375) * t.main 0 1 = 0 := by rw [hsel, zero_mul]
    have hz := lift1 C.prime g1 (by omega)
    omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have g1 := modp_interior G.tsout_hi_step r hr
    simp only [g_tsout_hi_step, Specie.Extracted.TxSums.ogc11, one_mul] at g1
    have c1 := C.main (r + 1) 541; have ca := C.main (r + 1) 1
    have p0 := C.pp01 (r + 1) 0 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hsc : t.pp (r + 1) 0 = 1 → (r + 1) < segs * h ∧ (r + 1) % h = 0 := by
      intro hs; rw [L.sc0] at hs; split at hs
      · rename_i hc; exact hc
      · exact absurd hs (by norm_num)
    have hsucc : t.pp (r + 1) 0 = 1 → (r + 1) / h = r / h + 1 := fun hs =>
      Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (hsc hs).2)
    have hsc0 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 0 = 1 := fun hs => hs
    have hm : (65535:Int) * ((r / h : Nat) + 1) ≤ 65535 * (((r + 1) / h : Nat) + 1) := by
      have := hmono; omega
    have hb1 := txsum_bound hT18 h19 r (by omega); have hb2 := txsum_bound hT18 h19 (r + 1) hr
    have hsel := out_sel01 C B L G (r + 1) hr
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, mul_zero, sub_zero, add_zero] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    · have hsucc := hsucc e0
      have hst := (stxs_eq C B G (r + 1) hr).2
      rcases hsel with hs0 | ⟨hs1, hi1, hreg⟩
      · simp only [e0, hs0, one_mul, zero_mul, add_zero] at g1
        rcases hst with f | f <;> simp only [f, mul_zero, mul_one, sub_zero, sub_self] at g1 <;>
          have hz := lift1 C.prime g1 (by omega) <;> omega
      · obtain ⟨a0, -⟩ := amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) hreg
        have a1 := (amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) hreg).2
        simp only [e0, hs1, one_mul] at g1
        rcases hst with f | f <;> simp only [f, mul_zero, mul_one, sub_zero, sub_self] at g1 <;>
          have hz := lift1 C.prime g1 (by omega) <;> omega

theorem bsin_lo_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 527 ∧ t.main r 527 ≤ 65535 * ((r / h : Nat) + 1) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.bsin_lo0 0 h0
    have h7 := L.sgen_zero; have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 527
    simp only [Nat.zero_div, Nat.zero_add, mul_one]
    have bd := B.b 2954 (by decide) 0 h0
    simp only [g_bsin_lo0, Specie.Extracted.TxSums.ogc16, h7, one_mul] at g1
    have hz := lift1 C.prime g1 (by rcases bd with e | e <;> simp only [e, zero_mul, one_mul, sub_zero] <;> omega)
    rcases bd with e | e <;> simp only [e, zero_mul, one_mul] at hz <;> omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have g1 := modp_interior G.bsin_lo_step r hr
    simp only [g_bsin_lo_step, Specie.Extracted.TxSums.ogc4, one_mul] at g1
    have c1 := C.main (r + 1) 527; have ca := C.main (r + 1) 0
    have p0 := C.pp01 (r + 1) 0 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hsc : t.pp (r + 1) 0 = 1 → (r + 1) < segs * h ∧ (r + 1) % h = 0 := by
      intro hs; rw [L.sc0] at hs; split at hs
      · rename_i hc; exact hc
      · exact absurd hs (by norm_num)
    have hsucc : t.pp (r + 1) 0 = 1 → (r + 1) / h = r / h + 1 := fun hs =>
      Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (hsc hs).2)
    have hsc0 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 0 = 1 := fun hs => hs
    have hm : (65535:Int) * ((r / h : Nat) + 1) ≤ 65535 * (((r + 1) / h : Nat) + 1) := by
      have := hmono; omega
    have hb1 := txsum_bound hT18 h19 r (by omega); have hb2 := txsum_bound hT18 h19 (r + 1) hr
    have bd := B.b 2954 (by decide) (r + 1) hr
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, mul_zero, add_zero] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    · have hsucc := hsucc e0
      rcases bd with e | e
      · simp only [e0, e, one_mul, zero_mul, mul_zero, add_zero] at g1
        have hz := lift1 C.prime g1 (by omega)
        omega
      · have oh := onehot C B G (r + 1) hr
        have r1 := b01_range (B.b 2955 (by decide) (r + 1) hr); have r2 := b01_range (B.b 2969 (by decide) (r + 1) hr)
        have r3 := b01_range (B.b 4374 (by decide) (r + 1) hr); have r4 := b01_range (B.b 4376 (by decide) (r + 1) hr)
        obtain ⟨a0, a1⟩ := amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) (by omega)
        simp only [e0, e, one_mul, mul_one] at g1
        have hz := lift1 C.prime g1 (by omega)
        omega

theorem bsin_hi_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 528 ∧ t.main r 528 ≤ 65535 * ((r / h : Nat) + 1) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.bsin_hi0 0 h0
    have h7 := L.sgen_zero; have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 528
    simp only [Nat.zero_div, Nat.zero_add, mul_one]
    have bd := B.b 2954 (by decide) 0 h0
    simp only [g_bsin_hi0, Specie.Extracted.TxSums.ogc17, h7, one_mul] at g1
    have hz := lift1 C.prime g1 (by rcases bd with e | e <;> simp only [e, zero_mul, one_mul, sub_zero] <;> omega)
    rcases bd with e | e <;> simp only [e, zero_mul, one_mul] at hz <;> omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have g1 := modp_interior G.bsin_hi_step r hr
    simp only [g_bsin_hi_step, Specie.Extracted.TxSums.ogc5, one_mul] at g1
    have c1 := C.main (r + 1) 528; have ca := C.main (r + 1) 1
    have p0 := C.pp01 (r + 1) 0 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hsc : t.pp (r + 1) 0 = 1 → (r + 1) < segs * h ∧ (r + 1) % h = 0 := by
      intro hs; rw [L.sc0] at hs; split at hs
      · rename_i hc; exact hc
      · exact absurd hs (by norm_num)
    have hsucc : t.pp (r + 1) 0 = 1 → (r + 1) / h = r / h + 1 := fun hs =>
      Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (hsc hs).2)
    have hsc0 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 0 = 1 := fun hs => hs
    have hm : (65535:Int) * ((r / h : Nat) + 1) ≤ 65535 * (((r + 1) / h : Nat) + 1) := by
      have := hmono; omega
    have hb1 := txsum_bound hT18 h19 r (by omega); have hb2 := txsum_bound hT18 h19 (r + 1) hr
    have bd := B.b 2954 (by decide) (r + 1) hr
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, mul_zero, add_zero] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    · have hsucc := hsucc e0
      rcases bd with e | e
      · simp only [e0, e, one_mul, zero_mul, mul_zero, add_zero] at g1
        have hz := lift1 C.prime g1 (by omega)
        omega
      · have oh := onehot C B G (r + 1) hr
        have r1 := b01_range (B.b 2955 (by decide) (r + 1) hr); have r2 := b01_range (B.b 2969 (by decide) (r + 1) hr)
        have r3 := b01_range (B.b 4374 (by decide) (r + 1) hr); have r4 := b01_range (B.b 4376 (by decide) (r + 1) hr)
        obtain ⟨a0, a1⟩ := amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) (by omega)
        simp only [e0, e, one_mul, mul_one] at g1
        have hz := lift1 C.prime g1 (by omega)
        omega

theorem bsout_lo_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 529 ∧ t.main r 529 ≤ 65535 * ((r / h : Nat) + 1) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.bsout_lo0 0 h0
    have h7 := L.sgen_zero; have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 529
    simp only [Nat.zero_div, Nat.zero_add, mul_one]
    have hins := cb_ins C B G 0 h0
    obtain ⟨x1, -, x3⟩ := cb_excl C B L G 0 h0
    have h4 := G.pin4 0 h0
    simp only [g_pin4, Specie.Extracted.OpStructure.ogc479, h6, one_mul] at h4
    rw [h6, one_mul] at hins x1 x3
    have rl := b01_range (B.b 4374 (by decide) 0 h0); have rg := b01_range (B.b 4376 (by decide) 0 h0)
    have r3 := b01_range (B.b 4375 (by decide) 0 h0); have rm := b01_range (B.b 2969 (by decide) 0 h0)
    have z4 := lift1 C.prime h4 (by omega)
    have bi := B.b 2955 (by decide) 0 h0
    have hsel : ((((t.main 0 2955 - t.pp 0 6) - t.main 0 4608) + t.main 0 4374) - t.main 0 4375) = 0 := by rw [h6]; omega
    simp only [g_bsout_lo0, Specie.Extracted.TxSums.ogc18, h7, one_mul] at g1
    have hz0 : ((((t.main 0 2955 - t.pp 0 6) - t.main 0 4608) + t.main 0 4374) - t.main 0 4375) * t.main 0 0 = 0 := by rw [hsel, zero_mul]
    have hz := lift1 C.prime g1 (by omega)
    omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have g1 := modp_interior G.bsout_lo_step r hr
    simp only [g_bsout_lo_step, Specie.Extracted.TxSums.ogc6, one_mul] at g1
    have c1 := C.main (r + 1) 529; have ca := C.main (r + 1) 0
    have p0 := C.pp01 (r + 1) 0 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hsc : t.pp (r + 1) 0 = 1 → (r + 1) < segs * h ∧ (r + 1) % h = 0 := by
      intro hs; rw [L.sc0] at hs; split at hs
      · rename_i hc; exact hc
      · exact absurd hs (by norm_num)
    have hsucc : t.pp (r + 1) 0 = 1 → (r + 1) / h = r / h + 1 := fun hs =>
      Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (hsc hs).2)
    have hsc0 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 0 = 1 := fun hs => hs
    have hm : (65535:Int) * ((r / h : Nat) + 1) ≤ 65535 * (((r + 1) / h : Nat) + 1) := by
      have := hmono; omega
    have hb1 := txsum_bound hT18 h19 r (by omega); have hb2 := txsum_bound hT18 h19 (r + 1) hr
    have hsel := bout_sel01 C B L G (r + 1) hr
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, mul_zero, add_zero] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    · have hsucc := hsucc e0
      rcases hsel with hs0 | ⟨hs1, hreg⟩
      · simp only [e0, hs0, one_mul, zero_mul, add_zero] at g1
        have hz := lift1 C.prime g1 (by omega)
        omega
      · obtain ⟨a0, a1⟩ := amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) hreg
        simp only [e0, hs1, one_mul, mul_one] at g1
        have hz := lift1 C.prime g1 (by omega)
        omega

theorem bsout_hi_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 530 ∧ t.main r 530 ≤ 65535 * ((r / h : Nat) + 1) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := G.bsout_hi0 0 h0
    have h7 := L.sgen_zero; have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    obtain ⟨a0, a1⟩ := amt_row0 C B L G hpos 0 h0 h7
    have c1 := C.main 0 530
    simp only [Nat.zero_div, Nat.zero_add, mul_one]
    have hins := cb_ins C B G 0 h0
    obtain ⟨x1, -, x3⟩ := cb_excl C B L G 0 h0
    have h4 := G.pin4 0 h0
    simp only [g_pin4, Specie.Extracted.OpStructure.ogc479, h6, one_mul] at h4
    rw [h6, one_mul] at hins x1 x3
    have rl := b01_range (B.b 4374 (by decide) 0 h0); have rg := b01_range (B.b 4376 (by decide) 0 h0)
    have r3 := b01_range (B.b 4375 (by decide) 0 h0); have rm := b01_range (B.b 2969 (by decide) 0 h0)
    have z4 := lift1 C.prime h4 (by omega)
    have bi := B.b 2955 (by decide) 0 h0
    have hsel : ((((t.main 0 2955 - t.pp 0 6) - t.main 0 4608) + t.main 0 4374) - t.main 0 4375) = 0 := by rw [h6]; omega
    simp only [g_bsout_hi0, Specie.Extracted.TxSums.ogc19, h7, one_mul] at g1
    have hz0 : ((((t.main 0 2955 - t.pp 0 6) - t.main 0 4608) + t.main 0 4374) - t.main 0 4375) * t.main 0 1 = 0 := by rw [hsel, zero_mul]
    have hz := lift1 C.prime g1 (by omega)
    omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have g1 := modp_interior G.bsout_hi_step r hr
    simp only [g_bsout_hi_step, Specie.Extracted.TxSums.ogc7, one_mul] at g1
    have c1 := C.main (r + 1) 530; have ca := C.main (r + 1) 1
    have p0 := C.pp01 (r + 1) 0 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hsc : t.pp (r + 1) 0 = 1 → (r + 1) < segs * h ∧ (r + 1) % h = 0 := by
      intro hs; rw [L.sc0] at hs; split at hs
      · rename_i hc; exact hc
      · exact absurd hs (by norm_num)
    have hsucc : t.pp (r + 1) 0 = 1 → (r + 1) / h = r / h + 1 := fun hs =>
      Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (hsc hs).2)
    have hsc0 : t.pp (r + 1) 0 = 1 → t.pp (r + 1) 0 = 1 := fun hs => hs
    have hm : (65535:Int) * ((r / h : Nat) + 1) ≤ 65535 * (((r + 1) / h : Nat) + 1) := by
      have := hmono; omega
    have hb1 := txsum_bound hT18 h19 r (by omega); have hb2 := txsum_bound hT18 h19 (r + 1) hr
    have hsel := bout_sel01 C B L G (r + 1) hr
    rcases p0 with e0 | e0
    · simp only [e0, zero_mul, mul_zero, add_zero] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    · have hsucc := hsucc e0
      rcases hsel with hs0 | ⟨hs1, hreg⟩
      · simp only [e0, hs0, one_mul, zero_mul, add_zero] at g1
        have hz := lift1 C.prime g1 (by omega)
        omega
      · obtain ⟨a0, a1⟩ := amt16_of_sc0 C B G (r + 1) hr (hsc0 e0) hreg
        simp only [e0, hs1, one_mul, mul_one] at g1
        have hz := lift1 C.prime g1 (by omega)
        omega

/-- The tx index counter satisfies TXI <= r / h + 1. -/
theorem txi_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 4373 ∧ t.main r 4373 ≤ ((r / h : Nat) + 1) := by
  have h2 := L.two_le
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := modp_first G.txi0 h0
    simp only [g_txi0, Specie.Extracted.Grouping.ogc13, one_mul] at g1
    have c1 := C.main 0 4373
    have hz := lift1 C.prime g1 (by omega)
    simp only [Nat.zero_div, Nat.zero_add]; omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have c1 := C.main (r + 1) 4373; have c0 := C.main r 4373
    have p3 := C.pp01 r 3 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hb : r / h ≤ 13797 := by
      have := Nat.div_le_div (by omega : r ≤ 262143) h19 (by norm_num : (19:Nat) ≠ 0); norm_num at this; exact this
    have hs := (stxs_eq C B G (r + 1) hr).2
    rcases p3 with e3 | e3
    · have g1 := modp_interior G.txi_hold r hr
      simp only [g_txi_hold, Specie.Extracted.Grouping.ogc26, e3, sub_zero, one_mul] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    ·
      have hsm : r < segs * h ∧ r % h = h - 1 := by
        have hs' := e3; rw [L.smlast] at hs'; split at hs'
        · rename_i hc; exact hc
        · exact absurd hs' (by norm_num)
      have hmod : (r + 1) % h = 0 := by
        rw [Nat.add_mod, hsm.2, Nat.mod_eq_of_lt (by omega : 1 < h), show h - 1 + 1 = h by omega, Nat.mod_self]
      have hsucc : (r + 1) / h = r / h + 1 := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero hmod)
      have g1 := modp_interior G.txi_step r hr
      simp only [g_txi_step, Specie.Extracted.TxVersion.ogc76, e3, one_mul] at g1
      have hz := lift1 C.prime g1 (by rcases hs with f | f <;> simp only [f] <;> omega)
      rcases hs with f | f <;> simp only [f] at hz <;> omega

/-- The tx-end counter satisfies TXEND <= r / h + 1. -/
theorem txend_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t)
    (hTm : Terminal t) (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h) :
    ∀ r, r < t.T → 0 ≤ t.main r 5024 ∧ t.main r 5024 ≤ ((r / h : Nat) + 1) := by
  intro r
  induction r with
  | zero =>
    intro h0
    have g1 := modp_first G.txend0 h0
    simp only [g_txend0, Specie.Extracted.TxEndCount.ogc0, one_mul] at g1
    have c1 := C.main 0 5024
    have hz := lift1 C.prime g1 (by omega)
    simp only [Nat.zero_div, Nat.zero_add]; omega
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have c1 := C.main (r + 1) 5024; have c0 := C.main r 5024
    have p3 := C.pp01 r 3 (by decide)
    have hmono : r / h ≤ (r + 1) / h := Nat.div_le_div_right (Nat.le_succ r)
    have hb : r / h ≤ 13797 := by
      have := Nat.div_le_div (by omega : r ≤ 262143) h19 (by norm_num : (19:Nat) ≠ 0); norm_num at this; exact this
    have hs := stxe_bool C B L G hTm r (by omega)
    rcases p3 with e3 | e3
    · have g1 := modp_interior G.txend_hold r hr
      simp only [g_txend_hold, Specie.Extracted.TxEndCount.ogc1, e3, sub_zero, one_mul] at g1
      have hz := lift1 C.prime g1 (by omega)
      omega
    · have hsm : r < segs * h ∧ r % h = h - 1 := by
        have hs' := e3; rw [L.smlast] at hs'; split at hs'
        · rename_i hc; exact hc
        · exact absurd hs' (by norm_num)
      have hmod : (r + 1) % h = 0 := by
        rw [Nat.add_mod, hsm.2, Nat.mod_eq_of_lt (by omega : 1 < h), show h - 1 + 1 = h by omega, Nat.mod_self]
      have hsucc : (r + 1) / h = r / h + 1 := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero hmod)
      have g1 := modp_interior G.txend_step r hr
      simp only [g_txend_step, Specie.Extracted.TxEndCount.ogc2, e3, one_mul] at g1
      have hz := lift1 C.prime g1 (by rcases hs with f | f <;> simp only [f] <;> omega)
      rcases hs with f | f <;> simp only [f] at hz <;> omega

/-- The borrow high-bit pin columns are 0 on tx-end rows. -/
theorem fdlo_pin (C : Canon t) (G : DerivGates t) (c : Nat) (hc : c ∈ fdloHighCols) (r : Nat) (hr : r < t.T)
    (hs : t.main r 2963 ≠ 0) : t.main r c = 0 := by
  have h := G.fdlo_pins c hc r hr
  simp only [gpin_stxe] at h
  have cs := C.main r 2963; have cc := C.main r c
  have hz := lift2 C.prime h (by omega) (by omega)
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact absurd h0 hs
  · exact h0

/-- On a v2 tx-end row the lock-amount latch equals the next lock segment's amount limbs. -/
theorem lka_range (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h)
    (hpad : segs * h < t.T) (hTerm : Terminal t) (r : Nat) (hr : r < t.T) (hs : t.main r 4377 ≠ 0) :
    (0 ≤ t.main r 1759 ∧ t.main r 1759 ≤ 65535) ∧ (0 ≤ t.main r 1760 ∧ t.main r 1760 ≤ 65535) := by
  have hk : t.main r 4377 = 1 := by rcases B.b 4377 (by decide) r hr with e | e <;> [exact absurd e hs; exact e]
  have hd := G.stxlock_def r hr
  simp only [g_stxlock_def, Specie.Extracted.LastRowStxe.ogc66, hk] at hd
  have bs := stxe_bool C B L G hTerm r hr; have bl := B.b 4378 (by decide) r hr
  have hprod : t.main r 2963 = 1 ∧ t.main r 4378 = 1 := by
    have hz := lift1 C.prime hd (by rcases bs with e | e <;> rcases bl with f | f <;> simp [e, f])
    rcases bs with e | e <;> rcases bl with f | f <;> simp only [e, f, mul_zero, mul_one, zero_mul, one_mul] at hz <;> omega
  have hlt : r + 1 < t.T := by
    by_contra hge
    have hl := modp_last G.stxe_last r (by omega)
    simp only [g_stxe_last, Specie.Extracted.LastRowStxe.ogc14, hprod.1] at hl
    have hsm : t.pp r 3 = 0 := L.smlast_padding r (by omega)
    rw [hsm] at hl; norm_num at hl
  have hsm : t.pp r 3 = 1 := by
    have ho := modp_interior G.stxe_off r hlt
    simp only [g_stxe_off, Specie.Extracted.LastRowStxe.ogc27, hprod.1, one_mul, mul_one] at ho
    have p3 := C.pp01 r 3 (by decide)
    rcases p3 with e | e
    · rw [e] at ho; norm_num at ho
    · exact e
  have hnl : t.main (r + 1) 4374 = 1 := by
    have hn := modp_interior G.slktx_next r hlt
    simp only [g_slktx_next, Specie.Extracted.LastRowStxe.ogc40, hprod.1, hprod.2, one_mul, mul_one] at hn
    have b4 := B.b 4374 (by decide) (r + 1) hlt
    rcases b4 with e | e
    · rw [e] at hn; norm_num at hn
    · exact e
  have hact : t.main (r + 1) 2953 ≠ 0 := by
    have hp := partition C B G (r + 1) hlt
    have r0 := b01_range (B.b 2954 (by decide) (r + 1) hlt); have r1 := b01_range (B.b 2955 (by decide) (r + 1) hlt)
    have r2 := b01_range (B.b 2969 (by decide) (r + 1) hlt); have r4 := b01_range (B.b 4376 (by decide) (r + 1) hlt)
    omega
  have hreal := real_of_active C L G hpos (r + 1) hlt hact
  have hmod : (r + 1) % h = 0 := by
    have h2 := L.two_le
    rw [L.smlast] at hsm; split at hsm
    · rename_i hc
      rw [Nat.add_mod, hc.2, Nat.mod_eq_of_lt (by omega : 1 < h), show h - 1 + 1 = h by omega, Nat.mod_self]
    · exact absurd hsm (by norm_num)
  have hsc0 : t.pp (r + 1) 0 = 1 := by rw [L.sc0, if_pos ⟨hreal, hmod⟩]
  have hreg : t.main (r + 1) 4376 = 0 := by
    have oh := onehot C B G (r + 1) hlt
    have r0 := b01_range (B.b 2954 (by decide) (r + 1) hlt); have r1 := b01_range (B.b 2955 (by decide) (r + 1) hlt)
    have r2 := b01_range (B.b 2969 (by decide) (r + 1) hlt); have r4 := b01_range (B.b 4376 (by decide) (r + 1) hlt)
    omega
  obtain ⟨a0, a1⟩ := amt16_of_sc0 C B G (r + 1) hlt hsc0 hreg
  have g1 := modp_interior G.lka_lo r hlt; have g2 := modp_interior G.lka_hi r hlt
  simp only [g_lka_lo, Specie.Extracted.LockContent.ogc72, g_lka_hi, Specie.Extracted.LockContent.ogc73, hsm, hnl, one_mul, mul_one] at g1 g2
  have c1 := C.main r 1759; have c2 := C.main r 1760
  have z1 := lift1 C.prime g1 (by omega); have z2 := lift1 C.prime g2 (by omega)
  omega

set_option maxRecDepth 16000 in
/-- Every `DRanges` fact follows from the gates, canonical cells, booleans, Layout and `Terminal`. -/
theorem derived (C : Canon t) (B : Bools t) (L : Layout segs h t.pp) (G : DerivGates t) (hpos : 0 < segs * h) (hT : segs * h ≤ t.T)
    (hH : t.T ≤ 1073741824) (hTerm : Terminal t) (h3 : 3 ≤ h) (h32 : h ≤ 32) (hpad : segs * h < t.T) (h19 : 19 ≤ h)
    (hT18 : t.T ≤ 262144) : DRanges t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc r hr
    simp only [derived01Cols, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stxe_bool C B L G hTerm r hr
    · exact (sc1_helper C B G r hr).1
    · exact (sc1_helper C B G r hr).2.1
    · exact (sc1_helper C B G r hr).2.2.1
    · exact (sc1_helper C B G r hr).2.2.2
    · exact sdigrst_bool C B G r hr
    · exact (stxs_eq C B G r hr).2
    · exact slastout_bool C B L G hpos hT hTerm r hr
    · exact prevdel_bool C B G r hr
    · exact anydel_bool C B G r hr
    · exact prevout_bool C B L G r hr
    · exact (out_eq C B L G r hr).2
    · exact (ocm0_eq C B L G r hr).2
    · exact sflrw_bool C B L G hpos hT hTerm r hr
    · exact (sopw_eq C B L G r hr).2
  · intro c lo hi hc r hr
    simp only [derivedRangeTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (sdigfold_eq C B L G r hr).2
    · have := nin_range C B L G hH r hr; omega
    · have := nout_range C B L G hH r hr; omega
    · exact ⟨(acb_range C B L G hpos r hr).1.1, (acb_range C B L G hpos r hr).1.2.1⟩
    · exact ⟨(acb_range C B L G hpos r hr).2.1, (acb_range C B L G hpos r hr).2.2.1⟩
    · have := tsin_lo_range C B L G hpos hT18 h19 r hr; have := txsum_bound hT18 h19 r hr; omega
    · have := tsin_hi_range C B L G hpos hT18 h19 r hr; have := txsum_bound hT18 h19 r hr; omega
    · have := tsout_lo_range C B L G hpos hT18 h19 r hr; have := txsum_bound hT18 h19 r hr; omega
    · have := tsout_hi_range C B L G hpos hT18 h19 r hr; have := txsum_bound hT18 h19 r hr; omega
    · have := bsin_lo_range C B L G hpos hT18 h19 r hr; have := txsum_bound hT18 h19 r hr; omega
    · have := bsin_hi_range C B L G hpos hT18 h19 r hr; have := txsum_bound hT18 h19 r hr; omega
    · have := bsout_lo_range C B L G hpos hT18 h19 r hr; have := txsum_bound hT18 h19 r hr; omega
    · have := bsout_hi_range C B L G hpos hT18 h19 r hr; have := txsum_bound hT18 h19 r hr; omega
    · have := txi_range C B L G hT18 h19 r hr
      have h1 : r / h ≤ 262143 / 19 := Nat.div_le_div (by omega) h19 (by norm_num)
      norm_num at h1; omega
  · intro col sel hc r hr hs
    simp only [gatedBoolTable, List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bit_gated C G r hr hs
    · exact bit_gated C G r hr (fmid_sm L r hs)
    · exact bit_gated C G r hr (smlast_sm L h3 r hs)
  · intro c lo hi hc r
    simp only [ppRangeTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact plo_range L r
    · exact phi_range L h32 r
  · intro i lo hi hc
    simp only [pubRangeTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (pub24_range C B L G hpos hT).1
    · exact (pub24_range C B L G hpos hT).2
    · exact (pub_bf_range C B L G hpos hT).1
    · exact (pub_bf_range C B L G hpos hT).2
  · intro col sel lo hi hc r hr hs
    simp only [gatedPpRangeTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := fmid_real L r hs; exact (idx_gated C L G h3 h32 hT r h1 h2).1
    · obtain ⟨h1, h2⟩ := fmid_real L r hs; exact (idx_gated C L G h3 h32 hT r h1 h2).2
    · obtain ⟨h1, h2⟩ := smlast_real L h3 r hs; exact (idx_gated C L G h3 h32 hT r h1 h2).1
    · obtain ⟨h1, h2⟩ := smlast_real L h3 r hs; exact (idx_gated C L G h3 h32 hT r h1 h2).2
    · exact (amt_row0 C B L G hpos r hr hs).1
    · exact (amt_row0 C B L G hpos r hr hs).2
  · intro col sel lo hi hc r hr hs
    simp only [gatedRangeTable, List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) | ⟨c, hc, rfl, rfl, rfl, rfl⟩
    · exact recon_range C B G.recon_fmax_lo 2963 3960 3962 rfl (fun k hk => B.b (3962 + k) (by interval_cases k <;> decide) r hr) hr hs
    · exact recon_range C B G.recon_fmax_hi 2963 3961 3978 rfl (fun k hk => B.b (3978 + k) (by interval_cases k <;> decide) r hr) hr hs
    · exact recon_range C B G.recon_fee_lo 2963 2658 3994 rfl (fun k hk => B.b (3994 + k) (by interval_cases k <;> decide) r hr) hr hs
    · exact recon_range C B G.recon_fee_hi 2963 2659 4010 rfl (fun k hk => B.b (4010 + k) (by interval_cases k <;> decide) r hr) hr hs
    · exact recon_range C B G.recon_exp_lo 3444 2975 4060 rfl (fun k hk => B.b (4060 + k) (by interval_cases k <;> decide) r hr) hr hs
    · exact recon_range C B G.recon_exp_hi 3444 2976 4076 rfl (fun k hk => B.b (4076 + k) (by interval_cases k <;> decide) r hr) hr hs
    · have := hasnext_out C B L G hpos hT hTerm r hr hs; omega
    · exact (count_cap C B L G hH r hr hs).1
    · exact (count_cap C B L G hH r hr hs).2
    · exact (lka_range C B L G hpos hpad hTerm r hr hs).1
    · exact (lka_range C B L G hpos hpad hTerm r hr hs).2
    · exact recon_range C B G.recon_sec_lo 2963 5864 5866 rfl (fun k hk => B.b (5866 + k) (by interval_cases k <;> decide) r hr) hr hs
    · exact recon_range C B G.recon_sec_hi 2963 5865 5882 rfl (fun k hk => B.b (5882 + k) (by interval_cases k <;> decide) r hr) hr hs
    · have := fdlo_pin C G c hc r hr hs; omega
  · intro i sel lo hi hc r hr hs
    simp only [gatedPubTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact recon_pub_range C B G.recon_h_lo 3444 118 4092 rfl (fun k hk => B.b (4092 + k) (by interval_cases k <;> decide) r hr) hr hs
    · exact recon_pub_range C B G.recon_h_hi 3444 119 4108 rfl (fun k hk => B.b (4108 + k) (by interval_cases k <;> decide) r hr) hr hs
  · intro r hr; exact excl_zero C G r hr
  · intro r hr; exact onehot C B G r hr

end Specie.Machines.DerivedRanges
