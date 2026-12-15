import Specie.Machines.CV1HeightBinding
import Specie.Machines.CompositionEmission
import Specie.Machines.CompositionOccupancy
import Specie.Gen.AirColumnSymbols

/-!
The hypotheses under which the machine-checked emission and occupancy compositions describe
a real block, stated as Lean structures so an auditor can read what is assumed and where each
assumption lives in the code. Nothing here is proved about the fold or the proof system.
`block_emission_and_occupancy` is the glue theorem: under the premises, the coinbase amounts
sum to the height-scheduled emission plus the security fees, and the carried occupancy equals
the block's derived vbytes.
-/

set_option linter.unusedVariables false

namespace Specie.Premises

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Composition

/-- The header and carried-state fields the fold step welds to the block STARK's public inputs. -/
structure Header where
  height : Int
  payloadLen : Int
  has2 : Int

/-- What the production fold step connects to the selected class's public inputs and commitment. -/
structure FoldWelds (t : Trace) (hdr : Header) (segs h : Nat) : Prop where
  preprocessed_pinned : Layout segs h t.pp
  height_bound : 0 < segs * h ∧ segs * h < t.T
  height_binding : ∃ b, Specie.CV1.HeightLimbBinding t hdr.height b
  payload_len_weld : hdr.payloadLen = t.pub_ 158
  has2_weld : hdr.has2 = t.pub_ 144

/-- The header height equals the trace's height limbs, derived from the height binding. -/
theorem FoldWelds.height_weld {t : Trace} {hdr : Header} {segs h : Nat} (W : FoldWelds t hdr segs h) :
    hdr.height = t.pub_ 118 + t.pub_ 119 * 65536 := by
  obtain ⟨b, B⟩ := W.height_binding; exact Specie.CV1.weld_of_binding B

/-- The header height is a canonical field element, derived from the height binding. -/
theorem FoldWelds.height_range {t : Trace} {hdr : Header} {segs h : Nat} (W : FoldWelds t hdr segs h) :
    0 ≤ hdr.height ∧ hdr.height < 2130706433 := by
  obtain ⟨b, B⟩ := W.height_binding; exact Specie.CV1.range_of_binding B

/-- The height limbs are 16 and 15 bits, derived from the height binding. -/
theorem FoldWelds.limbs_range {t : Trace} {hdr : Header} {segs h : Nat} (W : FoldWelds t hdr segs h) :
    (0 ≤ t.pub_ 118 ∧ t.pub_ 118 < 65536) ∧ (0 ≤ t.pub_ 119 ∧ t.pub_ 119 < 32768) := by
  obtain ⟨b, B⟩ := W.height_binding; exact Specie.CV1.limbs_range B

/-- A verified block STARK implies the extracted gates hold over the integers (stated, not proved). -/
structure SatisfiedOverZ (t : Trace) : Prop where
  acb_bind : SatAll t acbBindGates
  emission : SatAll t emissionGates
  occupancy : SatAll t occupancyGates
  padding_tail : SatAll t paddingTailGates
  op_selectors : SatAll t opSelectorGates
  last_row_stxe : SatAll t lastRowStxeGates

/-- Under the premises, coinbase sum is scheduled emission plus fees and occupancy matches. -/
theorem block_emission_and_occupancy (t : Trace) (hdr : Header) (segs h : Nat)
    (W : FoldWelds t hdr segs h) (S : SatisfiedOverZ t) :
    let real := segs * h
    let fin := t.main (real - 1)
    let era := fin c_SECBASE_1 * 1 + fin c_SECBASE_2 * 2 + fin c_SECBASE_3 * 3 + fin c_SECBASE_4 * 4 + fin c_SECBASE_5 * 5 + fin c_SECBASE_6 * 6 + fin c_SECBASE_7 * 7 + fin c_SECBASE_8 * 8 + fin c_SECBASE_9 * 9 + fin c_SECBASE_10 * 10 + fin c_SECBASE_11 * 11 + fin c_SECBASE_12 * 12 + fin c_SECBASE_13 * 13 + fin c_SECBASE_14 * 14 + fin c_SECBASE_15 * 15 + fin c_SECBASE_16 * 16 + fin c_SECBASE_17 * 17 + fin c_SECBASE_18 * 18 + fin c_SECBASE_19 * 19 + fin c_SECBASE_20 * 20 + fin c_SECBASE_21 * 21 + fin c_SECBASE_22 * 22 + fin c_SECBASE_23 * 23 + fin c_SECBASE_24 * 24 + fin c_SECBASE_25 * 25 + fin c_SECBASE_26 * 26 + fin c_SECBASE_27 * 27
    (coinbaseSum t real = (fin c_SECBASE * 50000000 + fin c_SECBASE_1 * 25000000 + fin c_SECBASE_2 * 12500000 + fin c_SECBASE_3 * 6250000 + fin c_SECBASE_4 * 3125000 + fin c_SECBASE_5 * 1562500 + fin c_SECBASE_6 * 781250 + fin c_SECBASE_7 * 390625 + fin c_SECBASE_8 * 195312 + fin c_SECBASE_9 * 97656 + fin c_SECBASE_10 * 48828 + fin c_SECBASE_11 * 24414 + fin c_SECBASE_12 * 12207 + fin c_SECBASE_13 * 6103 + fin c_SECBASE_14 * 3051 + fin c_SECBASE_15 * 1525 + fin c_SECBASE_16 * 762 + fin c_SECBASE_17 * 381 + fin c_SECBASE_18 * 190 + fin c_SECBASE_19 * 95 + fin c_SECBASE_20 * 47 + fin c_SECBASE_21 * 23 + fin c_SECBASE_22 * 11 + fin c_SECBASE_23 * 5 + fin c_SECBASE_24 * 2 + fin c_SECBASE_25 * 1) + (fin c_ASEC + 65536 * fin c_ASEC_1) + (fin c_STXEW * fin c_SEC_LO + 65536 * (fin c_STXEW * fin c_SEC_HI)) + ((fin c_AREL + fin c_RELF_LO) + 65536 * (fin c_AREL_1 + fin c_RELF_HI))
      ∧ ((fin c_SECBASE_27 = 0 ∧ era = hdr.height / 210000)
         ∨ (fin c_SECBASE_27 = 1 ∧ 27 ≤ hdr.height / 210000)))
    ∧ hdr.payloadLen = occSum t real + 13 + (1 + hdr.has2) * 56 + relSum t real * 152 := by
  intro real fin era
  have E := emission_from_trace t segs h W.preprocessed_pinned W.height_bound.1 (Nat.le_of_lt W.height_bound.2) S.acb_bind S.emission
  have O := occupancy_from_trace t segs h W.preprocessed_pinned W.height_bound.1 (Nat.le_of_lt W.height_bound.2)
    S.occupancy S.padding_tail S.op_selectors S.last_row_stxe
  refine ⟨?_, ?_⟩
  · rw [W.height_weld]; exact ⟨E.1, E.2⟩
  · rw [W.payload_len_weld, W.has2_weld]; exact O

end Specie.Premises
