import Specie.Machines.TraceSemantics
import Specie.Machines.CanonicalLayout
import Specie.Machines.ExtractedAcbBindProof
import Specie.Machines.ExtractedEmissionProof
import Specie.Gen.AirColumnSymbols

/-!
Derives the block-reward (emission) identity from a satisfied trace.
For the real prefix of `segs * h` rows, the sum of coinbase amounts entering their commit rows
equals the emission schedule at the chain height (`50000000 >> (height / 210000)`) plus the
security-fee terms, using the satisfaction semantics, the layout's preprocessed row structure and
the two extracted gate regions (`acb_bind` and `emission`), with no per-row hypothesis.
The bind fires on the last real row, not on the trace's last row.
Outside this theorem: the fold welds (height and emission public inputs), the layout pin,
Poseidon2, and the field lift of the regions.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Composition

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout
open Specie.Extracted

/-- The `acb_bind` region as a gate list. -/
def acbBindGates : List Gate := [AcbBind.ogc0, AcbBind.ogc1, AcbBind.ogc2, AcbBind.ogc3, AcbBind.ogc4, AcbBind.ogc5]
/-- The whole `emission` region as a gate list. -/
def emissionGates : List Gate := [Emission.ogc0, Emission.ogc1, Emission.ogc2, Emission.ogc3, Emission.ogc4, Emission.ogc5, Emission.ogc6, Emission.ogc7, Emission.ogc8, Emission.ogc9, Emission.ogc10, Emission.ogc11, Emission.ogc12, Emission.ogc13, Emission.ogc14, Emission.ogc15, Emission.ogc16, Emission.ogc17, Emission.ogc18, Emission.ogc19, Emission.ogc20, Emission.ogc21, Emission.ogc22, Emission.ogc23, Emission.ogc24, Emission.ogc25, Emission.ogc26, Emission.ogc27, Emission.ogc28, Emission.ogc29, Emission.ogc30, Emission.ogc31, Emission.ogc32, Emission.ogc33, Emission.ogc34, Emission.ogc35, Emission.ogc36, Emission.ogc37, Emission.ogc38, Emission.ogc39, Emission.ogc40, Emission.ogc41, Emission.ogc42, Emission.ogc43, Emission.ogc44, Emission.ogc45, Emission.ogc46, Emission.ogc47, Emission.ogc48, Emission.ogc49, Emission.ogc50, Emission.ogc51, Emission.ogc52, Emission.ogc53, Emission.ogc54, Emission.ogc55, Emission.ogc56, Emission.ogc57, Emission.ogc58, Emission.ogc59, Emission.ogc60, Emission.ogc61, Emission.ogc62, Emission.ogc63, Emission.ogc64, Emission.ogc65, Emission.ogc66, Emission.ogc67, Emission.ogc68, Emission.ogc69, Emission.ogc70, Emission.ogc71, Emission.ogc72, Emission.ogc73, Emission.ogc74, Emission.ogc75, Emission.ogc76, Emission.ogc77, Emission.ogc78, Emission.ogc79, Emission.ogc80, Emission.ogc81, Emission.ogc82, Emission.ogc83, Emission.ogc84, Emission.ogc85, Emission.ogc86, Emission.ogc87, Emission.ogc88, Emission.ogc89, Emission.ogc90, Emission.ogc91, Emission.ogc92, Emission.ogc93, Emission.ogc94, Emission.ogc95, Emission.ogc96, Emission.ogc97, Emission.ogc98, Emission.ogc99, Emission.ogc100, Emission.ogc101, Emission.ogc102, Emission.ogc103, Emission.ogc104, Emission.ogc105, Emission.ogc106, Emission.ogc107]

/-- The coinbase sum over the real rows, as the accumulator gates define it. -/
def coinbaseSum (t : Trace) (real : Nat) : Int :=
  AcbBind.sumLo t.main t.pp real + AcbBind.sumHi t.main t.pp real * 65536

/-- The coinbase sum equals the era schedule, tied to the height on both era branches. -/
theorem emission_from_trace (t : Trace) (segs h : Nat) (L : Layout segs h t.pp)
    (hpos : 0 < segs * h) (hT : segs * h ≤ t.T)
    (hA : SatAll t acbBindGates) (hE : SatAll t emissionGates) :
    let real := segs * h
    let fin := t.main (real - 1)
    let era := fin c_SECBASE_1 * 1 + fin c_SECBASE_2 * 2 + fin c_SECBASE_3 * 3 + fin c_SECBASE_4 * 4 + fin c_SECBASE_5 * 5 + fin c_SECBASE_6 * 6 + fin c_SECBASE_7 * 7 + fin c_SECBASE_8 * 8 + fin c_SECBASE_9 * 9 + fin c_SECBASE_10 * 10 + fin c_SECBASE_11 * 11 + fin c_SECBASE_12 * 12 + fin c_SECBASE_13 * 13 + fin c_SECBASE_14 * 14 + fin c_SECBASE_15 * 15 + fin c_SECBASE_16 * 16 + fin c_SECBASE_17 * 17 + fin c_SECBASE_18 * 18 + fin c_SECBASE_19 * 19 + fin c_SECBASE_20 * 20 + fin c_SECBASE_21 * 21 + fin c_SECBASE_22 * 22 + fin c_SECBASE_23 * 23 + fin c_SECBASE_24 * 24 + fin c_SECBASE_25 * 25 + fin c_SECBASE_26 * 26 + fin c_SECBASE_27 * 27
    let height := t.pub_ 118 + t.pub_ 119 * 65536
    coinbaseSum t real = (fin c_SECBASE * 50000000 + fin c_SECBASE_1 * 25000000 + fin c_SECBASE_2 * 12500000 + fin c_SECBASE_3 * 6250000 + fin c_SECBASE_4 * 3125000 + fin c_SECBASE_5 * 1562500 + fin c_SECBASE_6 * 781250 + fin c_SECBASE_7 * 390625 + fin c_SECBASE_8 * 195312 + fin c_SECBASE_9 * 97656 + fin c_SECBASE_10 * 48828 + fin c_SECBASE_11 * 24414 + fin c_SECBASE_12 * 12207 + fin c_SECBASE_13 * 6103 + fin c_SECBASE_14 * 3051 + fin c_SECBASE_15 * 1525 + fin c_SECBASE_16 * 762 + fin c_SECBASE_17 * 381 + fin c_SECBASE_18 * 190 + fin c_SECBASE_19 * 95 + fin c_SECBASE_20 * 47 + fin c_SECBASE_21 * 23 + fin c_SECBASE_22 * 11 + fin c_SECBASE_23 * 5 + fin c_SECBASE_24 * 2 + fin c_SECBASE_25 * 1) + (fin c_ASEC + 65536 * fin c_ASEC_1) + (fin c_STXEW * fin c_SEC_LO + 65536 * (fin c_STXEW * fin c_SEC_HI)) + ((fin c_AREL + fin c_RELF_LO) + 65536 * (fin c_AREL_1 + fin c_RELF_HI))
      ∧ ((fin c_SECBASE_27 = 0 ∧ era = height / 210000)
         ∨ (fin c_SECBASE_27 = 1 ∧ 27 ≤ height / 210000)) := by
  intro real fin era height
  have hreal : real = segs * h := rfl
  have hr : real - 1 < t.T := by omega
  have hsel : t.pp (real - 1) 8 = 1 := L.sfin_last_real hpos
  have hem := Emission.extracted_emission_scheduled (t.main (real - 1)) (t.main (nextRow t.T (real - 1)))
    (t.pp (real - 1)) (t.pp (nextRow t.T (real - 1))) t.pub_ (first (real - 1)) (last t.T (real - 1)) (trans t.T (real - 1))
    hsel
    ((hE.get (g := Emission.ogc0) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc1) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc2) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc5) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc6) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc7) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc8) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc9) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc10) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc11) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc12) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc13) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc14) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc15) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc16) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc17) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc18) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc19) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc20) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc21) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc22) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc23) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc24) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc25) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc26) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc27) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc28) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc29) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc30) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc31) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc32) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc33) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc34) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc35) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc36) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc37) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc38) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc39) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc40) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc41) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc42) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc43) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc44) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc45) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc46) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc47) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc48) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc49) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc50) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc51) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc52) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc53) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc54) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc55) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc56) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc57) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc58) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc59) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc60) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc61) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc62) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc63) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc64) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc65) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc66) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc67) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc68) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc69) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc70) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc71) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc72) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc73) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc74) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc75) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc76) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc77) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc78) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc79) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc80) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc81) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc82) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc83) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc84) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc85) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc86) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc87) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc88) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc89) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc90) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc91) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc92) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc93) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc94) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc95) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc96) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc97) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc98) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc99) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc100) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc101) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc102) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc103) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc104) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc105) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc106) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc107) (by simp [emissionGates])).row (real - 1) hr)
  have hend := AcbBind.extracted_acb_end_to_end (t.main (real - 1)) (t.main (nextRow t.T (real - 1)))
    (t.pp (real - 1)) (t.pp (nextRow t.T (real - 1))) t.pub_ (first (real - 1)) (last t.T (real - 1)) (trans t.T (real - 1))
    hsel
    ((hA.get (g := AcbBind.ogc4) (by simp [acbBindGates])).row (real - 1) hr)
    ((hA.get (g := AcbBind.ogc5) (by simp [acbBindGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc106) (by simp [emissionGates])).row (real - 1) hr)
    ((hE.get (g := Emission.ogc107) (by simp [emissionGates])).row (real - 1) hr)
  have h0T : 0 < t.T := by omega
  have hseed := AcbBind.extracted_acb_seed (t.main 0) (t.main (nextRow t.T 0)) (t.pp 0) (t.pp (nextRow t.T 0)) t.pub_
    (first 0) (last t.T 0) (trans t.T 0) L.sgen_zero
    ((hA.get (g := AcbBind.ogc2) (by simp [acbBindGates])).row 0 h0T)
    ((hA.get (g := AcbBind.ogc3) (by simp [acbBindGates])).row 0 h0T)
  have hstep : ∀ i, i + 1 < real →
      t.main (i + 1) c_ACB = t.main i c_ACB + AcbBind.contribLo t.main t.pp (i + 1)
      ∧ t.main (i + 1) c_ACB_1 = t.main i c_ACB_1 + AcbBind.contribHi t.main t.pp (i + 1) := by
    intro i hi
    have hi' : i + 1 < t.T := by omega
    exact AcbBind.extracted_acb_step (t.main i) (t.main (i + 1)) (t.pp i) (t.pp (i + 1)) t.pub_ (first i) 0 1 rfl
      ((hA.get (g := AcbBind.ogc0) (by simp [acbBindGates])).interior i hi')
      ((hA.get (g := AcbBind.ogc1) (by simp [acbBindGates])).interior i hi')
  have hsum := AcbBind.acb_final_is_coinbase_sum t.main t.pp real hpos (L.sc0_zero hpos) hseed.1 hseed.2
    (fun i hi => (hstep i hi).1) (fun i hi => (hstep i hi).2)
  have hcs : coinbaseSum t real = t.main (real - 1) c_ACB + t.main (real - 1) c_ACB_1 * 65536 := by
    unfold coinbaseSum; rw [hsum.1, hsum.2]
  rw [hcs]
  exact ⟨hend, hem.2⟩

end Specie.Composition
