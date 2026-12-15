import Specie.Gen.ExtractedEmission
import Specie.Gen.AirColumnSymbols

/-!
Proofs about the block-reward (emission) gates of the block AIR, from the extracted gates.
The gates are generated from `BlockAir::eval`. The era is a one-hot over 28 selectors (eras 0..26
plus one saturating selector for era 27 and later), with the height remainder and its complement
held as 18-bit values. The schedule 50000000 >> era enters as literal coefficients on the selectors.
The proofs never split on the era: the one-hot is consumed as a weighted sum and `omega` does the
division by the halving interval (210000). The saturating flag is split once, because some gates
are multiplied by it and by its complement, and `omega` cannot take a product of two unknowns.
Past era 27 the emission is zero.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace Specie.Extracted.Emission

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- A value x with x*(x-1) = 0 lies between 0 and 1. -/
theorem bit_bound (x : Int) (h : x * (x - 1) = 0) : 0 ≤ x ∧ x ≤ 1 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> omega

/-- The emission public-input limbs equal the schedule coefficient of the selected era. -/
theorem extracted_emission_amount
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hsel : lp 8 = 1)
    (h106 : ogc106 l n lp np pub_ FIRST LAST TRANS = 0)
    (h107 : ogc107 l n lp np pub_ FIRST LAST TRANS = 0) :
    pub_ 24 + pub_ 25 * 65536 = l c_SECBASE * 50000000 + l c_SECBASE_1 * 25000000 + l c_SECBASE_2 * 12500000 + l c_SECBASE_3 * 6250000 + l c_SECBASE_4 * 3125000 + l c_SECBASE_5 * 1562500 + l c_SECBASE_6 * 781250 + l c_SECBASE_7 * 390625 + l c_SECBASE_8 * 195312 + l c_SECBASE_9 * 97656 + l c_SECBASE_10 * 48828 + l c_SECBASE_11 * 24414 + l c_SECBASE_12 * 12207 + l c_SECBASE_13 * 6103 + l c_SECBASE_14 * 3051 + l c_SECBASE_15 * 1525 + l c_SECBASE_16 * 762 + l c_SECBASE_17 * 381 + l c_SECBASE_18 * 190 + l c_SECBASE_19 * 95 + l c_SECBASE_20 * 47 + l c_SECBASE_21 * 23 + l c_SECBASE_22 * 11 + l c_SECBASE_23 * 5 + l c_SECBASE_24 * 2 + l c_SECBASE_25 * 1 := by
  simp only [ogc106, ogc107, hsel, Int.one_mul] at h106 h107
  omega

/-- The era weighted sum lies in 0..27. -/
theorem extracted_emission_era_range
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (h0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS = 0)
    (h7 : ogc7 l n lp np pub_ FIRST LAST TRANS = 0)
    (h8 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0)
    (h9 : ogc9 l n lp np pub_ FIRST LAST TRANS = 0)
    (h10 : ogc10 l n lp np pub_ FIRST LAST TRANS = 0)
    (h11 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0)
    (h12 : ogc12 l n lp np pub_ FIRST LAST TRANS = 0)
    (h13 : ogc13 l n lp np pub_ FIRST LAST TRANS = 0)
    (h14 : ogc14 l n lp np pub_ FIRST LAST TRANS = 0)
    (h15 : ogc15 l n lp np pub_ FIRST LAST TRANS = 0)
    (h16 : ogc16 l n lp np pub_ FIRST LAST TRANS = 0)
    (h17 : ogc17 l n lp np pub_ FIRST LAST TRANS = 0)
    (h18 : ogc18 l n lp np pub_ FIRST LAST TRANS = 0)
    (h19 : ogc19 l n lp np pub_ FIRST LAST TRANS = 0)
    (h20 : ogc20 l n lp np pub_ FIRST LAST TRANS = 0)
    (h21 : ogc21 l n lp np pub_ FIRST LAST TRANS = 0)
    (h22 : ogc22 l n lp np pub_ FIRST LAST TRANS = 0)
    (h23 : ogc23 l n lp np pub_ FIRST LAST TRANS = 0)
    (h24 : ogc24 l n lp np pub_ FIRST LAST TRANS = 0)
    (h25 : ogc25 l n lp np pub_ FIRST LAST TRANS = 0)
    (h26 : ogc26 l n lp np pub_ FIRST LAST TRANS = 0)
    (h27 : ogc27 l n lp np pub_ FIRST LAST TRANS = 0)
    (h28 : ogc28 l n lp np pub_ FIRST LAST TRANS = 0)
    (h29 : ogc29 l n lp np pub_ FIRST LAST TRANS = 0)
    (h30 : ogc30 l n lp np pub_ FIRST LAST TRANS = 0)
    (h31 : ogc31 l n lp np pub_ FIRST LAST TRANS = 0)
    (h34 : ogc34 l n lp np pub_ FIRST LAST TRANS = 0) :
    0 ≤ l c_SECBASE_1 * 1 + l c_SECBASE_2 * 2 + l c_SECBASE_3 * 3 + l c_SECBASE_4 * 4 + l c_SECBASE_5 * 5 + l c_SECBASE_6 * 6 + l c_SECBASE_7 * 7 + l c_SECBASE_8 * 8 + l c_SECBASE_9 * 9 + l c_SECBASE_10 * 10 + l c_SECBASE_11 * 11 + l c_SECBASE_12 * 12 + l c_SECBASE_13 * 13 + l c_SECBASE_14 * 14 + l c_SECBASE_15 * 15 + l c_SECBASE_16 * 16 + l c_SECBASE_17 * 17 + l c_SECBASE_18 * 18 + l c_SECBASE_19 * 19 + l c_SECBASE_20 * 20 + l c_SECBASE_21 * 21 + l c_SECBASE_22 * 22 + l c_SECBASE_23 * 23 + l c_SECBASE_24 * 24 + l c_SECBASE_25 * 25 + l c_SECBASE_26 * 26 + l c_SECBASE_27 * 27 ∧ l c_SECBASE_1 * 1 + l c_SECBASE_2 * 2 + l c_SECBASE_3 * 3 + l c_SECBASE_4 * 4 + l c_SECBASE_5 * 5 + l c_SECBASE_6 * 6 + l c_SECBASE_7 * 7 + l c_SECBASE_8 * 8 + l c_SECBASE_9 * 9 + l c_SECBASE_10 * 10 + l c_SECBASE_11 * 11 + l c_SECBASE_12 * 12 + l c_SECBASE_13 * 13 + l c_SECBASE_14 * 14 + l c_SECBASE_15 * 15 + l c_SECBASE_16 * 16 + l c_SECBASE_17 * 17 + l c_SECBASE_18 * 18 + l c_SECBASE_19 * 19 + l c_SECBASE_20 * 20 + l c_SECBASE_21 * 21 + l c_SECBASE_22 * 22 + l c_SECBASE_23 * 23 + l c_SECBASE_24 * 24 + l c_SECBASE_25 * 25 + l c_SECBASE_26 * 26 + l c_SECBASE_27 * 27 ≤ 27 := by
  simp only [ogc0] at h0
  simp only [ogc5] at h5
  simp only [ogc6] at h6
  simp only [ogc7] at h7
  simp only [ogc8] at h8
  simp only [ogc9] at h9
  simp only [ogc10] at h10
  simp only [ogc11] at h11
  simp only [ogc12] at h12
  simp only [ogc13] at h13
  simp only [ogc14] at h14
  simp only [ogc15] at h15
  simp only [ogc16] at h16
  simp only [ogc17] at h17
  simp only [ogc18] at h18
  simp only [ogc19] at h19
  simp only [ogc20] at h20
  simp only [ogc21] at h21
  simp only [ogc22] at h22
  simp only [ogc23] at h23
  simp only [ogc24] at h24
  simp only [ogc25] at h25
  simp only [ogc26] at h26
  simp only [ogc27] at h27
  simp only [ogc28] at h28
  simp only [ogc29] at h29
  simp only [ogc30] at h30
  simp only [ogc31] at h31
  simp only [ogc34] at h34
  obtain ⟨blo5766, bhi5766⟩ := bit_bound _ h5
  obtain ⟨blo5767, bhi5767⟩ := bit_bound _ h6
  obtain ⟨blo5768, bhi5768⟩ := bit_bound _ h7
  obtain ⟨blo5769, bhi5769⟩ := bit_bound _ h8
  obtain ⟨blo5770, bhi5770⟩ := bit_bound _ h9
  obtain ⟨blo5771, bhi5771⟩ := bit_bound _ h10
  obtain ⟨blo5772, bhi5772⟩ := bit_bound _ h11
  obtain ⟨blo5773, bhi5773⟩ := bit_bound _ h12
  obtain ⟨blo5774, bhi5774⟩ := bit_bound _ h13
  obtain ⟨blo5775, bhi5775⟩ := bit_bound _ h14
  obtain ⟨blo5776, bhi5776⟩ := bit_bound _ h15
  obtain ⟨blo5777, bhi5777⟩ := bit_bound _ h16
  obtain ⟨blo5778, bhi5778⟩ := bit_bound _ h17
  obtain ⟨blo5779, bhi5779⟩ := bit_bound _ h18
  obtain ⟨blo5780, bhi5780⟩ := bit_bound _ h19
  obtain ⟨blo5781, bhi5781⟩ := bit_bound _ h20
  obtain ⟨blo5782, bhi5782⟩ := bit_bound _ h21
  obtain ⟨blo5783, bhi5783⟩ := bit_bound _ h22
  obtain ⟨blo5784, bhi5784⟩ := bit_bound _ h23
  obtain ⟨blo5785, bhi5785⟩ := bit_bound _ h24
  obtain ⟨blo5786, bhi5786⟩ := bit_bound _ h25
  obtain ⟨blo5787, bhi5787⟩ := bit_bound _ h26
  obtain ⟨blo5788, bhi5788⟩ := bit_bound _ h27
  obtain ⟨blo5789, bhi5789⟩ := bit_bound _ h28
  obtain ⟨blo5790, bhi5790⟩ := bit_bound _ h29
  obtain ⟨blo5791, bhi5791⟩ := bit_bound _ h30
  obtain ⟨blo5792, bhi5792⟩ := bit_bound _ h31
  obtain ⟨blo5793, bhi5793⟩ := bit_bound _ h34
  omega

/-- On the non-saturated branch the height remainder is in 0..209999. -/
theorem extracted_emission_rem_range
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hns : l c_SECBASE_27 = 0)
    (h1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (h36 : ogc36 l n lp np pub_ FIRST LAST TRANS = 0)
    (h37 : ogc37 l n lp np pub_ FIRST LAST TRANS = 0)
    (h38 : ogc38 l n lp np pub_ FIRST LAST TRANS = 0)
    (h39 : ogc39 l n lp np pub_ FIRST LAST TRANS = 0)
    (h40 : ogc40 l n lp np pub_ FIRST LAST TRANS = 0)
    (h41 : ogc41 l n lp np pub_ FIRST LAST TRANS = 0)
    (h42 : ogc42 l n lp np pub_ FIRST LAST TRANS = 0)
    (h43 : ogc43 l n lp np pub_ FIRST LAST TRANS = 0)
    (h44 : ogc44 l n lp np pub_ FIRST LAST TRANS = 0)
    (h45 : ogc45 l n lp np pub_ FIRST LAST TRANS = 0)
    (h46 : ogc46 l n lp np pub_ FIRST LAST TRANS = 0)
    (h47 : ogc47 l n lp np pub_ FIRST LAST TRANS = 0)
    (h48 : ogc48 l n lp np pub_ FIRST LAST TRANS = 0)
    (h49 : ogc49 l n lp np pub_ FIRST LAST TRANS = 0)
    (h50 : ogc50 l n lp np pub_ FIRST LAST TRANS = 0)
    (h51 : ogc51 l n lp np pub_ FIRST LAST TRANS = 0)
    (h52 : ogc52 l n lp np pub_ FIRST LAST TRANS = 0)
    (h53 : ogc53 l n lp np pub_ FIRST LAST TRANS = 0)
    (h54 : ogc54 l n lp np pub_ FIRST LAST TRANS = 0)
    (h55 : ogc55 l n lp np pub_ FIRST LAST TRANS = 0)
    (h56 : ogc56 l n lp np pub_ FIRST LAST TRANS = 0)
    (h57 : ogc57 l n lp np pub_ FIRST LAST TRANS = 0)
    (h58 : ogc58 l n lp np pub_ FIRST LAST TRANS = 0)
    (h59 : ogc59 l n lp np pub_ FIRST LAST TRANS = 0)
    (h60 : ogc60 l n lp np pub_ FIRST LAST TRANS = 0)
    (h61 : ogc61 l n lp np pub_ FIRST LAST TRANS = 0)
    (h62 : ogc62 l n lp np pub_ FIRST LAST TRANS = 0)
    (h63 : ogc63 l n lp np pub_ FIRST LAST TRANS = 0)
    (h64 : ogc64 l n lp np pub_ FIRST LAST TRANS = 0)
    (h65 : ogc65 l n lp np pub_ FIRST LAST TRANS = 0)
    (h66 : ogc66 l n lp np pub_ FIRST LAST TRANS = 0)
    (h67 : ogc67 l n lp np pub_ FIRST LAST TRANS = 0)
    (h68 : ogc68 l n lp np pub_ FIRST LAST TRANS = 0)
    (h69 : ogc69 l n lp np pub_ FIRST LAST TRANS = 0)
    (h70 : ogc70 l n lp np pub_ FIRST LAST TRANS = 0)
    (h71 : ogc71 l n lp np pub_ FIRST LAST TRANS = 0) :
    0 ≤ l c_ERA2REM * 1 + l c_ERA2REM_1 * 2 + l c_ERA2REM_2 * 4 + l c_ERA2REM_3 * 8 + l c_ERA2REM_4 * 16 + l c_ERA2REM_5 * 32 + l c_ERA2REM_6 * 64 + l c_ERA2REM_7 * 128 + l c_ERA2REM_8 * 256 + l c_ERA2REM_9 * 512 + l c_ERA2REM_10 * 1024 + l c_ERA2REM_11 * 2048 + l c_ERA2REM_12 * 4096 + l c_ERA2REM_13 * 8192 + l c_ERA2REM_14 * 16384 + l c_ERA2REM_15 * 32768 + l c_ERA2REM_16 * 65536 + l c_ERA2REM_17 * 131072 ∧ l c_ERA2REM * 1 + l c_ERA2REM_1 * 2 + l c_ERA2REM_2 * 4 + l c_ERA2REM_3 * 8 + l c_ERA2REM_4 * 16 + l c_ERA2REM_5 * 32 + l c_ERA2REM_6 * 64 + l c_ERA2REM_7 * 128 + l c_ERA2REM_8 * 256 + l c_ERA2REM_9 * 512 + l c_ERA2REM_10 * 1024 + l c_ERA2REM_11 * 2048 + l c_ERA2REM_12 * 4096 + l c_ERA2REM_13 * 8192 + l c_ERA2REM_14 * 16384 + l c_ERA2REM_15 * 32768 + l c_ERA2REM_16 * 65536 + l c_ERA2REM_17 * 131072 ≤ 209999 := by
  simp only [ogc1, hns, Int.sub_zero, Int.one_mul] at h1
  simp only [ogc36] at h36
  simp only [ogc37] at h37
  simp only [ogc38] at h38
  simp only [ogc39] at h39
  simp only [ogc40] at h40
  simp only [ogc41] at h41
  simp only [ogc42] at h42
  simp only [ogc43] at h43
  simp only [ogc44] at h44
  simp only [ogc45] at h45
  simp only [ogc46] at h46
  simp only [ogc47] at h47
  simp only [ogc48] at h48
  simp only [ogc49] at h49
  simp only [ogc50] at h50
  simp only [ogc51] at h51
  simp only [ogc52] at h52
  simp only [ogc53] at h53
  simp only [ogc54] at h54
  simp only [ogc55] at h55
  simp only [ogc56] at h56
  simp only [ogc57] at h57
  simp only [ogc58] at h58
  simp only [ogc59] at h59
  simp only [ogc60] at h60
  simp only [ogc61] at h61
  simp only [ogc62] at h62
  simp only [ogc63] at h63
  simp only [ogc64] at h64
  simp only [ogc65] at h65
  simp only [ogc66] at h66
  simp only [ogc67] at h67
  simp only [ogc68] at h68
  simp only [ogc69] at h69
  simp only [ogc70] at h70
  simp only [ogc71] at h71
  obtain ⟨blo5794, bhi5794⟩ := bit_bound _ h36
  obtain ⟨blo5795, bhi5795⟩ := bit_bound _ h37
  obtain ⟨blo5796, bhi5796⟩ := bit_bound _ h38
  obtain ⟨blo5797, bhi5797⟩ := bit_bound _ h39
  obtain ⟨blo5798, bhi5798⟩ := bit_bound _ h40
  obtain ⟨blo5799, bhi5799⟩ := bit_bound _ h41
  obtain ⟨blo5800, bhi5800⟩ := bit_bound _ h42
  obtain ⟨blo5801, bhi5801⟩ := bit_bound _ h43
  obtain ⟨blo5802, bhi5802⟩ := bit_bound _ h44
  obtain ⟨blo5803, bhi5803⟩ := bit_bound _ h45
  obtain ⟨blo5804, bhi5804⟩ := bit_bound _ h46
  obtain ⟨blo5805, bhi5805⟩ := bit_bound _ h47
  obtain ⟨blo5806, bhi5806⟩ := bit_bound _ h48
  obtain ⟨blo5807, bhi5807⟩ := bit_bound _ h49
  obtain ⟨blo5808, bhi5808⟩ := bit_bound _ h50
  obtain ⟨blo5809, bhi5809⟩ := bit_bound _ h51
  obtain ⟨blo5810, bhi5810⟩ := bit_bound _ h52
  obtain ⟨blo5811, bhi5811⟩ := bit_bound _ h53
  obtain ⟨blo5812, bhi5812⟩ := bit_bound _ h54
  obtain ⟨blo5813, bhi5813⟩ := bit_bound _ h55
  obtain ⟨blo5814, bhi5814⟩ := bit_bound _ h56
  obtain ⟨blo5815, bhi5815⟩ := bit_bound _ h57
  obtain ⟨blo5816, bhi5816⟩ := bit_bound _ h58
  obtain ⟨blo5817, bhi5817⟩ := bit_bound _ h59
  obtain ⟨blo5818, bhi5818⟩ := bit_bound _ h60
  obtain ⟨blo5819, bhi5819⟩ := bit_bound _ h61
  obtain ⟨blo5820, bhi5820⟩ := bit_bound _ h62
  obtain ⟨blo5821, bhi5821⟩ := bit_bound _ h63
  obtain ⟨blo5822, bhi5822⟩ := bit_bound _ h64
  obtain ⟨blo5823, bhi5823⟩ := bit_bound _ h65
  obtain ⟨blo5824, bhi5824⟩ := bit_bound _ h66
  obtain ⟨blo5825, bhi5825⟩ := bit_bound _ h67
  obtain ⟨blo5826, bhi5826⟩ := bit_bound _ h68
  obtain ⟨blo5827, bhi5827⟩ := bit_bound _ h69
  obtain ⟨blo5828, bhi5828⟩ := bit_bound _ h70
  obtain ⟨blo5829, bhi5829⟩ := bit_bound _ h71
  omega

/-- Emission equals the schedule at the era, and that era follows from the height. -/
theorem extracted_emission_scheduled
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hsel : lp 8 = 1)
    (h0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (h1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS = 0)
    (h7 : ogc7 l n lp np pub_ FIRST LAST TRANS = 0)
    (h8 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0)
    (h9 : ogc9 l n lp np pub_ FIRST LAST TRANS = 0)
    (h10 : ogc10 l n lp np pub_ FIRST LAST TRANS = 0)
    (h11 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0)
    (h12 : ogc12 l n lp np pub_ FIRST LAST TRANS = 0)
    (h13 : ogc13 l n lp np pub_ FIRST LAST TRANS = 0)
    (h14 : ogc14 l n lp np pub_ FIRST LAST TRANS = 0)
    (h15 : ogc15 l n lp np pub_ FIRST LAST TRANS = 0)
    (h16 : ogc16 l n lp np pub_ FIRST LAST TRANS = 0)
    (h17 : ogc17 l n lp np pub_ FIRST LAST TRANS = 0)
    (h18 : ogc18 l n lp np pub_ FIRST LAST TRANS = 0)
    (h19 : ogc19 l n lp np pub_ FIRST LAST TRANS = 0)
    (h20 : ogc20 l n lp np pub_ FIRST LAST TRANS = 0)
    (h21 : ogc21 l n lp np pub_ FIRST LAST TRANS = 0)
    (h22 : ogc22 l n lp np pub_ FIRST LAST TRANS = 0)
    (h23 : ogc23 l n lp np pub_ FIRST LAST TRANS = 0)
    (h24 : ogc24 l n lp np pub_ FIRST LAST TRANS = 0)
    (h25 : ogc25 l n lp np pub_ FIRST LAST TRANS = 0)
    (h26 : ogc26 l n lp np pub_ FIRST LAST TRANS = 0)
    (h27 : ogc27 l n lp np pub_ FIRST LAST TRANS = 0)
    (h28 : ogc28 l n lp np pub_ FIRST LAST TRANS = 0)
    (h29 : ogc29 l n lp np pub_ FIRST LAST TRANS = 0)
    (h30 : ogc30 l n lp np pub_ FIRST LAST TRANS = 0)
    (h31 : ogc31 l n lp np pub_ FIRST LAST TRANS = 0)
    (h32 : ogc32 l n lp np pub_ FIRST LAST TRANS = 0)
    (h33 : ogc33 l n lp np pub_ FIRST LAST TRANS = 0)
    (h34 : ogc34 l n lp np pub_ FIRST LAST TRANS = 0)
    (h35 : ogc35 l n lp np pub_ FIRST LAST TRANS = 0)
    (h36 : ogc36 l n lp np pub_ FIRST LAST TRANS = 0)
    (h37 : ogc37 l n lp np pub_ FIRST LAST TRANS = 0)
    (h38 : ogc38 l n lp np pub_ FIRST LAST TRANS = 0)
    (h39 : ogc39 l n lp np pub_ FIRST LAST TRANS = 0)
    (h40 : ogc40 l n lp np pub_ FIRST LAST TRANS = 0)
    (h41 : ogc41 l n lp np pub_ FIRST LAST TRANS = 0)
    (h42 : ogc42 l n lp np pub_ FIRST LAST TRANS = 0)
    (h43 : ogc43 l n lp np pub_ FIRST LAST TRANS = 0)
    (h44 : ogc44 l n lp np pub_ FIRST LAST TRANS = 0)
    (h45 : ogc45 l n lp np pub_ FIRST LAST TRANS = 0)
    (h46 : ogc46 l n lp np pub_ FIRST LAST TRANS = 0)
    (h47 : ogc47 l n lp np pub_ FIRST LAST TRANS = 0)
    (h48 : ogc48 l n lp np pub_ FIRST LAST TRANS = 0)
    (h49 : ogc49 l n lp np pub_ FIRST LAST TRANS = 0)
    (h50 : ogc50 l n lp np pub_ FIRST LAST TRANS = 0)
    (h51 : ogc51 l n lp np pub_ FIRST LAST TRANS = 0)
    (h52 : ogc52 l n lp np pub_ FIRST LAST TRANS = 0)
    (h53 : ogc53 l n lp np pub_ FIRST LAST TRANS = 0)
    (h54 : ogc54 l n lp np pub_ FIRST LAST TRANS = 0)
    (h55 : ogc55 l n lp np pub_ FIRST LAST TRANS = 0)
    (h56 : ogc56 l n lp np pub_ FIRST LAST TRANS = 0)
    (h57 : ogc57 l n lp np pub_ FIRST LAST TRANS = 0)
    (h58 : ogc58 l n lp np pub_ FIRST LAST TRANS = 0)
    (h59 : ogc59 l n lp np pub_ FIRST LAST TRANS = 0)
    (h60 : ogc60 l n lp np pub_ FIRST LAST TRANS = 0)
    (h61 : ogc61 l n lp np pub_ FIRST LAST TRANS = 0)
    (h62 : ogc62 l n lp np pub_ FIRST LAST TRANS = 0)
    (h63 : ogc63 l n lp np pub_ FIRST LAST TRANS = 0)
    (h64 : ogc64 l n lp np pub_ FIRST LAST TRANS = 0)
    (h65 : ogc65 l n lp np pub_ FIRST LAST TRANS = 0)
    (h66 : ogc66 l n lp np pub_ FIRST LAST TRANS = 0)
    (h67 : ogc67 l n lp np pub_ FIRST LAST TRANS = 0)
    (h68 : ogc68 l n lp np pub_ FIRST LAST TRANS = 0)
    (h69 : ogc69 l n lp np pub_ FIRST LAST TRANS = 0)
    (h70 : ogc70 l n lp np pub_ FIRST LAST TRANS = 0)
    (h71 : ogc71 l n lp np pub_ FIRST LAST TRANS = 0)
    (h72 : ogc72 l n lp np pub_ FIRST LAST TRANS = 0)
    (h73 : ogc73 l n lp np pub_ FIRST LAST TRANS = 0)
    (h74 : ogc74 l n lp np pub_ FIRST LAST TRANS = 0)
    (h75 : ogc75 l n lp np pub_ FIRST LAST TRANS = 0)
    (h76 : ogc76 l n lp np pub_ FIRST LAST TRANS = 0)
    (h77 : ogc77 l n lp np pub_ FIRST LAST TRANS = 0)
    (h78 : ogc78 l n lp np pub_ FIRST LAST TRANS = 0)
    (h79 : ogc79 l n lp np pub_ FIRST LAST TRANS = 0)
    (h80 : ogc80 l n lp np pub_ FIRST LAST TRANS = 0)
    (h81 : ogc81 l n lp np pub_ FIRST LAST TRANS = 0)
    (h82 : ogc82 l n lp np pub_ FIRST LAST TRANS = 0)
    (h83 : ogc83 l n lp np pub_ FIRST LAST TRANS = 0)
    (h84 : ogc84 l n lp np pub_ FIRST LAST TRANS = 0)
    (h85 : ogc85 l n lp np pub_ FIRST LAST TRANS = 0)
    (h86 : ogc86 l n lp np pub_ FIRST LAST TRANS = 0)
    (h87 : ogc87 l n lp np pub_ FIRST LAST TRANS = 0)
    (h88 : ogc88 l n lp np pub_ FIRST LAST TRANS = 0)
    (h89 : ogc89 l n lp np pub_ FIRST LAST TRANS = 0)
    (h90 : ogc90 l n lp np pub_ FIRST LAST TRANS = 0)
    (h91 : ogc91 l n lp np pub_ FIRST LAST TRANS = 0)
    (h92 : ogc92 l n lp np pub_ FIRST LAST TRANS = 0)
    (h93 : ogc93 l n lp np pub_ FIRST LAST TRANS = 0)
    (h94 : ogc94 l n lp np pub_ FIRST LAST TRANS = 0)
    (h95 : ogc95 l n lp np pub_ FIRST LAST TRANS = 0)
    (h96 : ogc96 l n lp np pub_ FIRST LAST TRANS = 0)
    (h97 : ogc97 l n lp np pub_ FIRST LAST TRANS = 0)
    (h98 : ogc98 l n lp np pub_ FIRST LAST TRANS = 0)
    (h99 : ogc99 l n lp np pub_ FIRST LAST TRANS = 0)
    (h100 : ogc100 l n lp np pub_ FIRST LAST TRANS = 0)
    (h101 : ogc101 l n lp np pub_ FIRST LAST TRANS = 0)
    (h102 : ogc102 l n lp np pub_ FIRST LAST TRANS = 0)
    (h103 : ogc103 l n lp np pub_ FIRST LAST TRANS = 0)
    (h104 : ogc104 l n lp np pub_ FIRST LAST TRANS = 0)
    (h105 : ogc105 l n lp np pub_ FIRST LAST TRANS = 0)
    (h106 : ogc106 l n lp np pub_ FIRST LAST TRANS = 0)
    (h107 : ogc107 l n lp np pub_ FIRST LAST TRANS = 0) :
    (pub_ 24 + pub_ 25 * 65536 = l c_SECBASE * 50000000 + l c_SECBASE_1 * 25000000 + l c_SECBASE_2 * 12500000 + l c_SECBASE_3 * 6250000 + l c_SECBASE_4 * 3125000 + l c_SECBASE_5 * 1562500 + l c_SECBASE_6 * 781250 + l c_SECBASE_7 * 390625 + l c_SECBASE_8 * 195312 + l c_SECBASE_9 * 97656 + l c_SECBASE_10 * 48828 + l c_SECBASE_11 * 24414 + l c_SECBASE_12 * 12207 + l c_SECBASE_13 * 6103 + l c_SECBASE_14 * 3051 + l c_SECBASE_15 * 1525 + l c_SECBASE_16 * 762 + l c_SECBASE_17 * 381 + l c_SECBASE_18 * 190 + l c_SECBASE_19 * 95 + l c_SECBASE_20 * 47 + l c_SECBASE_21 * 23 + l c_SECBASE_22 * 11 + l c_SECBASE_23 * 5 + l c_SECBASE_24 * 2 + l c_SECBASE_25 * 1)
    ∧ ((l c_SECBASE_27 = 0 ∧ l c_SECBASE_1 * 1 + l c_SECBASE_2 * 2 + l c_SECBASE_3 * 3 + l c_SECBASE_4 * 4 + l c_SECBASE_5 * 5 + l c_SECBASE_6 * 6 + l c_SECBASE_7 * 7 + l c_SECBASE_8 * 8 + l c_SECBASE_9 * 9 + l c_SECBASE_10 * 10 + l c_SECBASE_11 * 11 + l c_SECBASE_12 * 12 + l c_SECBASE_13 * 13 + l c_SECBASE_14 * 14 + l c_SECBASE_15 * 15 + l c_SECBASE_16 * 16 + l c_SECBASE_17 * 17 + l c_SECBASE_18 * 18 + l c_SECBASE_19 * 19 + l c_SECBASE_20 * 20 + l c_SECBASE_21 * 21 + l c_SECBASE_22 * 22 + l c_SECBASE_23 * 23 + l c_SECBASE_24 * 24 + l c_SECBASE_25 * 25 + l c_SECBASE_26 * 26 + l c_SECBASE_27 * 27 = (pub_ 118 + pub_ 119 * 65536) / 210000)
       ∨ (l c_SECBASE_27 = 1 ∧ 27 ≤ (pub_ 118 + pub_ 119 * 65536) / 210000)) := by
  simp only [ogc5] at h5
  simp only [ogc6] at h6
  simp only [ogc7] at h7
  simp only [ogc8] at h8
  simp only [ogc9] at h9
  simp only [ogc10] at h10
  simp only [ogc11] at h11
  simp only [ogc12] at h12
  simp only [ogc13] at h13
  simp only [ogc14] at h14
  simp only [ogc15] at h15
  simp only [ogc16] at h16
  simp only [ogc17] at h17
  simp only [ogc18] at h18
  simp only [ogc19] at h19
  simp only [ogc20] at h20
  simp only [ogc21] at h21
  simp only [ogc22] at h22
  simp only [ogc23] at h23
  simp only [ogc24] at h24
  simp only [ogc25] at h25
  simp only [ogc26] at h26
  simp only [ogc27] at h27
  simp only [ogc28] at h28
  simp only [ogc29] at h29
  simp only [ogc30] at h30
  simp only [ogc31] at h31
  simp only [ogc34] at h34
  simp only [ogc36] at h36
  simp only [ogc37] at h37
  simp only [ogc38] at h38
  simp only [ogc39] at h39
  simp only [ogc40] at h40
  simp only [ogc41] at h41
  simp only [ogc42] at h42
  simp only [ogc43] at h43
  simp only [ogc44] at h44
  simp only [ogc45] at h45
  simp only [ogc46] at h46
  simp only [ogc47] at h47
  simp only [ogc48] at h48
  simp only [ogc49] at h49
  simp only [ogc50] at h50
  simp only [ogc51] at h51
  simp only [ogc52] at h52
  simp only [ogc53] at h53
  simp only [ogc54] at h54
  simp only [ogc55] at h55
  simp only [ogc56] at h56
  simp only [ogc57] at h57
  simp only [ogc58] at h58
  simp only [ogc59] at h59
  simp only [ogc60] at h60
  simp only [ogc61] at h61
  simp only [ogc62] at h62
  simp only [ogc63] at h63
  simp only [ogc64] at h64
  simp only [ogc65] at h65
  simp only [ogc66] at h66
  simp only [ogc67] at h67
  simp only [ogc68] at h68
  simp only [ogc69] at h69
  simp only [ogc70] at h70
  simp only [ogc71] at h71
  simp only [ogc72] at h72
  simp only [ogc73] at h73
  simp only [ogc74] at h74
  simp only [ogc75] at h75
  simp only [ogc76] at h76
  simp only [ogc77] at h77
  simp only [ogc78] at h78
  simp only [ogc79] at h79
  simp only [ogc80] at h80
  simp only [ogc81] at h81
  simp only [ogc82] at h82
  simp only [ogc83] at h83
  simp only [ogc84] at h84
  simp only [ogc85] at h85
  simp only [ogc86] at h86
  simp only [ogc87] at h87
  simp only [ogc88] at h88
  simp only [ogc89] at h89
  simp only [ogc90] at h90
  simp only [ogc91] at h91
  simp only [ogc92] at h92
  simp only [ogc93] at h93
  simp only [ogc94] at h94
  simp only [ogc95] at h95
  simp only [ogc96] at h96
  simp only [ogc97] at h97
  simp only [ogc98] at h98
  simp only [ogc99] at h99
  simp only [ogc100] at h100
  simp only [ogc101] at h101
  simp only [ogc102] at h102
  simp only [ogc103] at h103
  simp only [ogc104] at h104
  simp only [ogc105] at h105
  obtain ⟨blo5766, bhi5766⟩ := bit_bound _ h5
  obtain ⟨blo5767, bhi5767⟩ := bit_bound _ h6
  obtain ⟨blo5768, bhi5768⟩ := bit_bound _ h7
  obtain ⟨blo5769, bhi5769⟩ := bit_bound _ h8
  obtain ⟨blo5770, bhi5770⟩ := bit_bound _ h9
  obtain ⟨blo5771, bhi5771⟩ := bit_bound _ h10
  obtain ⟨blo5772, bhi5772⟩ := bit_bound _ h11
  obtain ⟨blo5773, bhi5773⟩ := bit_bound _ h12
  obtain ⟨blo5774, bhi5774⟩ := bit_bound _ h13
  obtain ⟨blo5775, bhi5775⟩ := bit_bound _ h14
  obtain ⟨blo5776, bhi5776⟩ := bit_bound _ h15
  obtain ⟨blo5777, bhi5777⟩ := bit_bound _ h16
  obtain ⟨blo5778, bhi5778⟩ := bit_bound _ h17
  obtain ⟨blo5779, bhi5779⟩ := bit_bound _ h18
  obtain ⟨blo5780, bhi5780⟩ := bit_bound _ h19
  obtain ⟨blo5781, bhi5781⟩ := bit_bound _ h20
  obtain ⟨blo5782, bhi5782⟩ := bit_bound _ h21
  obtain ⟨blo5783, bhi5783⟩ := bit_bound _ h22
  obtain ⟨blo5784, bhi5784⟩ := bit_bound _ h23
  obtain ⟨blo5785, bhi5785⟩ := bit_bound _ h24
  obtain ⟨blo5786, bhi5786⟩ := bit_bound _ h25
  obtain ⟨blo5787, bhi5787⟩ := bit_bound _ h26
  obtain ⟨blo5788, bhi5788⟩ := bit_bound _ h27
  obtain ⟨blo5789, bhi5789⟩ := bit_bound _ h28
  obtain ⟨blo5790, bhi5790⟩ := bit_bound _ h29
  obtain ⟨blo5791, bhi5791⟩ := bit_bound _ h30
  obtain ⟨blo5792, bhi5792⟩ := bit_bound _ h31
  obtain ⟨blo5793, bhi5793⟩ := bit_bound _ h34
  obtain ⟨blo5794, bhi5794⟩ := bit_bound _ h36
  obtain ⟨blo5795, bhi5795⟩ := bit_bound _ h37
  obtain ⟨blo5796, bhi5796⟩ := bit_bound _ h38
  obtain ⟨blo5797, bhi5797⟩ := bit_bound _ h39
  obtain ⟨blo5798, bhi5798⟩ := bit_bound _ h40
  obtain ⟨blo5799, bhi5799⟩ := bit_bound _ h41
  obtain ⟨blo5800, bhi5800⟩ := bit_bound _ h42
  obtain ⟨blo5801, bhi5801⟩ := bit_bound _ h43
  obtain ⟨blo5802, bhi5802⟩ := bit_bound _ h44
  obtain ⟨blo5803, bhi5803⟩ := bit_bound _ h45
  obtain ⟨blo5804, bhi5804⟩ := bit_bound _ h46
  obtain ⟨blo5805, bhi5805⟩ := bit_bound _ h47
  obtain ⟨blo5806, bhi5806⟩ := bit_bound _ h48
  obtain ⟨blo5807, bhi5807⟩ := bit_bound _ h49
  obtain ⟨blo5808, bhi5808⟩ := bit_bound _ h50
  obtain ⟨blo5809, bhi5809⟩ := bit_bound _ h51
  obtain ⟨blo5810, bhi5810⟩ := bit_bound _ h52
  obtain ⟨blo5811, bhi5811⟩ := bit_bound _ h53
  obtain ⟨blo5812, bhi5812⟩ := bit_bound _ h54
  obtain ⟨blo5813, bhi5813⟩ := bit_bound _ h55
  obtain ⟨blo5814, bhi5814⟩ := bit_bound _ h56
  obtain ⟨blo5815, bhi5815⟩ := bit_bound _ h57
  obtain ⟨blo5816, bhi5816⟩ := bit_bound _ h58
  obtain ⟨blo5817, bhi5817⟩ := bit_bound _ h59
  obtain ⟨blo5818, bhi5818⟩ := bit_bound _ h60
  obtain ⟨blo5819, bhi5819⟩ := bit_bound _ h61
  obtain ⟨blo5820, bhi5820⟩ := bit_bound _ h62
  obtain ⟨blo5821, bhi5821⟩ := bit_bound _ h63
  obtain ⟨blo5822, bhi5822⟩ := bit_bound _ h64
  obtain ⟨blo5823, bhi5823⟩ := bit_bound _ h65
  obtain ⟨blo5824, bhi5824⟩ := bit_bound _ h66
  obtain ⟨blo5825, bhi5825⟩ := bit_bound _ h67
  obtain ⟨blo5826, bhi5826⟩ := bit_bound _ h68
  obtain ⟨blo5827, bhi5827⟩ := bit_bound _ h69
  obtain ⟨blo5828, bhi5828⟩ := bit_bound _ h70
  obtain ⟨blo5829, bhi5829⟩ := bit_bound _ h71
  obtain ⟨blo5830, bhi5830⟩ := bit_bound _ h72
  obtain ⟨blo5831, bhi5831⟩ := bit_bound _ h73
  obtain ⟨blo5832, bhi5832⟩ := bit_bound _ h74
  obtain ⟨blo5833, bhi5833⟩ := bit_bound _ h75
  obtain ⟨blo5834, bhi5834⟩ := bit_bound _ h76
  obtain ⟨blo5835, bhi5835⟩ := bit_bound _ h77
  obtain ⟨blo5836, bhi5836⟩ := bit_bound _ h78
  obtain ⟨blo5837, bhi5837⟩ := bit_bound _ h79
  obtain ⟨blo5838, bhi5838⟩ := bit_bound _ h80
  obtain ⟨blo5839, bhi5839⟩ := bit_bound _ h81
  obtain ⟨blo5840, bhi5840⟩ := bit_bound _ h82
  obtain ⟨blo5841, bhi5841⟩ := bit_bound _ h83
  obtain ⟨blo5842, bhi5842⟩ := bit_bound _ h84
  obtain ⟨blo5843, bhi5843⟩ := bit_bound _ h85
  obtain ⟨blo5844, bhi5844⟩ := bit_bound _ h86
  obtain ⟨blo5845, bhi5845⟩ := bit_bound _ h87
  obtain ⟨blo5846, bhi5846⟩ := bit_bound _ h88
  obtain ⟨blo5847, bhi5847⟩ := bit_bound _ h89
  obtain ⟨blo5848, bhi5848⟩ := bit_bound _ h90
  obtain ⟨blo5849, bhi5849⟩ := bit_bound _ h91
  obtain ⟨blo5850, bhi5850⟩ := bit_bound _ h92
  obtain ⟨blo5851, bhi5851⟩ := bit_bound _ h93
  obtain ⟨blo5852, bhi5852⟩ := bit_bound _ h94
  obtain ⟨blo5853, bhi5853⟩ := bit_bound _ h95
  obtain ⟨blo5854, bhi5854⟩ := bit_bound _ h96
  obtain ⟨blo5855, bhi5855⟩ := bit_bound _ h97
  obtain ⟨blo5856, bhi5856⟩ := bit_bound _ h98
  obtain ⟨blo5857, bhi5857⟩ := bit_bound _ h99
  obtain ⟨blo5858, bhi5858⟩ := bit_bound _ h100
  obtain ⟨blo5859, bhi5859⟩ := bit_bound _ h101
  obtain ⟨blo5860, bhi5860⟩ := bit_bound _ h102
  obtain ⟨blo5861, bhi5861⟩ := bit_bound _ h103
  obtain ⟨blo5862, bhi5862⟩ := bit_bound _ h104
  obtain ⟨blo5863, bhi5863⟩ := bit_bound _ h105
  simp only [ogc0] at h0
  refine ⟨extracted_emission_amount l n lp np pub_ FIRST LAST TRANS hsel h106 h107, ?_⟩
  rcases (show l c_SECBASE_27 = 0 ∨ l c_SECBASE_27 = 1 by omega) with e | e
  ·
    refine Or.inl ⟨e, ?_⟩
    simp only [ogc1, ogc2, e, Int.sub_zero, Int.one_mul] at h1 h2
    omega
  ·
    refine Or.inr ⟨e, ?_⟩
    simp only [ogc32, ogc33, ogc35, e, Int.one_mul] at h32 h33 h35
    omega

end Specie.Extracted.Emission
