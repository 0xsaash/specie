
import Specie.Gen.ExtractedFeeCeilFull
import Specie.Machines.LiftCore
import Specie.Gen.AirColumnSymbols

/-!
The fee ceiling, proved without any range fact on the FEE+SEC sum limbs.
The ceiling bounds realized fee plus security fee by the maximum fee, using a one-bit borrow
over the sum limbs FSUM_LO / FSUM_HI. The AIR also has two gates that look like a canonicity
check on the sum, but their 32 bit cells carry no booleanity gate, so those gates assert
nothing and the generated lift cannot cover the three gates that contain the FSUM limbs.
Subtracting each sum gate from its borrow gate cancels FSUM; every remaining term is a 16-bit
limb or a boolean, so the mod-p equality lifts to the integers. Adding 2^16 times the high
relation to the low one cancels the carries and gives fee_max - (fee + sec) = d_lo + 2^16*d_hi >= 0.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
-- Deciding bit-column membership recurses to the column's position in a long list;
-- the default depth is too small for the columns near its end.
set_option maxRecDepth 16000

namespace Specie.Machines.FeeCeilingSumLift

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LiftCore
variable {t : Trace}

/-- A value that is 0 or 1 lies between 0 and 1. -/
theorem bounds01 {x : Int} (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ 1 := by rcases h with rfl | rfl <;> omega

/-- The low 16-bit limb of the fee-ceiling difference, read from its bit cells. -/
def dLo (l : Row) : Int := l c_FDB + 2 * l c_FDB_1 + 4 * l c_FDB_2 + 8 * l c_FDB_3 + 16 * l c_FDB_4 + 32 * l c_FDB_5 + 64 * l c_FDB_6 + 128 * l c_FDB_7 + 256 * l c_FDB_8 + 512 * l c_FDB_9 + 1024 * l c_FDB_10 + 2048 * l c_FDB_11 + 4096 * l c_FDB_12 + 8192 * l c_FDB_13 + 16384 * l c_FDB_14 + 32768 * l c_FDB_15
/-- The high 16-bit limb of the fee-ceiling difference, read from its bit cells. -/
def dHi (l : Row) : Int := l c_FDB_16 + 2 * l c_FDB_17 + 4 * l c_FDB_18 + 8 * l c_FDB_19 + 16 * l c_FDB_20 + 32 * l c_FDB_21 + 64 * l c_FDB_22 + 128 * l c_FDB_23 + 256 * l c_FDB_24 + 512 * l c_FDB_25 + 1024 * l c_FDB_26 + 2048 * l c_FDB_27 + 4096 * l c_FDB_28 + 8192 * l c_FDB_29 + 16384 * l c_FDB_30 + 32768 * l c_FDB_31

/-- The five gates the fee ceiling consumes, taken mod p. -/
def ceilGates : List Gate := [Specie.Extracted.FeeCeilFull.ogc13, Specie.Extracted.FeeCeilFull.ogc9, Specie.Extracted.FeeCeilFull.ogc14, Specie.Extracted.FeeCeilFull.oid_fsum_lo, Specie.Extracted.FeeCeilFull.oid_fsum_hi]

/-- The three ceiling gates the generated lift cannot reach, split out of the modular premises. -/
def unliftedGates : List Gate := [Specie.Extracted.FeeCeilFull.ogc13, Specie.Extracted.FeeCeilFull.ogc9, Specie.Extracted.FeeCeilFull.oid_fsum_lo]

/-- A gate satisfied over the integers is satisfied mod p. -/
theorem satModP_of_sat {g : Gate} (h : Sat t g) : SatModP t g := fun r hr => by rw [h r hr]; rfl

/-- On a tx-end row, realized fee plus security fee is at most the maximum fee. -/
theorem fee_ceiling_covers_sec
    (C : Canon t) (B : Bools t) (D : DRanges t)
    (hbl : SatModP t Specie.Extracted.FeeCeilFull.ogc13) (hbh : SatModP t Specie.Extracted.FeeCeilFull.ogc9)
    (hsl : SatModP t Specie.Extracted.FeeCeilFull.oid_fsum_lo) (hsh : SatModP t Specie.Extracted.FeeCeilFull.oid_fsum_hi)
    (hcb : SatModP t Specie.Extracted.FeeCeilFull.ogc14)
    (r : Nat) (hr : r < t.T) (hend : t.main r c_STXEW = 1) :
    (t.main r c_FEE_LO + 65536 * t.main r c_FEE_HI) + (t.main r c_SEC_LO + 65536 * t.main r c_SEC_HI)
      ≤ t.main r c_FMAX + 65536 * t.main r c_FMAX_1 := by
  have gbl := hbl r hr; have gbh := hbh r hr
  have gsl := hsl r hr; have gsh := hsh r hr; have gcb := hcb r hr
  simp only [Specie.Extracted.FeeCeilFull.ogc13, Specie.Extracted.FeeCeilFull.ogc9, Specie.Extracted.FeeCeilFull.oid_fsum_lo, Specie.Extracted.FeeCeilFull.oid_fsum_hi, Specie.Extracted.FeeCeilFull.ogc14, hend, one_mul] at gbl gbh gsl gsh gcb
  have hb59 := bounds01 (B.b 4059 (by decide) r hr)
  have hcb0 : t.main r c_FCB2 = 0 := by omega
  have rf0 := D.gr 2658 2963 0 65535 (by simp [gatedRangeTable]) r hr (by omega)
  have rf1 := D.gr 2659 2963 0 65535 (by simp [gatedRangeTable]) r hr (by omega)
  have rs0 := D.gr 5864 2963 0 65535 (by simp [gatedRangeTable]) r hr (by omega)
  have rs1 := D.gr 5865 2963 0 65535 (by simp [gatedRangeTable]) r hr (by omega)
  have ra0 := D.gr 3960 2963 0 65535 (by simp [gatedRangeTable]) r hr (by omega)
  have ra1 := D.gr 3961 2963 0 65535 (by simp [gatedRangeTable]) r hr (by omega)
  have hb58 := bounds01 (B.b 4058 (by decide) r hr)
  have hb45 := bounds01 (B.b 5945 (by decide) r hr)
  have hd4026 := bounds01 (B.b 4026 (by decide) r hr)
  have hd4027 := bounds01 (B.b 4027 (by decide) r hr)
  have hd4028 := bounds01 (B.b 4028 (by decide) r hr)
  have hd4029 := bounds01 (B.b 4029 (by decide) r hr)
  have hd4030 := bounds01 (B.b 4030 (by decide) r hr)
  have hd4031 := bounds01 (B.b 4031 (by decide) r hr)
  have hd4032 := bounds01 (B.b 4032 (by decide) r hr)
  have hd4033 := bounds01 (B.b 4033 (by decide) r hr)
  have hd4034 := bounds01 (B.b 4034 (by decide) r hr)
  have hd4035 := bounds01 (B.b 4035 (by decide) r hr)
  have hd4036 := bounds01 (B.b 4036 (by decide) r hr)
  have hd4037 := bounds01 (B.b 4037 (by decide) r hr)
  have hd4038 := bounds01 (B.b 4038 (by decide) r hr)
  have hd4039 := bounds01 (B.b 4039 (by decide) r hr)
  have hd4040 := bounds01 (B.b 4040 (by decide) r hr)
  have hd4041 := bounds01 (B.b 4041 (by decide) r hr)
  have hd4042 := bounds01 (B.b 4042 (by decide) r hr)
  have hd4043 := bounds01 (B.b 4043 (by decide) r hr)
  have hd4044 := bounds01 (B.b 4044 (by decide) r hr)
  have hd4045 := bounds01 (B.b 4045 (by decide) r hr)
  have hd4046 := bounds01 (B.b 4046 (by decide) r hr)
  have hd4047 := bounds01 (B.b 4047 (by decide) r hr)
  have hd4048 := bounds01 (B.b 4048 (by decide) r hr)
  have hd4049 := bounds01 (B.b 4049 (by decide) r hr)
  have hd4050 := bounds01 (B.b 4050 (by decide) r hr)
  have hd4051 := bounds01 (B.b 4051 (by decide) r hr)
  have hd4052 := bounds01 (B.b 4052 (by decide) r hr)
  have hd4053 := bounds01 (B.b 4053 (by decide) r hr)
  have hd4054 := bounds01 (B.b 4054 (by decide) r hr)
  have hd4055 := bounds01 (B.b 4055 (by decide) r hr)
  have hd4056 := bounds01 (B.b 4056 (by decide) r hr)
  have hd4057 := bounds01 (B.b 4057 (by decide) r hr)
  have keyLo : t.main r c_FMAX - t.main r c_FEE_LO - t.main r c_SEC_LO - dLo (t.main r)
                 + 65536 * (t.main r c_FCB1 + t.main r c_FSUMC) = 0 := by
    have hlift := bounded_liftable (t.main r c_FMAX - t.main r c_FEE_LO - t.main r c_SEC_LO - dLo (t.main r)
                    + 65536 * (t.main r c_FCB1 + t.main r c_FSUMC)) (by simp only [dLo]; omega)
    exact hlift (by simp only [dLo] at *; omega)
  have keyHi : t.main r c_FMAX_1 - t.main r c_FEE_HI - t.main r c_SEC_HI - dHi (t.main r)
                 - (t.main r c_FCB1 + t.main r c_FSUMC) = 0 := by
    have hlift := bounded_liftable (t.main r c_FMAX_1 - t.main r c_FEE_HI - t.main r c_SEC_HI - dHi (t.main r)
                    - (t.main r c_FCB1 + t.main r c_FSUMC)) (by simp only [dHi]; omega)
    exact hlift (by simp only [dHi] at *; omega)
  have hdlo : 0 ≤ dLo (t.main r) := by simp only [dLo]; omega
  have hdhi : 0 ≤ dHi (t.main r) := by simp only [dHi]; omega
  linarith [keyLo, keyHi, hdlo, hdhi]

end Specie.Machines.FeeCeilingSumLift
