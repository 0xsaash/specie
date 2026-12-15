import Specie.Gen.ExtractedExpiry
import Specie.Gen.AirColumnSymbols

/-!
Proves the transaction-expiry check from the gates extracted from the block AIR (def:txexpiry).
The generated module Specie.Gen.ExtractedExpiry is produced from `BlockAir::eval`. Its gates are
the two-limb borrow compare the circuit emits for `expiry >= H`, where H is the block height
given as public inputs 118 and 119. The difference is range-checked as two 16-bit limbs
(`dExpLo`, `dExpHi`) with borrow bits ECB1 and ECB2. The guard is the tx-start flag SDIGRST.
The theorems show that, on a tx-start row, the gates force ECB2 = 0 and the lo and hi borrow
identities. Together these say that the expiry height is at least H.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.Expiry

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- The low 16-bit range limb of `expiry - H`, summed from its bit columns. -/
def dExpLo (l : Row) : Int :=
  l c_EDB + 2 * l c_EDB_1 + 4 * l c_EDB_2 + 8 * l c_EDB_3 + 16 * l c_EDB_4 + 32 * l c_EDB_5 + 64 * l c_EDB_6 + 128 * l c_EDB_7
    + 256 * l c_EDB_8 + 512 * l c_EDB_9 + 1024 * l c_EDB_10 + 2048 * l c_EDB_11 + 4096 * l c_EDB_12 + 8192 * l c_EDB_13
    + 16384 * l c_EDB_14 + 32768 * l c_EDB_15

/-- The high 16-bit range limb of `expiry - H`, summed from its bit columns. -/
def dExpHi (l : Row) : Int :=
  l c_EDB_16 + 2 * l c_EDB_17 + 4 * l c_EDB_18 + 8 * l c_EDB_19 + 16 * l c_EDB_20 + 32 * l c_EDB_21 + 64 * l c_EDB_22 + 128 * l c_EDB_23
    + 256 * l c_EDB_24 + 512 * l c_EDB_25 + 1024 * l c_EDB_26 + 2048 * l c_EDB_27 + 4096 * l c_EDB_28 + 8192 * l c_EDB_29
    + 16384 * l c_EDB_30 + 32768 * l c_EDB_31

-- spec: def:txexpiry
/-- On a tx-start row the extracted gate forces the final borrow ECB2 to 0, so expiry >= H. -/
theorem extracted_expiry_ecb2_zero
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hgrst : l c_SDIGRST = 1)
    (h : ogc2 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_ECB2 = 0 := by
  unfold ogc2 at h
  rw [hgrst] at h
  omega

/-- On a tx-start row the lo compare gate forces exp_lo - H_lo = d_lo - ECB1 * 2^16. -/
theorem extracted_expiry_lo
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hgrst : l c_SDIGRST = 1)
    (h : ogc1 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_W0F_4 - pub_ 118 = dExpLo l - l c_ECB1 * 65536 := by
  unfold ogc1 dExpLo at *
  rw [hgrst] at h
  omega

/-- On a tx-start row the hi compare gate forces exp_hi - H_hi - ECB1 = d_hi - ECB2 * 2^16. -/
theorem extracted_expiry_hi
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hgrst : l c_SDIGRST = 1)
    (h : ogc0 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_W0F_5 - pub_ 119 - l c_ECB1 = dExpHi l - l c_ECB2 * 65536 := by
  unfold ogc0 dExpHi at *
  rw [hgrst] at h
  omega

end Specie.Extracted.Expiry
