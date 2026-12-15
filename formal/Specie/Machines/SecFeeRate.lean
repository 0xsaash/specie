import Specie.Gen.AirColumnSymbols

/-!
The security-fee rate the block AIR applies at a given height, as a column expression.
One-hot era-slot columns, the same 28 slots as the height-era decomposition, are weighted by the
rate in force in each slot. The expression is transcribed from the extracted gate; the theorem
`rate_eq_bpsAt` in `SecFee.lean` ties it to the protocol rate table, so any divergence between
the two is a failing proof.
-/

namespace Specie.Machines.SecFee

open Specie.AirCol

/-- The security-fee rate the AIR's fee gates weight, as a sum over the 28 era-slot columns. -/
def rateOf (fin : Nat → Int) : Int :=
  fin c_SECBASE * 4 + fin c_SECBASE_1 * 4 + fin c_SECBASE_2 * 4 + fin c_SECBASE_3 * 4 + fin c_SECBASE_4 * 4 + fin c_SECBASE_5 * 4 + fin c_SECBASE_6 * 4
  + fin c_SECBASE_7 * 12 + fin c_SECBASE_8 * 16 + fin c_SECBASE_9 * 18 + fin c_SECBASE_10 * 19 + fin c_SECBASE_11 * 20 + fin c_SECBASE_12 * 20
  + fin c_SECBASE_13 * 20 + fin c_SECBASE_14 * 20 + fin c_SECBASE_15 * 20 + fin c_SECBASE_16 * 20 + fin c_SECBASE_17 * 20 + fin c_SECBASE_18 * 20
  + fin c_SECBASE_19 * 20 + fin c_SECBASE_20 * 20 + fin c_SECBASE_21 * 20 + fin c_SECBASE_22 * 20 + fin c_SECBASE_23 * 20 + fin c_SECBASE_24 * 20
  + fin c_SECBASE_25 * 20 + fin c_SECBASE_26 * 20 + fin c_SECBASE_27 * 20

end Specie.Machines.SecFee
