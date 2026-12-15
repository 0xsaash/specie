-- Generator for formal/Specie/Machines/WitnessOf.lean: the free assignment the builder reads,
-- computed end to end.
-- `frOf w wired` composes two halves:
--   * a perm block's 215 columns come from `Specie.Machines.PermComplete.cellsOf` of that row's
--     wired input (`Specie.Machines.WitnessPerm.frOfPerm`), deriving all 228 output columns read;
--   * the block's own 135 witness columns come from the named `Wit` record
--     (`Specie.Machines.WitnessInput.frOfWit`).
-- Together these are all 363 columns the builder reads and does not define.
-- The composition is sound only because the 135 witness columns are disjoint from the 215-column
-- ranges of all 19 perm blocks: `frOfPerm` overrides a whole block, so a witness column inside one
-- would be silently lost. The generator checks this and refuses to emit otherwise.
-- The `Wit` fields are still whatever a prover supplies; decoding a block into a `Wit` is separate.
import Specie.Machines.WitnessPerm
import Specie.Machines.WitnessInput

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Specie.Machines.WitnessOf

open Specie.Machines.WitnessPerm Specie.Machines.WitnessInput Specie.Machines.PermWiring

/-- **THE FREE ASSIGNMENT, COMPUTED.** 328 perm-output columns from `PermComplete`, 225 witness
    columns from the named record. Every column the builder reads. -/
def frOf (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) :
    Nat → Specie.Machines.ColBuilder.Row :=
  frOfPerm wired (frOfWit w)

/-- it carries every perm block -- the whole point of the perm half. -/
theorem frOf_carries (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) :
    ∀ off ∈ permBases, PermCarried (frOf w wired) off (wired off) :=
  carried_all wired (frOfWit w)

/-- and the 31 carried blocks are canonical, with nothing assumed. -/
theorem frOf_canonical (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) :
    ∀ off ∈ permBases, ∀ r d, d < 215 →
      0 ≤ frOf w wired r (off + d) ∧ frOf w wired r (off + d) < 2130706433 :=
  carrier_canonical wired (frOfWit w)

/-- one lemma per witness column: `frOf` agrees with the record there, the perm half having
    passed it over. -/
theorem at_0 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 0 = w.INO r 0 := rfl

theorem at_1 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1 = w.INO r 1 := rfl

theorem at_502 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 502 = w.SIB r 0 := rfl

theorem at_503 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 503 = w.SIB r 1 := rfl

theorem at_504 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 504 = w.SIB r 2 := rfl

theorem at_505 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 505 = w.SIB r 3 := rfl

theorem at_506 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 506 = w.SIB r 4 := rfl

theorem at_507 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 507 = w.SIB r 5 := rfl

theorem at_508 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 508 = w.SIB r 6 := rfl

theorem at_509 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 509 = w.SIB r 7 := rfl

theorem at_510 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 510 = w.SIB r 8 := rfl

theorem at_511 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 511 = w.SIB r 9 := rfl

theorem at_512 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 512 = w.SIB r 10 := rfl

theorem at_513 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 513 = w.SIB r 11 := rfl

theorem at_514 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 514 = w.BIT r := rfl

theorem at_1042 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1042 = w.RPSIB r 0 := rfl

theorem at_1043 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1043 = w.RPSIB r 1 := rfl

theorem at_1044 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1044 = w.RPSIB r 2 := rfl

theorem at_1045 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1045 = w.RPSIB r 3 := rfl

theorem at_1046 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1046 = w.RPSIB r 4 := rfl

theorem at_1047 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1047 = w.RPSIB r 5 := rfl

theorem at_1048 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1048 = w.RPSIB r 6 := rfl

theorem at_1049 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1049 = w.RPSIB r 7 := rfl

theorem at_1050 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1050 = w.RPSIB r 8 := rfl

theorem at_1051 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1051 = w.RPSIB r 9 := rfl

theorem at_1052 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1052 = w.RPSIB r 10 := rfl

theorem at_1053 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1053 = w.RPSIB r 11 := rfl

theorem at_1520 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1520 = w.MSG r 0 := rfl

theorem at_1521 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1521 = w.MSG r 1 := rfl

theorem at_1522 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1522 = w.MSG r 2 := rfl

theorem at_1523 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1523 = w.MSG r 3 := rfl

theorem at_1524 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1524 = w.MSG r 4 := rfl

theorem at_1525 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1525 = w.MSG r 5 := rfl

theorem at_1526 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1526 = w.MSG r 6 := rfl

theorem at_1527 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1527 = w.MSG r 7 := rfl

theorem at_1528 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1528 = w.MSG r 8 := rfl

theorem at_1529 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1529 = w.MSG r 9 := rfl

theorem at_1530 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1530 = w.MSG r 10 := rfl

theorem at_1531 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 1531 = w.MSG r 11 := rfl

theorem at_2216 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2216 = w.NF r 0 := rfl

theorem at_2217 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2217 = w.NF r 1 := rfl

theorem at_2218 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2218 = w.NF r 2 := rfl

theorem at_2219 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2219 = w.NF r 3 := rfl

theorem at_2220 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2220 = w.NF r 4 := rfl

theorem at_2221 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2221 = w.NF r 5 := rfl

theorem at_2222 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2222 = w.NF r 6 := rfl

theorem at_2223 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2223 = w.NF r 7 := rfl

theorem at_2224 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2224 = w.NF r 8 := rfl

theorem at_2225 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2225 = w.NF r 9 := rfl

theorem at_2226 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2226 = w.NF r 10 := rfl

theorem at_2227 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2227 = w.NF r 11 := rfl

theorem at_2953 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2953 = w.ISACT r := rfl

theorem at_2954 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2954 = w.DEL r := rfl

theorem at_2955 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2955 = w.INS r := rfl

theorem at_2963 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2963 = w.STXEW r := rfl

theorem at_2966 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2966 = w.HASNEXT r := rfl

theorem at_2969 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2969 = w.MAT r := rfl

theorem at_2971 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2971 = w.W0F r 0 := rfl

theorem at_2972 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2972 = w.W0F r 1 := rfl

theorem at_2973 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2973 = w.W0F r 2 := rfl

theorem at_2974 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2974 = w.W0F r 3 := rfl

theorem at_2975 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2975 = w.W0F r 4 := rfl

theorem at_2976 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 2976 = w.W0F r 5 := rfl

theorem at_3458 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 3458 = w.SLO_SEG r := rfl

theorem at_4374 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 4374 = w.SLOCKW r := rfl

theorem at_4375 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 4375 = w.SRELW r := rfl

theorem at_4376 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 4376 = w.SREGW r := rfl

theorem at_4378 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 4378 = w.SLKTX r := rfl

theorem at_4380 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 4380 = w.SRGTX r := rfl

theorem at_4608 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 4608 = w.SCB2 r := rfl

theorem at_5092 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5092 = w.BFN_PL r 0 := rfl

theorem at_5093 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5093 = w.BFN_PL r 1 := rfl

theorem at_5094 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5094 = w.BFN_PL r 2 := rfl

theorem at_5095 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5095 = w.BFN_PL r 3 := rfl

theorem at_5096 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5096 = w.BFN_PL r 4 := rfl

theorem at_5097 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5097 = w.BFN_PL r 5 := rfl

theorem at_5098 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5098 = w.BFN_PL r 6 := rfl

theorem at_5099 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5099 = w.BFN_PL r 7 := rfl

theorem at_5100 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5100 = w.BFN_PL r 8 := rfl

theorem at_5101 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5101 = w.BFN_PL r 9 := rfl

theorem at_5102 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5102 = w.BFN_PL r 10 := rfl

theorem at_5103 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5103 = w.BFN_PL r 11 := rfl

theorem at_5104 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5104 = w.BFN_PL r 12 := rfl

theorem at_5105 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5105 = w.BFN_PL r 13 := rfl

theorem at_5106 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5106 = w.BFN_PL r 14 := rfl

theorem at_5107 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5107 = w.BFN_PL r 15 := rfl

theorem at_5108 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5108 = w.BFN_PL r 16 := rfl

theorem at_5109 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5109 = w.BFN_PL r 17 := rfl

theorem at_5110 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5110 = w.BFN_PL r 18 := rfl

theorem at_5111 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5111 = w.BFN_PL r 19 := rfl

theorem at_5112 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5112 = w.BFN_PL r 20 := rfl

theorem at_5113 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5113 = w.BFN_PL r 21 := rfl

theorem at_5114 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5114 = w.BFN_PL r 22 := rfl

theorem at_5115 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5115 = w.BFN_PL r 23 := rfl

theorem at_5116 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5116 = w.BFN_PL r 24 := rfl

theorem at_5117 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5117 = w.BFN_PL r 25 := rfl

theorem at_5118 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5118 = w.BFN_PL r 26 := rfl

theorem at_5119 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5119 = w.BFN_PL r 27 := rfl

theorem at_5120 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5120 = w.BFN_PL r 28 := rfl

theorem at_5121 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5121 = w.BFN_LD r 0 := rfl

theorem at_5122 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5122 = w.BFN_LD r 1 := rfl

theorem at_5123 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5123 = w.BFN_LD r 2 := rfl

theorem at_5124 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5124 = w.BFN_LD r 3 := rfl

theorem at_5125 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5125 = w.BFN_LD r 4 := rfl

theorem at_5126 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5126 = w.BFN_LD r 5 := rfl

theorem at_5127 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5127 = w.BFN_LD r 6 := rfl

theorem at_5128 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5128 = w.BFN_LD r 7 := rfl

theorem at_5129 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5129 = w.BFN_LD r 8 := rfl

theorem at_5130 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5130 = w.BFN_LD r 9 := rfl

theorem at_5131 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5131 = w.BFN_LD r 10 := rfl

theorem at_5132 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5132 = w.BFN_LD r 11 := rfl

theorem at_5133 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5133 = w.BFN_LD r 12 := rfl

theorem at_5134 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5134 = w.BFN_LD r 13 := rfl

theorem at_5389 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5389 = w.IDXLO_W r := rfl

theorem at_5390 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5390 = w.IDXHI_W r := rfl

theorem at_5391 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5391 = w.IDXLO r := rfl

theorem at_5392 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5392 = w.IDXHI r := rfl

theorem at_5421 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5421 = w.MWINV r := rfl

theorem at_5422 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5422 = w.HOSTW r := rfl

theorem at_5425 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5425 = w.FD_SEL r 0 := rfl

theorem at_5426 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5426 = w.FD_SEL r 1 := rfl

theorem at_5427 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 5427 = w.FD_SEL r 2 := rfl

theorem at_6062 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6062 = w.RELG_BITS r 0 := rfl

theorem at_6063 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6063 = w.RELG_BITS r 1 := rfl

theorem at_6064 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6064 = w.RELG_BITS r 2 := rfl

theorem at_6065 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6065 = w.RELG_BITS r 3 := rfl

theorem at_6066 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6066 = w.RELG_BITS r 4 := rfl

theorem at_6067 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6067 = w.RELG_BITS r 5 := rfl

theorem at_6068 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6068 = w.RELG_BITS r 6 := rfl

theorem at_6069 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6069 = w.RELG_BITS r 7 := rfl

theorem at_6070 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6070 = w.RELG_BITS r 8 := rfl

theorem at_6071 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6071 = w.RELG_BITS r 9 := rfl

theorem at_6072 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6072 = w.RELG_BITS r 10 := rfl

theorem at_6073 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6073 = w.RELG_BITS r 11 := rfl

theorem at_6074 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6074 = w.RELG_BITS r 12 := rfl

theorem at_6075 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6075 = w.RELG_BITS r 13 := rfl

theorem at_6076 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6076 = w.RELG_BITS r 14 := rfl

theorem at_6077 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6077 = w.RELG_BITS r 15 := rfl

theorem at_6078 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6078 = w.RELG_BITS r 16 := rfl

theorem at_6079 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6079 = w.RELG_BITS r 17 := rfl

theorem at_6080 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6080 = w.RELG_BITS r 18 := rfl

theorem at_6081 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6081 = w.RELG_BITS r 19 := rfl

theorem at_6082 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6082 = w.RELG_BITS r 20 := rfl

theorem at_6083 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6083 = w.RELG_BITS r 21 := rfl

theorem at_6084 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6084 = w.RELG_BITS r 22 := rfl

theorem at_6085 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6085 = w.RELG_BITS r 23 := rfl

theorem at_6086 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6086 = w.RELG_BITS r 24 := rfl

theorem at_6087 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6087 = w.RELG_BITS r 25 := rfl

theorem at_6088 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6088 = w.RELG_BITS r 26 := rfl

theorem at_6089 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6089 = w.RELG_BITS r 27 := rfl

theorem at_6090 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6090 = w.RELG_BITS r 28 := rfl

theorem at_6091 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6091 = w.RELG_BITS r 29 := rfl

theorem at_6092 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6092 = w.RELG_BITS r 30 := rfl

theorem at_6093 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6093 = w.RELG_BITS r 31 := rfl

theorem at_6127 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6127 = w.RELFB r 0 := rfl

theorem at_6128 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6128 = w.RELFB r 1 := rfl

theorem at_6129 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6129 = w.RELFB r 2 := rfl

theorem at_6130 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6130 = w.RELFB r 3 := rfl

theorem at_6131 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6131 = w.RELFB r 4 := rfl

theorem at_6132 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6132 = w.RELFB r 5 := rfl

theorem at_6133 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6133 = w.RELFB r 6 := rfl

theorem at_6134 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6134 = w.RELFB r 7 := rfl

theorem at_6135 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6135 = w.RELFB r 8 := rfl

theorem at_6136 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6136 = w.RELFB r 9 := rfl

theorem at_6137 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6137 = w.RELFB r 10 := rfl

theorem at_6138 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6138 = w.RELFB r 11 := rfl

theorem at_6139 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6139 = w.RELFB r 12 := rfl

theorem at_6140 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6140 = w.RELFB r 13 := rfl

theorem at_6141 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6141 = w.RELFB r 14 := rfl

theorem at_6142 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6142 = w.RELFB r 15 := rfl

theorem at_6143 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6143 = w.RELFB r 16 := rfl

theorem at_6144 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6144 = w.RELFB r 17 := rfl

theorem at_6145 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6145 = w.RELFB r 18 := rfl

theorem at_6146 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6146 = w.RELFB r 19 := rfl

theorem at_6147 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6147 = w.RELFB r 20 := rfl

theorem at_6148 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6148 = w.RELFB r 21 := rfl

theorem at_6149 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6149 = w.RELFB r 22 := rfl

theorem at_6150 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6150 = w.RELFB r 23 := rfl

theorem at_6151 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6151 = w.RELFB r 24 := rfl

theorem at_6152 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6152 = w.RELFB r 25 := rfl

theorem at_6153 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6153 = w.RELFB r 26 := rfl

theorem at_6154 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6154 = w.RELFB r 27 := rfl

theorem at_6155 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6155 = w.RELFB r 28 := rfl

theorem at_6156 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6156 = w.RELFB r 29 := rfl

theorem at_6157 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6157 = w.RELFB r 30 := rfl

theorem at_6158 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6158 = w.RELFB r 31 := rfl

theorem at_6203 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6203 = w.MB_A0 r 0 := rfl

theorem at_6204 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6204 = w.MB_A0 r 1 := rfl

theorem at_6205 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6205 = w.MB_A0 r 2 := rfl

theorem at_6206 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6206 = w.MB_A0 r 3 := rfl

theorem at_6207 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6207 = w.MB_A0 r 4 := rfl

theorem at_6208 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6208 = w.MB_A0 r 5 := rfl

theorem at_6209 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6209 = w.MB_A0 r 6 := rfl

theorem at_6210 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6210 = w.MB_A0 r 7 := rfl

theorem at_6211 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6211 = w.MB_A0 r 8 := rfl

theorem at_6212 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6212 = w.MB_A0 r 9 := rfl

theorem at_6213 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6213 = w.MB_A0 r 10 := rfl

theorem at_6214 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6214 = w.MB_A0 r 11 := rfl

theorem at_6860 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6860 = w.MB_D0 r := rfl

theorem at_6861 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6861 = w.MB_D1 r := rfl

theorem at_6886 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6886 = w.MB_KPW r 0 := rfl

theorem at_6887 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6887 = w.MB_KPW r 1 := rfl

theorem at_6888 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6888 = w.MB_KPW r 2 := rfl

theorem at_6889 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6889 = w.MB_KPW r 3 := rfl

theorem at_6890 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 6890 = w.MB_KPW r 4 := rfl

theorem at_8005 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8005 = w.MB_IS_REAL r := rfl

theorem at_8018 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8018 = w.XM_SIB r 0 := rfl

theorem at_8019 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8019 = w.XM_SIB r 1 := rfl

theorem at_8020 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8020 = w.XM_SIB r 2 := rfl

theorem at_8021 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8021 = w.XM_SIB r 3 := rfl

theorem at_8022 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8022 = w.XM_SIB r 4 := rfl

theorem at_8023 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8023 = w.XM_SIB r 5 := rfl

theorem at_8024 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8024 = w.XM_SIB r 6 := rfl

theorem at_8025 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8025 = w.XM_SIB r 7 := rfl

theorem at_8026 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8026 = w.XM_SIB r 8 := rfl

theorem at_8027 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8027 = w.XM_SIB r 9 := rfl

theorem at_8028 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8028 = w.XM_SIB r 10 := rfl

theorem at_8029 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8029 = w.XM_SIB r 11 := rfl

theorem at_8030 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8030 = w.XM_BIT r := rfl

theorem at_8031 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8031 = w.XM_GIDX r := rfl

theorem at_8032 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8032 = w.XM_PIDX r := rfl

theorem at_8033 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8033 = w.XM_KPX r 0 := rfl

theorem at_8034 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8034 = w.XM_KPX r 1 := rfl

theorem at_8035 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8035 = w.XM_KPX r 2 := rfl

theorem at_8036 (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf w wired r 8036 = w.XM_KPX r 3 := rfl

end Specie.Machines.WitnessOf
