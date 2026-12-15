-- Generator for formal/Specie/Machines/WitnessCond.lean: the construction's conditions over the
-- named witness record.
-- With `fr := Specie.Machines.WitnessOf.frOf w wired`, the conditions `completeness_of_free` carries
-- become facts about 33 named blocks, and most hold by construction because `frOf` returns 0 at every
-- column the builder does not read, and 0 is 0/1.
-- All 65 columns of `freeBitCols` are read, so each becomes one named condition. Of the 249 `bitCols`
-- only 12 are read; the other 237 hold by construction. None of the three booleanity sets touches a
-- perm block, since inside one `frOf` is a Poseidon2 cell that need not be 0/1.
-- Only conditions that are direct facts about `fr` are reduced; `hb`, stated over `col c fr pp pub r`,
-- needs the builder's 495-leaf dispatch and is left as is.
import Specie.Machines.WitnessOf
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Specie.Machines.WitnessCond

open Specie.Machines.WitnessInput Specie.Machines.WitnessOf

/-- the 127 named values the AIR's booleanity gates constrain -/
structure Bits (w : Wit) : Prop where
  b514 : ∀ r, w.BIT r = 0 ∨ w.BIT r = 1
  b2953 : ∀ r, w.ISACT r = 0 ∨ w.ISACT r = 1
  b2954 : ∀ r, w.DEL r = 0 ∨ w.DEL r = 1
  b2955 : ∀ r, w.INS r = 0 ∨ w.INS r = 1
  b2969 : ∀ r, w.MAT r = 0 ∨ w.MAT r = 1
  b3458 : ∀ r, w.SLO_SEG r = 0 ∨ w.SLO_SEG r = 1
  b4374 : ∀ r, w.SLOCKW r = 0 ∨ w.SLOCKW r = 1
  b4375 : ∀ r, w.SRELW r = 0 ∨ w.SRELW r = 1
  b4376 : ∀ r, w.SREGW r = 0 ∨ w.SREGW r = 1
  b4378 : ∀ r, w.SLKTX r = 0 ∨ w.SLKTX r = 1
  b4380 : ∀ r, w.SRGTX r = 0 ∨ w.SRGTX r = 1
  b4608 : ∀ r, w.SCB2 r = 0 ∨ w.SCB2 r = 1
  b5092 : ∀ r, w.BFN_PL r 0 = 0 ∨ w.BFN_PL r 0 = 1
  b5093 : ∀ r, w.BFN_PL r 1 = 0 ∨ w.BFN_PL r 1 = 1
  b5094 : ∀ r, w.BFN_PL r 2 = 0 ∨ w.BFN_PL r 2 = 1
  b5095 : ∀ r, w.BFN_PL r 3 = 0 ∨ w.BFN_PL r 3 = 1
  b5096 : ∀ r, w.BFN_PL r 4 = 0 ∨ w.BFN_PL r 4 = 1
  b5097 : ∀ r, w.BFN_PL r 5 = 0 ∨ w.BFN_PL r 5 = 1
  b5098 : ∀ r, w.BFN_PL r 6 = 0 ∨ w.BFN_PL r 6 = 1
  b5099 : ∀ r, w.BFN_PL r 7 = 0 ∨ w.BFN_PL r 7 = 1
  b5100 : ∀ r, w.BFN_PL r 8 = 0 ∨ w.BFN_PL r 8 = 1
  b5101 : ∀ r, w.BFN_PL r 9 = 0 ∨ w.BFN_PL r 9 = 1
  b5102 : ∀ r, w.BFN_PL r 10 = 0 ∨ w.BFN_PL r 10 = 1
  b5103 : ∀ r, w.BFN_PL r 11 = 0 ∨ w.BFN_PL r 11 = 1
  b5104 : ∀ r, w.BFN_PL r 12 = 0 ∨ w.BFN_PL r 12 = 1
  b5105 : ∀ r, w.BFN_PL r 13 = 0 ∨ w.BFN_PL r 13 = 1
  b5106 : ∀ r, w.BFN_PL r 14 = 0 ∨ w.BFN_PL r 14 = 1
  b5107 : ∀ r, w.BFN_PL r 15 = 0 ∨ w.BFN_PL r 15 = 1
  b5108 : ∀ r, w.BFN_PL r 16 = 0 ∨ w.BFN_PL r 16 = 1
  b5109 : ∀ r, w.BFN_PL r 17 = 0 ∨ w.BFN_PL r 17 = 1
  b5110 : ∀ r, w.BFN_PL r 18 = 0 ∨ w.BFN_PL r 18 = 1
  b5111 : ∀ r, w.BFN_PL r 19 = 0 ∨ w.BFN_PL r 19 = 1
  b5112 : ∀ r, w.BFN_PL r 20 = 0 ∨ w.BFN_PL r 20 = 1
  b5113 : ∀ r, w.BFN_PL r 21 = 0 ∨ w.BFN_PL r 21 = 1
  b5114 : ∀ r, w.BFN_PL r 22 = 0 ∨ w.BFN_PL r 22 = 1
  b5115 : ∀ r, w.BFN_PL r 23 = 0 ∨ w.BFN_PL r 23 = 1
  b5116 : ∀ r, w.BFN_PL r 24 = 0 ∨ w.BFN_PL r 24 = 1
  b5117 : ∀ r, w.BFN_PL r 25 = 0 ∨ w.BFN_PL r 25 = 1
  b5118 : ∀ r, w.BFN_PL r 26 = 0 ∨ w.BFN_PL r 26 = 1
  b5119 : ∀ r, w.BFN_PL r 27 = 0 ∨ w.BFN_PL r 27 = 1
  b5120 : ∀ r, w.BFN_PL r 28 = 0 ∨ w.BFN_PL r 28 = 1
  b5121 : ∀ r, w.BFN_LD r 0 = 0 ∨ w.BFN_LD r 0 = 1
  b5122 : ∀ r, w.BFN_LD r 1 = 0 ∨ w.BFN_LD r 1 = 1
  b5123 : ∀ r, w.BFN_LD r 2 = 0 ∨ w.BFN_LD r 2 = 1
  b5124 : ∀ r, w.BFN_LD r 3 = 0 ∨ w.BFN_LD r 3 = 1
  b5125 : ∀ r, w.BFN_LD r 4 = 0 ∨ w.BFN_LD r 4 = 1
  b5126 : ∀ r, w.BFN_LD r 5 = 0 ∨ w.BFN_LD r 5 = 1
  b5127 : ∀ r, w.BFN_LD r 6 = 0 ∨ w.BFN_LD r 6 = 1
  b5128 : ∀ r, w.BFN_LD r 7 = 0 ∨ w.BFN_LD r 7 = 1
  b5129 : ∀ r, w.BFN_LD r 8 = 0 ∨ w.BFN_LD r 8 = 1
  b5130 : ∀ r, w.BFN_LD r 9 = 0 ∨ w.BFN_LD r 9 = 1
  b5131 : ∀ r, w.BFN_LD r 10 = 0 ∨ w.BFN_LD r 10 = 1
  b5132 : ∀ r, w.BFN_LD r 11 = 0 ∨ w.BFN_LD r 11 = 1
  b5133 : ∀ r, w.BFN_LD r 12 = 0 ∨ w.BFN_LD r 12 = 1
  b5134 : ∀ r, w.BFN_LD r 13 = 0 ∨ w.BFN_LD r 13 = 1
  b5422 : ∀ r, w.HOSTW r = 0 ∨ w.HOSTW r = 1
  b5425 : ∀ r, w.FD_SEL r 0 = 0 ∨ w.FD_SEL r 0 = 1
  b5426 : ∀ r, w.FD_SEL r 1 = 0 ∨ w.FD_SEL r 1 = 1
  b5427 : ∀ r, w.FD_SEL r 2 = 0 ∨ w.FD_SEL r 2 = 1
  b6062 : ∀ r, w.RELG_BITS r 0 = 0 ∨ w.RELG_BITS r 0 = 1
  b6063 : ∀ r, w.RELG_BITS r 1 = 0 ∨ w.RELG_BITS r 1 = 1
  b6064 : ∀ r, w.RELG_BITS r 2 = 0 ∨ w.RELG_BITS r 2 = 1
  b6065 : ∀ r, w.RELG_BITS r 3 = 0 ∨ w.RELG_BITS r 3 = 1
  b6066 : ∀ r, w.RELG_BITS r 4 = 0 ∨ w.RELG_BITS r 4 = 1
  b6067 : ∀ r, w.RELG_BITS r 5 = 0 ∨ w.RELG_BITS r 5 = 1
  b6068 : ∀ r, w.RELG_BITS r 6 = 0 ∨ w.RELG_BITS r 6 = 1
  b6069 : ∀ r, w.RELG_BITS r 7 = 0 ∨ w.RELG_BITS r 7 = 1
  b6070 : ∀ r, w.RELG_BITS r 8 = 0 ∨ w.RELG_BITS r 8 = 1
  b6071 : ∀ r, w.RELG_BITS r 9 = 0 ∨ w.RELG_BITS r 9 = 1
  b6072 : ∀ r, w.RELG_BITS r 10 = 0 ∨ w.RELG_BITS r 10 = 1
  b6073 : ∀ r, w.RELG_BITS r 11 = 0 ∨ w.RELG_BITS r 11 = 1
  b6074 : ∀ r, w.RELG_BITS r 12 = 0 ∨ w.RELG_BITS r 12 = 1
  b6075 : ∀ r, w.RELG_BITS r 13 = 0 ∨ w.RELG_BITS r 13 = 1
  b6076 : ∀ r, w.RELG_BITS r 14 = 0 ∨ w.RELG_BITS r 14 = 1
  b6077 : ∀ r, w.RELG_BITS r 15 = 0 ∨ w.RELG_BITS r 15 = 1
  b6078 : ∀ r, w.RELG_BITS r 16 = 0 ∨ w.RELG_BITS r 16 = 1
  b6079 : ∀ r, w.RELG_BITS r 17 = 0 ∨ w.RELG_BITS r 17 = 1
  b6080 : ∀ r, w.RELG_BITS r 18 = 0 ∨ w.RELG_BITS r 18 = 1
  b6081 : ∀ r, w.RELG_BITS r 19 = 0 ∨ w.RELG_BITS r 19 = 1
  b6082 : ∀ r, w.RELG_BITS r 20 = 0 ∨ w.RELG_BITS r 20 = 1
  b6083 : ∀ r, w.RELG_BITS r 21 = 0 ∨ w.RELG_BITS r 21 = 1
  b6084 : ∀ r, w.RELG_BITS r 22 = 0 ∨ w.RELG_BITS r 22 = 1
  b6085 : ∀ r, w.RELG_BITS r 23 = 0 ∨ w.RELG_BITS r 23 = 1
  b6086 : ∀ r, w.RELG_BITS r 24 = 0 ∨ w.RELG_BITS r 24 = 1
  b6087 : ∀ r, w.RELG_BITS r 25 = 0 ∨ w.RELG_BITS r 25 = 1
  b6088 : ∀ r, w.RELG_BITS r 26 = 0 ∨ w.RELG_BITS r 26 = 1
  b6089 : ∀ r, w.RELG_BITS r 27 = 0 ∨ w.RELG_BITS r 27 = 1
  b6090 : ∀ r, w.RELG_BITS r 28 = 0 ∨ w.RELG_BITS r 28 = 1
  b6091 : ∀ r, w.RELG_BITS r 29 = 0 ∨ w.RELG_BITS r 29 = 1
  b6092 : ∀ r, w.RELG_BITS r 30 = 0 ∨ w.RELG_BITS r 30 = 1
  b6093 : ∀ r, w.RELG_BITS r 31 = 0 ∨ w.RELG_BITS r 31 = 1
  b6127 : ∀ r, w.RELFB r 0 = 0 ∨ w.RELFB r 0 = 1
  b6128 : ∀ r, w.RELFB r 1 = 0 ∨ w.RELFB r 1 = 1
  b6129 : ∀ r, w.RELFB r 2 = 0 ∨ w.RELFB r 2 = 1
  b6130 : ∀ r, w.RELFB r 3 = 0 ∨ w.RELFB r 3 = 1
  b6131 : ∀ r, w.RELFB r 4 = 0 ∨ w.RELFB r 4 = 1
  b6132 : ∀ r, w.RELFB r 5 = 0 ∨ w.RELFB r 5 = 1
  b6133 : ∀ r, w.RELFB r 6 = 0 ∨ w.RELFB r 6 = 1
  b6134 : ∀ r, w.RELFB r 7 = 0 ∨ w.RELFB r 7 = 1
  b6135 : ∀ r, w.RELFB r 8 = 0 ∨ w.RELFB r 8 = 1
  b6136 : ∀ r, w.RELFB r 9 = 0 ∨ w.RELFB r 9 = 1
  b6137 : ∀ r, w.RELFB r 10 = 0 ∨ w.RELFB r 10 = 1
  b6138 : ∀ r, w.RELFB r 11 = 0 ∨ w.RELFB r 11 = 1
  b6139 : ∀ r, w.RELFB r 12 = 0 ∨ w.RELFB r 12 = 1
  b6140 : ∀ r, w.RELFB r 13 = 0 ∨ w.RELFB r 13 = 1
  b6141 : ∀ r, w.RELFB r 14 = 0 ∨ w.RELFB r 14 = 1
  b6142 : ∀ r, w.RELFB r 15 = 0 ∨ w.RELFB r 15 = 1
  b6143 : ∀ r, w.RELFB r 16 = 0 ∨ w.RELFB r 16 = 1
  b6144 : ∀ r, w.RELFB r 17 = 0 ∨ w.RELFB r 17 = 1
  b6145 : ∀ r, w.RELFB r 18 = 0 ∨ w.RELFB r 18 = 1
  b6146 : ∀ r, w.RELFB r 19 = 0 ∨ w.RELFB r 19 = 1
  b6147 : ∀ r, w.RELFB r 20 = 0 ∨ w.RELFB r 20 = 1
  b6148 : ∀ r, w.RELFB r 21 = 0 ∨ w.RELFB r 21 = 1
  b6149 : ∀ r, w.RELFB r 22 = 0 ∨ w.RELFB r 22 = 1
  b6150 : ∀ r, w.RELFB r 23 = 0 ∨ w.RELFB r 23 = 1
  b6151 : ∀ r, w.RELFB r 24 = 0 ∨ w.RELFB r 24 = 1
  b6152 : ∀ r, w.RELFB r 25 = 0 ∨ w.RELFB r 25 = 1
  b6153 : ∀ r, w.RELFB r 26 = 0 ∨ w.RELFB r 26 = 1
  b6154 : ∀ r, w.RELFB r 27 = 0 ∨ w.RELFB r 27 = 1
  b6155 : ∀ r, w.RELFB r 28 = 0 ∨ w.RELFB r 28 = 1
  b6156 : ∀ r, w.RELFB r 29 = 0 ∨ w.RELFB r 29 = 1
  b6157 : ∀ r, w.RELFB r 30 = 0 ∨ w.RELFB r 30 = 1
  b6158 : ∀ r, w.RELFB r 31 = 0 ∨ w.RELFB r 31 = 1
  b6860 : ∀ r, w.MB_D0 r = 0 ∨ w.MB_D0 r = 1
  b6861 : ∀ r, w.MB_D1 r = 0 ∨ w.MB_D1 r = 1
  b8005 : ∀ r, w.MB_IS_REAL r = 0 ∨ w.MB_IS_REAL r = 1
  b8030 : ∀ r, w.XM_BIT r = 0 ∨ w.XM_BIT r = 1

/-- the two op-class facts, over the named record -/
structure OpFacts (w : Wit) : Prop where
  partition : ∀ r, w.DEL r + w.INS r + w.SLOCKW r + w.SREGW r + w.MAT r = w.ISACT r
  rel_ins : ∀ r, w.SRELW r * (1 - w.INS r) = 0

/-- **`Env.free01` FROM THE NAMED RECORD.** -/
theorem free01_of (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (hb : Bits w) :
    ∀ r d, d ∈ Specie.Machines.ColBuilder.freeBitCols →
      frOf w wired r d = 0 ∨ frOf w wired r d = 1 := by
  intro r d hd
  simp only [Specie.Machines.ColBuilder.freeBitCols, List.mem_cons, List.not_mem_nil,
             or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hb.b514 r
  · exact hb.b2953 r
  · exact hb.b2954 r
  · exact hb.b2955 r
  · exact hb.b2969 r
  · exact hb.b3458 r
  · exact hb.b4374 r
  · exact hb.b4375 r
  · exact hb.b4376 r
  · exact hb.b4378 r
  · exact hb.b4380 r
  · exact hb.b4608 r
  · exact hb.b5092 r
  · exact hb.b5093 r
  · exact hb.b5094 r
  · exact hb.b5095 r
  · exact hb.b5096 r
  · exact hb.b5097 r
  · exact hb.b5098 r
  · exact hb.b5099 r
  · exact hb.b5100 r
  · exact hb.b5101 r
  · exact hb.b5102 r
  · exact hb.b5103 r
  · exact hb.b5104 r
  · exact hb.b5105 r
  · exact hb.b5106 r
  · exact hb.b5107 r
  · exact hb.b5108 r
  · exact hb.b5109 r
  · exact hb.b5110 r
  · exact hb.b5111 r
  · exact hb.b5112 r
  · exact hb.b5113 r
  · exact hb.b5114 r
  · exact hb.b5115 r
  · exact hb.b5116 r
  · exact hb.b5117 r
  · exact hb.b5118 r
  · exact hb.b5119 r
  · exact hb.b5120 r
  · exact hb.b5121 r
  · exact hb.b5122 r
  · exact hb.b5123 r
  · exact hb.b5124 r
  · exact hb.b5125 r
  · exact hb.b5126 r
  · exact hb.b5127 r
  · exact hb.b5128 r
  · exact hb.b5129 r
  · exact hb.b5130 r
  · exact hb.b5131 r
  · exact hb.b5132 r
  · exact hb.b5133 r
  · exact hb.b5134 r
  · exact hb.b5422 r
  · exact hb.b5425 r
  · exact hb.b5426 r
  · exact hb.b5427 r
  · exact hb.b6062 r
  · exact hb.b6063 r
  · exact hb.b6064 r
  · exact hb.b6065 r
  · exact hb.b6066 r
  · exact hb.b6067 r
  · exact hb.b6068 r
  · exact hb.b6069 r
  · exact hb.b6070 r
  · exact hb.b6071 r
  · exact hb.b6072 r
  · exact hb.b6073 r
  · exact hb.b6074 r
  · exact hb.b6075 r
  · exact hb.b6076 r
  · exact hb.b6077 r
  · exact hb.b6078 r
  · exact hb.b6079 r
  · exact hb.b6080 r
  · exact hb.b6081 r
  · exact hb.b6082 r
  · exact hb.b6083 r
  · exact hb.b6084 r
  · exact hb.b6085 r
  · exact hb.b6086 r
  · exact hb.b6087 r
  · exact hb.b6088 r
  · exact hb.b6089 r
  · exact hb.b6090 r
  · exact hb.b6091 r
  · exact hb.b6092 r
  · exact hb.b6093 r
  · exact hb.b6127 r
  · exact hb.b6128 r
  · exact hb.b6129 r
  · exact hb.b6130 r
  · exact hb.b6131 r
  · exact hb.b6132 r
  · exact hb.b6133 r
  · exact hb.b6134 r
  · exact hb.b6135 r
  · exact hb.b6136 r
  · exact hb.b6137 r
  · exact hb.b6138 r
  · exact hb.b6139 r
  · exact hb.b6140 r
  · exact hb.b6141 r
  · exact hb.b6142 r
  · exact hb.b6143 r
  · exact hb.b6144 r
  · exact hb.b6145 r
  · exact hb.b6146 r
  · exact hb.b6147 r
  · exact hb.b6148 r
  · exact hb.b6149 r
  · exact hb.b6150 r
  · exact hb.b6151 r
  · exact hb.b6152 r
  · exact hb.b6153 r
  · exact hb.b6154 r
  · exact hb.b6155 r
  · exact hb.b6156 r
  · exact hb.b6157 r
  · exact hb.b6158 r
  · exact hb.b6860 r
  · exact hb.b6861 r
  · exact hb.b8005 r
  · exact hb.b8030 r

/-- **`hpart` AND `hrel` FROM THE NAMED RECORD.** -/
theorem hpart_of (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (h : OpFacts w) :
    ∀ r, frOf w wired r 2954 + frOf w wired r 2955 + frOf w wired r 4374
      + frOf w wired r 4376 + frOf w wired r 2969 = frOf w wired r 2953 :=
  h.partition

theorem hrel_of (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (h : OpFacts w) :
    ∀ r, frOf w wired r 4375 * (1 - frOf w wired r 2955) = 0 :=
  h.rel_ins

end Specie.Machines.WitnessCond
