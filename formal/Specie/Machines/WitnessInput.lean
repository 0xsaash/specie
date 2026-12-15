-- Generator for formal/Specie/Machines/WitnessInput.lean: the decoder's input surface, named.
--
-- `WitnessPerm` derives 228 of the 363 columns the builder reads but does not define. The other 135
-- are the block's own witness. This file names them by block: one field per block, a lane carrying
-- `row -> offset -> value` and a single carrying `row -> value`, instead of anonymous positions in an
-- opaque `wit : Nat -> Row`. `frOfWitness` places them, and one `rfl` lemma per column states where
-- each landed, giving a decoder a typed target and one checkable obligation per block.
-- Blocks and offsets come from the same symbol table the builder uses for its input-surface census
-- (`column_symbols()` over `ci/lean/column_symbol_files.tsv`), so the two agree on block widths.
import Specie.Machines.ColBuilder

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Specie.Machines.WitnessInput

/-- **THE DECODER'S INPUT SURFACE**: 253 columns over 43 blocks, which is everything the builder
    reads and neither derives nor gets from a permutation. A prover supplies these; no
    derivation can. -/
structure Wit where
  /-- 14 columns, offsets 0..23 -/
  INO : Nat → Nat → Int
  /-- 12 columns, offsets 0..11 -/
  SIB : Nat → Nat → Int
  BIT : Nat → Int
  /-- 12 columns, offsets 0..11 -/
  RPSIB : Nat → Nat → Int
  /-- 12 columns, offsets 0..11 -/
  MSG : Nat → Nat → Int
  /-- 12 columns, offsets 0..11 -/
  NF : Nat → Nat → Int
  ISACT : Nat → Int
  DEL : Nat → Int
  INS : Nat → Int
  STXEW : Nat → Int
  HASNEXT : Nat → Int
  MAT : Nat → Int
  /-- 6 columns, offsets 0..5 -/
  W0F : Nat → Nat → Int
  /-- 12 columns, offsets 0..11 -/
  CPERM : Nat → Nat → Int
  SLO_SEG : Nat → Int
  /-- 4 columns, offsets 0..206 -/
  MEXP : Nat → Nat → Int
  SLOCKW : Nat → Int
  SRELW : Nat → Int
  SREGW : Nat → Int
  SLKTX : Nat → Int
  SRGTX : Nat → Int
  SCB2 : Nat → Int
  /-- 29 columns, offsets 0..28 -/
  BFN_PL : Nat → Nat → Int
  /-- 14 columns, offsets 0..13 -/
  BFN_LD : Nat → Nat → Int
  IDXLO_W : Nat → Int
  IDXHI_W : Nat → Int
  IDXLO : Nat → Int
  IDXHI : Nat → Int
  MWINV : Nat → Int
  HOSTW : Nat → Int
  /-- 3 columns, offsets 0..2 -/
  FD_SEL : Nat → Nat → Int
  /-- 32 columns, offsets 0..31 -/
  RELG_BITS : Nat → Nat → Int
  /-- 32 columns, offsets 0..31 -/
  RELFB : Nat → Nat → Int
  /-- 12 columns, offsets 0..11 -/
  MB_A0 : Nat → Nat → Int
  MB_D0 : Nat → Int
  MB_D1 : Nat → Int
  /-- 5 columns, offsets 0..4 -/
  MB_KPW : Nat → Nat → Int
  MB_IS_REAL : Nat → Int
  /-- 12 columns, offsets 0..11 -/
  XM_SIB : Nat → Nat → Int
  XM_BIT : Nat → Int
  XM_GIDX : Nat → Int
  XM_PIDX : Nat → Int
  /-- 4 columns, offsets 0..3 -/
  XM_KPX : Nat → Nat → Int

/-- where each witness column takes its value from. Everything else is zero: the builder reads
    no other free column, so what this returns there cannot matter. -/
def frOfWit (w : Wit) : Nat → Specie.Machines.ColBuilder.Row := fun r c =>
  if c = 0 then w.INO r 0 else
  if c = 1 then w.INO r 1 else
  if c = 12 then w.INO r 12 else
  if c = 13 then w.INO r 13 else
  if c = 14 then w.INO r 14 else
  if c = 15 then w.INO r 15 else
  if c = 16 then w.INO r 16 else
  if c = 17 then w.INO r 17 else
  if c = 18 then w.INO r 18 else
  if c = 19 then w.INO r 19 else
  if c = 20 then w.INO r 20 else
  if c = 21 then w.INO r 21 else
  if c = 22 then w.INO r 22 else
  if c = 23 then w.INO r 23 else
  if c = 502 then w.SIB r 0 else
  if c = 503 then w.SIB r 1 else
  if c = 504 then w.SIB r 2 else
  if c = 505 then w.SIB r 3 else
  if c = 506 then w.SIB r 4 else
  if c = 507 then w.SIB r 5 else
  if c = 508 then w.SIB r 6 else
  if c = 509 then w.SIB r 7 else
  if c = 510 then w.SIB r 8 else
  if c = 511 then w.SIB r 9 else
  if c = 512 then w.SIB r 10 else
  if c = 513 then w.SIB r 11 else
  if c = 514 then w.BIT r else
  if c = 1042 then w.RPSIB r 0 else
  if c = 1043 then w.RPSIB r 1 else
  if c = 1044 then w.RPSIB r 2 else
  if c = 1045 then w.RPSIB r 3 else
  if c = 1046 then w.RPSIB r 4 else
  if c = 1047 then w.RPSIB r 5 else
  if c = 1048 then w.RPSIB r 6 else
  if c = 1049 then w.RPSIB r 7 else
  if c = 1050 then w.RPSIB r 8 else
  if c = 1051 then w.RPSIB r 9 else
  if c = 1052 then w.RPSIB r 10 else
  if c = 1053 then w.RPSIB r 11 else
  if c = 1520 then w.MSG r 0 else
  if c = 1521 then w.MSG r 1 else
  if c = 1522 then w.MSG r 2 else
  if c = 1523 then w.MSG r 3 else
  if c = 1524 then w.MSG r 4 else
  if c = 1525 then w.MSG r 5 else
  if c = 1526 then w.MSG r 6 else
  if c = 1527 then w.MSG r 7 else
  if c = 1528 then w.MSG r 8 else
  if c = 1529 then w.MSG r 9 else
  if c = 1530 then w.MSG r 10 else
  if c = 1531 then w.MSG r 11 else
  if c = 2216 then w.NF r 0 else
  if c = 2217 then w.NF r 1 else
  if c = 2218 then w.NF r 2 else
  if c = 2219 then w.NF r 3 else
  if c = 2220 then w.NF r 4 else
  if c = 2221 then w.NF r 5 else
  if c = 2222 then w.NF r 6 else
  if c = 2223 then w.NF r 7 else
  if c = 2224 then w.NF r 8 else
  if c = 2225 then w.NF r 9 else
  if c = 2226 then w.NF r 10 else
  if c = 2227 then w.NF r 11 else
  if c = 2953 then w.ISACT r else
  if c = 2954 then w.DEL r else
  if c = 2955 then w.INS r else
  if c = 2963 then w.STXEW r else
  if c = 2966 then w.HASNEXT r else
  if c = 2969 then w.MAT r else
  if c = 2971 then w.W0F r 0 else
  if c = 2972 then w.W0F r 1 else
  if c = 2973 then w.W0F r 2 else
  if c = 2974 then w.W0F r 3 else
  if c = 2975 then w.W0F r 4 else
  if c = 2976 then w.W0F r 5 else
  if c = 3431 then w.CPERM r 0 else
  if c = 3432 then w.CPERM r 1 else
  if c = 3433 then w.CPERM r 2 else
  if c = 3434 then w.CPERM r 3 else
  if c = 3435 then w.CPERM r 4 else
  if c = 3436 then w.CPERM r 5 else
  if c = 3437 then w.CPERM r 6 else
  if c = 3438 then w.CPERM r 7 else
  if c = 3439 then w.CPERM r 8 else
  if c = 3440 then w.CPERM r 9 else
  if c = 3441 then w.CPERM r 10 else
  if c = 3442 then w.CPERM r 11 else
  if c = 3458 then w.SLO_SEG r else
  if c = 3662 then w.MEXP r 203 else
  if c = 3663 then w.MEXP r 204 else
  if c = 3664 then w.MEXP r 205 else
  if c = 3665 then w.MEXP r 206 else
  if c = 4374 then w.SLOCKW r else
  if c = 4375 then w.SRELW r else
  if c = 4376 then w.SREGW r else
  if c = 4378 then w.SLKTX r else
  if c = 4380 then w.SRGTX r else
  if c = 4608 then w.SCB2 r else
  if c = 5092 then w.BFN_PL r 0 else
  if c = 5093 then w.BFN_PL r 1 else
  if c = 5094 then w.BFN_PL r 2 else
  if c = 5095 then w.BFN_PL r 3 else
  if c = 5096 then w.BFN_PL r 4 else
  if c = 5097 then w.BFN_PL r 5 else
  if c = 5098 then w.BFN_PL r 6 else
  if c = 5099 then w.BFN_PL r 7 else
  if c = 5100 then w.BFN_PL r 8 else
  if c = 5101 then w.BFN_PL r 9 else
  if c = 5102 then w.BFN_PL r 10 else
  if c = 5103 then w.BFN_PL r 11 else
  if c = 5104 then w.BFN_PL r 12 else
  if c = 5105 then w.BFN_PL r 13 else
  if c = 5106 then w.BFN_PL r 14 else
  if c = 5107 then w.BFN_PL r 15 else
  if c = 5108 then w.BFN_PL r 16 else
  if c = 5109 then w.BFN_PL r 17 else
  if c = 5110 then w.BFN_PL r 18 else
  if c = 5111 then w.BFN_PL r 19 else
  if c = 5112 then w.BFN_PL r 20 else
  if c = 5113 then w.BFN_PL r 21 else
  if c = 5114 then w.BFN_PL r 22 else
  if c = 5115 then w.BFN_PL r 23 else
  if c = 5116 then w.BFN_PL r 24 else
  if c = 5117 then w.BFN_PL r 25 else
  if c = 5118 then w.BFN_PL r 26 else
  if c = 5119 then w.BFN_PL r 27 else
  if c = 5120 then w.BFN_PL r 28 else
  if c = 5121 then w.BFN_LD r 0 else
  if c = 5122 then w.BFN_LD r 1 else
  if c = 5123 then w.BFN_LD r 2 else
  if c = 5124 then w.BFN_LD r 3 else
  if c = 5125 then w.BFN_LD r 4 else
  if c = 5126 then w.BFN_LD r 5 else
  if c = 5127 then w.BFN_LD r 6 else
  if c = 5128 then w.BFN_LD r 7 else
  if c = 5129 then w.BFN_LD r 8 else
  if c = 5130 then w.BFN_LD r 9 else
  if c = 5131 then w.BFN_LD r 10 else
  if c = 5132 then w.BFN_LD r 11 else
  if c = 5133 then w.BFN_LD r 12 else
  if c = 5134 then w.BFN_LD r 13 else
  if c = 5389 then w.IDXLO_W r else
  if c = 5390 then w.IDXHI_W r else
  if c = 5391 then w.IDXLO r else
  if c = 5392 then w.IDXHI r else
  if c = 5421 then w.MWINV r else
  if c = 5422 then w.HOSTW r else
  if c = 5425 then w.FD_SEL r 0 else
  if c = 5426 then w.FD_SEL r 1 else
  if c = 5427 then w.FD_SEL r 2 else
  if c = 6062 then w.RELG_BITS r 0 else
  if c = 6063 then w.RELG_BITS r 1 else
  if c = 6064 then w.RELG_BITS r 2 else
  if c = 6065 then w.RELG_BITS r 3 else
  if c = 6066 then w.RELG_BITS r 4 else
  if c = 6067 then w.RELG_BITS r 5 else
  if c = 6068 then w.RELG_BITS r 6 else
  if c = 6069 then w.RELG_BITS r 7 else
  if c = 6070 then w.RELG_BITS r 8 else
  if c = 6071 then w.RELG_BITS r 9 else
  if c = 6072 then w.RELG_BITS r 10 else
  if c = 6073 then w.RELG_BITS r 11 else
  if c = 6074 then w.RELG_BITS r 12 else
  if c = 6075 then w.RELG_BITS r 13 else
  if c = 6076 then w.RELG_BITS r 14 else
  if c = 6077 then w.RELG_BITS r 15 else
  if c = 6078 then w.RELG_BITS r 16 else
  if c = 6079 then w.RELG_BITS r 17 else
  if c = 6080 then w.RELG_BITS r 18 else
  if c = 6081 then w.RELG_BITS r 19 else
  if c = 6082 then w.RELG_BITS r 20 else
  if c = 6083 then w.RELG_BITS r 21 else
  if c = 6084 then w.RELG_BITS r 22 else
  if c = 6085 then w.RELG_BITS r 23 else
  if c = 6086 then w.RELG_BITS r 24 else
  if c = 6087 then w.RELG_BITS r 25 else
  if c = 6088 then w.RELG_BITS r 26 else
  if c = 6089 then w.RELG_BITS r 27 else
  if c = 6090 then w.RELG_BITS r 28 else
  if c = 6091 then w.RELG_BITS r 29 else
  if c = 6092 then w.RELG_BITS r 30 else
  if c = 6093 then w.RELG_BITS r 31 else
  if c = 6127 then w.RELFB r 0 else
  if c = 6128 then w.RELFB r 1 else
  if c = 6129 then w.RELFB r 2 else
  if c = 6130 then w.RELFB r 3 else
  if c = 6131 then w.RELFB r 4 else
  if c = 6132 then w.RELFB r 5 else
  if c = 6133 then w.RELFB r 6 else
  if c = 6134 then w.RELFB r 7 else
  if c = 6135 then w.RELFB r 8 else
  if c = 6136 then w.RELFB r 9 else
  if c = 6137 then w.RELFB r 10 else
  if c = 6138 then w.RELFB r 11 else
  if c = 6139 then w.RELFB r 12 else
  if c = 6140 then w.RELFB r 13 else
  if c = 6141 then w.RELFB r 14 else
  if c = 6142 then w.RELFB r 15 else
  if c = 6143 then w.RELFB r 16 else
  if c = 6144 then w.RELFB r 17 else
  if c = 6145 then w.RELFB r 18 else
  if c = 6146 then w.RELFB r 19 else
  if c = 6147 then w.RELFB r 20 else
  if c = 6148 then w.RELFB r 21 else
  if c = 6149 then w.RELFB r 22 else
  if c = 6150 then w.RELFB r 23 else
  if c = 6151 then w.RELFB r 24 else
  if c = 6152 then w.RELFB r 25 else
  if c = 6153 then w.RELFB r 26 else
  if c = 6154 then w.RELFB r 27 else
  if c = 6155 then w.RELFB r 28 else
  if c = 6156 then w.RELFB r 29 else
  if c = 6157 then w.RELFB r 30 else
  if c = 6158 then w.RELFB r 31 else
  if c = 6203 then w.MB_A0 r 0 else
  if c = 6204 then w.MB_A0 r 1 else
  if c = 6205 then w.MB_A0 r 2 else
  if c = 6206 then w.MB_A0 r 3 else
  if c = 6207 then w.MB_A0 r 4 else
  if c = 6208 then w.MB_A0 r 5 else
  if c = 6209 then w.MB_A0 r 6 else
  if c = 6210 then w.MB_A0 r 7 else
  if c = 6211 then w.MB_A0 r 8 else
  if c = 6212 then w.MB_A0 r 9 else
  if c = 6213 then w.MB_A0 r 10 else
  if c = 6214 then w.MB_A0 r 11 else
  if c = 6860 then w.MB_D0 r else
  if c = 6861 then w.MB_D1 r else
  if c = 6886 then w.MB_KPW r 0 else
  if c = 6887 then w.MB_KPW r 1 else
  if c = 6888 then w.MB_KPW r 2 else
  if c = 6889 then w.MB_KPW r 3 else
  if c = 6890 then w.MB_KPW r 4 else
  if c = 8005 then w.MB_IS_REAL r else
  if c = 8018 then w.XM_SIB r 0 else
  if c = 8019 then w.XM_SIB r 1 else
  if c = 8020 then w.XM_SIB r 2 else
  if c = 8021 then w.XM_SIB r 3 else
  if c = 8022 then w.XM_SIB r 4 else
  if c = 8023 then w.XM_SIB r 5 else
  if c = 8024 then w.XM_SIB r 6 else
  if c = 8025 then w.XM_SIB r 7 else
  if c = 8026 then w.XM_SIB r 8 else
  if c = 8027 then w.XM_SIB r 9 else
  if c = 8028 then w.XM_SIB r 10 else
  if c = 8029 then w.XM_SIB r 11 else
  if c = 8030 then w.XM_BIT r else
  if c = 8031 then w.XM_GIDX r else
  if c = 8032 then w.XM_PIDX r else
  if c = 8033 then w.XM_KPX r 0 else
  if c = 8034 then w.XM_KPX r 1 else
  if c = 8035 then w.XM_KPX r 2 else
  if c = 8036 then w.XM_KPX r 3 else
  0

/-- one lemma per column: the value landed where the block says. -/
theorem at_0 (w : Wit) (r : Nat) : frOfWit w r 0 = w.INO r 0 := by
  rfl

theorem at_1 (w : Wit) (r : Nat) : frOfWit w r 1 = w.INO r 1 := by
  rfl

theorem at_12 (w : Wit) (r : Nat) : frOfWit w r 12 = w.INO r 12 := by
  rfl

theorem at_13 (w : Wit) (r : Nat) : frOfWit w r 13 = w.INO r 13 := by
  rfl

theorem at_14 (w : Wit) (r : Nat) : frOfWit w r 14 = w.INO r 14 := by
  rfl

theorem at_15 (w : Wit) (r : Nat) : frOfWit w r 15 = w.INO r 15 := by
  rfl

theorem at_16 (w : Wit) (r : Nat) : frOfWit w r 16 = w.INO r 16 := by
  rfl

theorem at_17 (w : Wit) (r : Nat) : frOfWit w r 17 = w.INO r 17 := by
  rfl

theorem at_18 (w : Wit) (r : Nat) : frOfWit w r 18 = w.INO r 18 := by
  rfl

theorem at_19 (w : Wit) (r : Nat) : frOfWit w r 19 = w.INO r 19 := by
  rfl

theorem at_20 (w : Wit) (r : Nat) : frOfWit w r 20 = w.INO r 20 := by
  rfl

theorem at_21 (w : Wit) (r : Nat) : frOfWit w r 21 = w.INO r 21 := by
  rfl

theorem at_22 (w : Wit) (r : Nat) : frOfWit w r 22 = w.INO r 22 := by
  rfl

theorem at_23 (w : Wit) (r : Nat) : frOfWit w r 23 = w.INO r 23 := by
  rfl

theorem at_502 (w : Wit) (r : Nat) : frOfWit w r 502 = w.SIB r 0 := by
  rfl

theorem at_503 (w : Wit) (r : Nat) : frOfWit w r 503 = w.SIB r 1 := by
  rfl

theorem at_504 (w : Wit) (r : Nat) : frOfWit w r 504 = w.SIB r 2 := by
  rfl

theorem at_505 (w : Wit) (r : Nat) : frOfWit w r 505 = w.SIB r 3 := by
  rfl

theorem at_506 (w : Wit) (r : Nat) : frOfWit w r 506 = w.SIB r 4 := by
  rfl

theorem at_507 (w : Wit) (r : Nat) : frOfWit w r 507 = w.SIB r 5 := by
  rfl

theorem at_508 (w : Wit) (r : Nat) : frOfWit w r 508 = w.SIB r 6 := by
  rfl

theorem at_509 (w : Wit) (r : Nat) : frOfWit w r 509 = w.SIB r 7 := by
  rfl

theorem at_510 (w : Wit) (r : Nat) : frOfWit w r 510 = w.SIB r 8 := by
  rfl

theorem at_511 (w : Wit) (r : Nat) : frOfWit w r 511 = w.SIB r 9 := by
  rfl

theorem at_512 (w : Wit) (r : Nat) : frOfWit w r 512 = w.SIB r 10 := by
  rfl

theorem at_513 (w : Wit) (r : Nat) : frOfWit w r 513 = w.SIB r 11 := by
  rfl

theorem at_514 (w : Wit) (r : Nat) : frOfWit w r 514 = w.BIT r := by
  rfl

theorem at_1042 (w : Wit) (r : Nat) : frOfWit w r 1042 = w.RPSIB r 0 := by
  rfl

theorem at_1043 (w : Wit) (r : Nat) : frOfWit w r 1043 = w.RPSIB r 1 := by
  rfl

theorem at_1044 (w : Wit) (r : Nat) : frOfWit w r 1044 = w.RPSIB r 2 := by
  rfl

theorem at_1045 (w : Wit) (r : Nat) : frOfWit w r 1045 = w.RPSIB r 3 := by
  rfl

theorem at_1046 (w : Wit) (r : Nat) : frOfWit w r 1046 = w.RPSIB r 4 := by
  rfl

theorem at_1047 (w : Wit) (r : Nat) : frOfWit w r 1047 = w.RPSIB r 5 := by
  rfl

theorem at_1048 (w : Wit) (r : Nat) : frOfWit w r 1048 = w.RPSIB r 6 := by
  rfl

theorem at_1049 (w : Wit) (r : Nat) : frOfWit w r 1049 = w.RPSIB r 7 := by
  rfl

theorem at_1050 (w : Wit) (r : Nat) : frOfWit w r 1050 = w.RPSIB r 8 := by
  rfl

theorem at_1051 (w : Wit) (r : Nat) : frOfWit w r 1051 = w.RPSIB r 9 := by
  rfl

theorem at_1052 (w : Wit) (r : Nat) : frOfWit w r 1052 = w.RPSIB r 10 := by
  rfl

theorem at_1053 (w : Wit) (r : Nat) : frOfWit w r 1053 = w.RPSIB r 11 := by
  rfl

theorem at_1520 (w : Wit) (r : Nat) : frOfWit w r 1520 = w.MSG r 0 := by
  rfl

theorem at_1521 (w : Wit) (r : Nat) : frOfWit w r 1521 = w.MSG r 1 := by
  rfl

theorem at_1522 (w : Wit) (r : Nat) : frOfWit w r 1522 = w.MSG r 2 := by
  rfl

theorem at_1523 (w : Wit) (r : Nat) : frOfWit w r 1523 = w.MSG r 3 := by
  rfl

theorem at_1524 (w : Wit) (r : Nat) : frOfWit w r 1524 = w.MSG r 4 := by
  rfl

theorem at_1525 (w : Wit) (r : Nat) : frOfWit w r 1525 = w.MSG r 5 := by
  rfl

theorem at_1526 (w : Wit) (r : Nat) : frOfWit w r 1526 = w.MSG r 6 := by
  rfl

theorem at_1527 (w : Wit) (r : Nat) : frOfWit w r 1527 = w.MSG r 7 := by
  rfl

theorem at_1528 (w : Wit) (r : Nat) : frOfWit w r 1528 = w.MSG r 8 := by
  rfl

theorem at_1529 (w : Wit) (r : Nat) : frOfWit w r 1529 = w.MSG r 9 := by
  rfl

theorem at_1530 (w : Wit) (r : Nat) : frOfWit w r 1530 = w.MSG r 10 := by
  rfl

theorem at_1531 (w : Wit) (r : Nat) : frOfWit w r 1531 = w.MSG r 11 := by
  rfl

theorem at_2216 (w : Wit) (r : Nat) : frOfWit w r 2216 = w.NF r 0 := by
  rfl

theorem at_2217 (w : Wit) (r : Nat) : frOfWit w r 2217 = w.NF r 1 := by
  rfl

theorem at_2218 (w : Wit) (r : Nat) : frOfWit w r 2218 = w.NF r 2 := by
  rfl

theorem at_2219 (w : Wit) (r : Nat) : frOfWit w r 2219 = w.NF r 3 := by
  rfl

theorem at_2220 (w : Wit) (r : Nat) : frOfWit w r 2220 = w.NF r 4 := by
  rfl

theorem at_2221 (w : Wit) (r : Nat) : frOfWit w r 2221 = w.NF r 5 := by
  rfl

theorem at_2222 (w : Wit) (r : Nat) : frOfWit w r 2222 = w.NF r 6 := by
  rfl

theorem at_2223 (w : Wit) (r : Nat) : frOfWit w r 2223 = w.NF r 7 := by
  rfl

theorem at_2224 (w : Wit) (r : Nat) : frOfWit w r 2224 = w.NF r 8 := by
  rfl

theorem at_2225 (w : Wit) (r : Nat) : frOfWit w r 2225 = w.NF r 9 := by
  rfl

theorem at_2226 (w : Wit) (r : Nat) : frOfWit w r 2226 = w.NF r 10 := by
  rfl

theorem at_2227 (w : Wit) (r : Nat) : frOfWit w r 2227 = w.NF r 11 := by
  rfl

theorem at_2953 (w : Wit) (r : Nat) : frOfWit w r 2953 = w.ISACT r := by
  rfl

theorem at_2954 (w : Wit) (r : Nat) : frOfWit w r 2954 = w.DEL r := by
  rfl

theorem at_2955 (w : Wit) (r : Nat) : frOfWit w r 2955 = w.INS r := by
  rfl

theorem at_2963 (w : Wit) (r : Nat) : frOfWit w r 2963 = w.STXEW r := by
  rfl

theorem at_2966 (w : Wit) (r : Nat) : frOfWit w r 2966 = w.HASNEXT r := by
  rfl

theorem at_2969 (w : Wit) (r : Nat) : frOfWit w r 2969 = w.MAT r := by
  rfl

theorem at_2971 (w : Wit) (r : Nat) : frOfWit w r 2971 = w.W0F r 0 := by
  rfl

theorem at_2972 (w : Wit) (r : Nat) : frOfWit w r 2972 = w.W0F r 1 := by
  rfl

theorem at_2973 (w : Wit) (r : Nat) : frOfWit w r 2973 = w.W0F r 2 := by
  rfl

theorem at_2974 (w : Wit) (r : Nat) : frOfWit w r 2974 = w.W0F r 3 := by
  rfl

theorem at_2975 (w : Wit) (r : Nat) : frOfWit w r 2975 = w.W0F r 4 := by
  rfl

theorem at_2976 (w : Wit) (r : Nat) : frOfWit w r 2976 = w.W0F r 5 := by
  rfl

theorem at_3431 (w : Wit) (r : Nat) : frOfWit w r 3431 = w.CPERM r 0 := by
  rfl

theorem at_3432 (w : Wit) (r : Nat) : frOfWit w r 3432 = w.CPERM r 1 := by
  rfl

theorem at_3433 (w : Wit) (r : Nat) : frOfWit w r 3433 = w.CPERM r 2 := by
  rfl

theorem at_3434 (w : Wit) (r : Nat) : frOfWit w r 3434 = w.CPERM r 3 := by
  rfl

theorem at_3435 (w : Wit) (r : Nat) : frOfWit w r 3435 = w.CPERM r 4 := by
  rfl

theorem at_3436 (w : Wit) (r : Nat) : frOfWit w r 3436 = w.CPERM r 5 := by
  rfl

theorem at_3437 (w : Wit) (r : Nat) : frOfWit w r 3437 = w.CPERM r 6 := by
  rfl

theorem at_3438 (w : Wit) (r : Nat) : frOfWit w r 3438 = w.CPERM r 7 := by
  rfl

theorem at_3439 (w : Wit) (r : Nat) : frOfWit w r 3439 = w.CPERM r 8 := by
  rfl

theorem at_3440 (w : Wit) (r : Nat) : frOfWit w r 3440 = w.CPERM r 9 := by
  rfl

theorem at_3441 (w : Wit) (r : Nat) : frOfWit w r 3441 = w.CPERM r 10 := by
  rfl

theorem at_3442 (w : Wit) (r : Nat) : frOfWit w r 3442 = w.CPERM r 11 := by
  rfl

theorem at_3458 (w : Wit) (r : Nat) : frOfWit w r 3458 = w.SLO_SEG r := by
  rfl

theorem at_3662 (w : Wit) (r : Nat) : frOfWit w r 3662 = w.MEXP r 203 := by
  rfl

theorem at_3663 (w : Wit) (r : Nat) : frOfWit w r 3663 = w.MEXP r 204 := by
  rfl

theorem at_3664 (w : Wit) (r : Nat) : frOfWit w r 3664 = w.MEXP r 205 := by
  rfl

theorem at_3665 (w : Wit) (r : Nat) : frOfWit w r 3665 = w.MEXP r 206 := by
  rfl

theorem at_4374 (w : Wit) (r : Nat) : frOfWit w r 4374 = w.SLOCKW r := by
  rfl

theorem at_4375 (w : Wit) (r : Nat) : frOfWit w r 4375 = w.SRELW r := by
  rfl

theorem at_4376 (w : Wit) (r : Nat) : frOfWit w r 4376 = w.SREGW r := by
  rfl

theorem at_4378 (w : Wit) (r : Nat) : frOfWit w r 4378 = w.SLKTX r := by
  rfl

theorem at_4380 (w : Wit) (r : Nat) : frOfWit w r 4380 = w.SRGTX r := by
  rfl

theorem at_4608 (w : Wit) (r : Nat) : frOfWit w r 4608 = w.SCB2 r := by
  rfl

theorem at_5092 (w : Wit) (r : Nat) : frOfWit w r 5092 = w.BFN_PL r 0 := by
  rfl

theorem at_5093 (w : Wit) (r : Nat) : frOfWit w r 5093 = w.BFN_PL r 1 := by
  rfl

theorem at_5094 (w : Wit) (r : Nat) : frOfWit w r 5094 = w.BFN_PL r 2 := by
  rfl

theorem at_5095 (w : Wit) (r : Nat) : frOfWit w r 5095 = w.BFN_PL r 3 := by
  rfl

theorem at_5096 (w : Wit) (r : Nat) : frOfWit w r 5096 = w.BFN_PL r 4 := by
  rfl

theorem at_5097 (w : Wit) (r : Nat) : frOfWit w r 5097 = w.BFN_PL r 5 := by
  rfl

theorem at_5098 (w : Wit) (r : Nat) : frOfWit w r 5098 = w.BFN_PL r 6 := by
  rfl

theorem at_5099 (w : Wit) (r : Nat) : frOfWit w r 5099 = w.BFN_PL r 7 := by
  rfl

theorem at_5100 (w : Wit) (r : Nat) : frOfWit w r 5100 = w.BFN_PL r 8 := by
  rfl

theorem at_5101 (w : Wit) (r : Nat) : frOfWit w r 5101 = w.BFN_PL r 9 := by
  rfl

theorem at_5102 (w : Wit) (r : Nat) : frOfWit w r 5102 = w.BFN_PL r 10 := by
  rfl

theorem at_5103 (w : Wit) (r : Nat) : frOfWit w r 5103 = w.BFN_PL r 11 := by
  rfl

theorem at_5104 (w : Wit) (r : Nat) : frOfWit w r 5104 = w.BFN_PL r 12 := by
  rfl

theorem at_5105 (w : Wit) (r : Nat) : frOfWit w r 5105 = w.BFN_PL r 13 := by
  rfl

theorem at_5106 (w : Wit) (r : Nat) : frOfWit w r 5106 = w.BFN_PL r 14 := by
  rfl

theorem at_5107 (w : Wit) (r : Nat) : frOfWit w r 5107 = w.BFN_PL r 15 := by
  rfl

theorem at_5108 (w : Wit) (r : Nat) : frOfWit w r 5108 = w.BFN_PL r 16 := by
  rfl

theorem at_5109 (w : Wit) (r : Nat) : frOfWit w r 5109 = w.BFN_PL r 17 := by
  rfl

theorem at_5110 (w : Wit) (r : Nat) : frOfWit w r 5110 = w.BFN_PL r 18 := by
  rfl

theorem at_5111 (w : Wit) (r : Nat) : frOfWit w r 5111 = w.BFN_PL r 19 := by
  rfl

theorem at_5112 (w : Wit) (r : Nat) : frOfWit w r 5112 = w.BFN_PL r 20 := by
  rfl

theorem at_5113 (w : Wit) (r : Nat) : frOfWit w r 5113 = w.BFN_PL r 21 := by
  rfl

theorem at_5114 (w : Wit) (r : Nat) : frOfWit w r 5114 = w.BFN_PL r 22 := by
  rfl

theorem at_5115 (w : Wit) (r : Nat) : frOfWit w r 5115 = w.BFN_PL r 23 := by
  rfl

theorem at_5116 (w : Wit) (r : Nat) : frOfWit w r 5116 = w.BFN_PL r 24 := by
  rfl

theorem at_5117 (w : Wit) (r : Nat) : frOfWit w r 5117 = w.BFN_PL r 25 := by
  rfl

theorem at_5118 (w : Wit) (r : Nat) : frOfWit w r 5118 = w.BFN_PL r 26 := by
  rfl

theorem at_5119 (w : Wit) (r : Nat) : frOfWit w r 5119 = w.BFN_PL r 27 := by
  rfl

theorem at_5120 (w : Wit) (r : Nat) : frOfWit w r 5120 = w.BFN_PL r 28 := by
  rfl

theorem at_5121 (w : Wit) (r : Nat) : frOfWit w r 5121 = w.BFN_LD r 0 := by
  rfl

theorem at_5122 (w : Wit) (r : Nat) : frOfWit w r 5122 = w.BFN_LD r 1 := by
  rfl

theorem at_5123 (w : Wit) (r : Nat) : frOfWit w r 5123 = w.BFN_LD r 2 := by
  rfl

theorem at_5124 (w : Wit) (r : Nat) : frOfWit w r 5124 = w.BFN_LD r 3 := by
  rfl

theorem at_5125 (w : Wit) (r : Nat) : frOfWit w r 5125 = w.BFN_LD r 4 := by
  rfl

theorem at_5126 (w : Wit) (r : Nat) : frOfWit w r 5126 = w.BFN_LD r 5 := by
  rfl

theorem at_5127 (w : Wit) (r : Nat) : frOfWit w r 5127 = w.BFN_LD r 6 := by
  rfl

theorem at_5128 (w : Wit) (r : Nat) : frOfWit w r 5128 = w.BFN_LD r 7 := by
  rfl

theorem at_5129 (w : Wit) (r : Nat) : frOfWit w r 5129 = w.BFN_LD r 8 := by
  rfl

theorem at_5130 (w : Wit) (r : Nat) : frOfWit w r 5130 = w.BFN_LD r 9 := by
  rfl

theorem at_5131 (w : Wit) (r : Nat) : frOfWit w r 5131 = w.BFN_LD r 10 := by
  rfl

theorem at_5132 (w : Wit) (r : Nat) : frOfWit w r 5132 = w.BFN_LD r 11 := by
  rfl

theorem at_5133 (w : Wit) (r : Nat) : frOfWit w r 5133 = w.BFN_LD r 12 := by
  rfl

theorem at_5134 (w : Wit) (r : Nat) : frOfWit w r 5134 = w.BFN_LD r 13 := by
  rfl

theorem at_5389 (w : Wit) (r : Nat) : frOfWit w r 5389 = w.IDXLO_W r := by
  rfl

theorem at_5390 (w : Wit) (r : Nat) : frOfWit w r 5390 = w.IDXHI_W r := by
  rfl

theorem at_5391 (w : Wit) (r : Nat) : frOfWit w r 5391 = w.IDXLO r := by
  rfl

theorem at_5392 (w : Wit) (r : Nat) : frOfWit w r 5392 = w.IDXHI r := by
  rfl

theorem at_5421 (w : Wit) (r : Nat) : frOfWit w r 5421 = w.MWINV r := by
  rfl

theorem at_5422 (w : Wit) (r : Nat) : frOfWit w r 5422 = w.HOSTW r := by
  rfl

theorem at_5425 (w : Wit) (r : Nat) : frOfWit w r 5425 = w.FD_SEL r 0 := by
  rfl

theorem at_5426 (w : Wit) (r : Nat) : frOfWit w r 5426 = w.FD_SEL r 1 := by
  rfl

theorem at_5427 (w : Wit) (r : Nat) : frOfWit w r 5427 = w.FD_SEL r 2 := by
  rfl

theorem at_6062 (w : Wit) (r : Nat) : frOfWit w r 6062 = w.RELG_BITS r 0 := by
  rfl

theorem at_6063 (w : Wit) (r : Nat) : frOfWit w r 6063 = w.RELG_BITS r 1 := by
  rfl

theorem at_6064 (w : Wit) (r : Nat) : frOfWit w r 6064 = w.RELG_BITS r 2 := by
  rfl

theorem at_6065 (w : Wit) (r : Nat) : frOfWit w r 6065 = w.RELG_BITS r 3 := by
  rfl

theorem at_6066 (w : Wit) (r : Nat) : frOfWit w r 6066 = w.RELG_BITS r 4 := by
  rfl

theorem at_6067 (w : Wit) (r : Nat) : frOfWit w r 6067 = w.RELG_BITS r 5 := by
  rfl

theorem at_6068 (w : Wit) (r : Nat) : frOfWit w r 6068 = w.RELG_BITS r 6 := by
  rfl

theorem at_6069 (w : Wit) (r : Nat) : frOfWit w r 6069 = w.RELG_BITS r 7 := by
  rfl

theorem at_6070 (w : Wit) (r : Nat) : frOfWit w r 6070 = w.RELG_BITS r 8 := by
  rfl

theorem at_6071 (w : Wit) (r : Nat) : frOfWit w r 6071 = w.RELG_BITS r 9 := by
  rfl

theorem at_6072 (w : Wit) (r : Nat) : frOfWit w r 6072 = w.RELG_BITS r 10 := by
  rfl

theorem at_6073 (w : Wit) (r : Nat) : frOfWit w r 6073 = w.RELG_BITS r 11 := by
  rfl

theorem at_6074 (w : Wit) (r : Nat) : frOfWit w r 6074 = w.RELG_BITS r 12 := by
  rfl

theorem at_6075 (w : Wit) (r : Nat) : frOfWit w r 6075 = w.RELG_BITS r 13 := by
  rfl

theorem at_6076 (w : Wit) (r : Nat) : frOfWit w r 6076 = w.RELG_BITS r 14 := by
  rfl

theorem at_6077 (w : Wit) (r : Nat) : frOfWit w r 6077 = w.RELG_BITS r 15 := by
  rfl

theorem at_6078 (w : Wit) (r : Nat) : frOfWit w r 6078 = w.RELG_BITS r 16 := by
  rfl

theorem at_6079 (w : Wit) (r : Nat) : frOfWit w r 6079 = w.RELG_BITS r 17 := by
  rfl

theorem at_6080 (w : Wit) (r : Nat) : frOfWit w r 6080 = w.RELG_BITS r 18 := by
  rfl

theorem at_6081 (w : Wit) (r : Nat) : frOfWit w r 6081 = w.RELG_BITS r 19 := by
  rfl

theorem at_6082 (w : Wit) (r : Nat) : frOfWit w r 6082 = w.RELG_BITS r 20 := by
  rfl

theorem at_6083 (w : Wit) (r : Nat) : frOfWit w r 6083 = w.RELG_BITS r 21 := by
  rfl

theorem at_6084 (w : Wit) (r : Nat) : frOfWit w r 6084 = w.RELG_BITS r 22 := by
  rfl

theorem at_6085 (w : Wit) (r : Nat) : frOfWit w r 6085 = w.RELG_BITS r 23 := by
  rfl

theorem at_6086 (w : Wit) (r : Nat) : frOfWit w r 6086 = w.RELG_BITS r 24 := by
  rfl

theorem at_6087 (w : Wit) (r : Nat) : frOfWit w r 6087 = w.RELG_BITS r 25 := by
  rfl

theorem at_6088 (w : Wit) (r : Nat) : frOfWit w r 6088 = w.RELG_BITS r 26 := by
  rfl

theorem at_6089 (w : Wit) (r : Nat) : frOfWit w r 6089 = w.RELG_BITS r 27 := by
  rfl

theorem at_6090 (w : Wit) (r : Nat) : frOfWit w r 6090 = w.RELG_BITS r 28 := by
  rfl

theorem at_6091 (w : Wit) (r : Nat) : frOfWit w r 6091 = w.RELG_BITS r 29 := by
  rfl

theorem at_6092 (w : Wit) (r : Nat) : frOfWit w r 6092 = w.RELG_BITS r 30 := by
  rfl

theorem at_6093 (w : Wit) (r : Nat) : frOfWit w r 6093 = w.RELG_BITS r 31 := by
  rfl

theorem at_6127 (w : Wit) (r : Nat) : frOfWit w r 6127 = w.RELFB r 0 := by
  rfl

theorem at_6128 (w : Wit) (r : Nat) : frOfWit w r 6128 = w.RELFB r 1 := by
  rfl

theorem at_6129 (w : Wit) (r : Nat) : frOfWit w r 6129 = w.RELFB r 2 := by
  rfl

theorem at_6130 (w : Wit) (r : Nat) : frOfWit w r 6130 = w.RELFB r 3 := by
  rfl

theorem at_6131 (w : Wit) (r : Nat) : frOfWit w r 6131 = w.RELFB r 4 := by
  rfl

theorem at_6132 (w : Wit) (r : Nat) : frOfWit w r 6132 = w.RELFB r 5 := by
  rfl

theorem at_6133 (w : Wit) (r : Nat) : frOfWit w r 6133 = w.RELFB r 6 := by
  rfl

theorem at_6134 (w : Wit) (r : Nat) : frOfWit w r 6134 = w.RELFB r 7 := by
  rfl

theorem at_6135 (w : Wit) (r : Nat) : frOfWit w r 6135 = w.RELFB r 8 := by
  rfl

theorem at_6136 (w : Wit) (r : Nat) : frOfWit w r 6136 = w.RELFB r 9 := by
  rfl

theorem at_6137 (w : Wit) (r : Nat) : frOfWit w r 6137 = w.RELFB r 10 := by
  rfl

theorem at_6138 (w : Wit) (r : Nat) : frOfWit w r 6138 = w.RELFB r 11 := by
  rfl

theorem at_6139 (w : Wit) (r : Nat) : frOfWit w r 6139 = w.RELFB r 12 := by
  rfl

theorem at_6140 (w : Wit) (r : Nat) : frOfWit w r 6140 = w.RELFB r 13 := by
  rfl

theorem at_6141 (w : Wit) (r : Nat) : frOfWit w r 6141 = w.RELFB r 14 := by
  rfl

theorem at_6142 (w : Wit) (r : Nat) : frOfWit w r 6142 = w.RELFB r 15 := by
  rfl

theorem at_6143 (w : Wit) (r : Nat) : frOfWit w r 6143 = w.RELFB r 16 := by
  rfl

theorem at_6144 (w : Wit) (r : Nat) : frOfWit w r 6144 = w.RELFB r 17 := by
  rfl

theorem at_6145 (w : Wit) (r : Nat) : frOfWit w r 6145 = w.RELFB r 18 := by
  rfl

theorem at_6146 (w : Wit) (r : Nat) : frOfWit w r 6146 = w.RELFB r 19 := by
  rfl

theorem at_6147 (w : Wit) (r : Nat) : frOfWit w r 6147 = w.RELFB r 20 := by
  rfl

theorem at_6148 (w : Wit) (r : Nat) : frOfWit w r 6148 = w.RELFB r 21 := by
  rfl

theorem at_6149 (w : Wit) (r : Nat) : frOfWit w r 6149 = w.RELFB r 22 := by
  rfl

theorem at_6150 (w : Wit) (r : Nat) : frOfWit w r 6150 = w.RELFB r 23 := by
  rfl

theorem at_6151 (w : Wit) (r : Nat) : frOfWit w r 6151 = w.RELFB r 24 := by
  rfl

theorem at_6152 (w : Wit) (r : Nat) : frOfWit w r 6152 = w.RELFB r 25 := by
  rfl

theorem at_6153 (w : Wit) (r : Nat) : frOfWit w r 6153 = w.RELFB r 26 := by
  rfl

theorem at_6154 (w : Wit) (r : Nat) : frOfWit w r 6154 = w.RELFB r 27 := by
  rfl

theorem at_6155 (w : Wit) (r : Nat) : frOfWit w r 6155 = w.RELFB r 28 := by
  rfl

theorem at_6156 (w : Wit) (r : Nat) : frOfWit w r 6156 = w.RELFB r 29 := by
  rfl

theorem at_6157 (w : Wit) (r : Nat) : frOfWit w r 6157 = w.RELFB r 30 := by
  rfl

theorem at_6158 (w : Wit) (r : Nat) : frOfWit w r 6158 = w.RELFB r 31 := by
  rfl

theorem at_6203 (w : Wit) (r : Nat) : frOfWit w r 6203 = w.MB_A0 r 0 := by
  rfl

theorem at_6204 (w : Wit) (r : Nat) : frOfWit w r 6204 = w.MB_A0 r 1 := by
  rfl

theorem at_6205 (w : Wit) (r : Nat) : frOfWit w r 6205 = w.MB_A0 r 2 := by
  rfl

theorem at_6206 (w : Wit) (r : Nat) : frOfWit w r 6206 = w.MB_A0 r 3 := by
  rfl

theorem at_6207 (w : Wit) (r : Nat) : frOfWit w r 6207 = w.MB_A0 r 4 := by
  rfl

theorem at_6208 (w : Wit) (r : Nat) : frOfWit w r 6208 = w.MB_A0 r 5 := by
  rfl

theorem at_6209 (w : Wit) (r : Nat) : frOfWit w r 6209 = w.MB_A0 r 6 := by
  rfl

theorem at_6210 (w : Wit) (r : Nat) : frOfWit w r 6210 = w.MB_A0 r 7 := by
  rfl

theorem at_6211 (w : Wit) (r : Nat) : frOfWit w r 6211 = w.MB_A0 r 8 := by
  rfl

theorem at_6212 (w : Wit) (r : Nat) : frOfWit w r 6212 = w.MB_A0 r 9 := by
  rfl

theorem at_6213 (w : Wit) (r : Nat) : frOfWit w r 6213 = w.MB_A0 r 10 := by
  rfl

theorem at_6214 (w : Wit) (r : Nat) : frOfWit w r 6214 = w.MB_A0 r 11 := by
  rfl

theorem at_6860 (w : Wit) (r : Nat) : frOfWit w r 6860 = w.MB_D0 r := by
  rfl

theorem at_6861 (w : Wit) (r : Nat) : frOfWit w r 6861 = w.MB_D1 r := by
  rfl

theorem at_6886 (w : Wit) (r : Nat) : frOfWit w r 6886 = w.MB_KPW r 0 := by
  rfl

theorem at_6887 (w : Wit) (r : Nat) : frOfWit w r 6887 = w.MB_KPW r 1 := by
  rfl

theorem at_6888 (w : Wit) (r : Nat) : frOfWit w r 6888 = w.MB_KPW r 2 := by
  rfl

theorem at_6889 (w : Wit) (r : Nat) : frOfWit w r 6889 = w.MB_KPW r 3 := by
  rfl

theorem at_6890 (w : Wit) (r : Nat) : frOfWit w r 6890 = w.MB_KPW r 4 := by
  rfl

theorem at_8005 (w : Wit) (r : Nat) : frOfWit w r 8005 = w.MB_IS_REAL r := by
  rfl

theorem at_8018 (w : Wit) (r : Nat) : frOfWit w r 8018 = w.XM_SIB r 0 := by
  rfl

theorem at_8019 (w : Wit) (r : Nat) : frOfWit w r 8019 = w.XM_SIB r 1 := by
  rfl

theorem at_8020 (w : Wit) (r : Nat) : frOfWit w r 8020 = w.XM_SIB r 2 := by
  rfl

theorem at_8021 (w : Wit) (r : Nat) : frOfWit w r 8021 = w.XM_SIB r 3 := by
  rfl

theorem at_8022 (w : Wit) (r : Nat) : frOfWit w r 8022 = w.XM_SIB r 4 := by
  rfl

theorem at_8023 (w : Wit) (r : Nat) : frOfWit w r 8023 = w.XM_SIB r 5 := by
  rfl

theorem at_8024 (w : Wit) (r : Nat) : frOfWit w r 8024 = w.XM_SIB r 6 := by
  rfl

theorem at_8025 (w : Wit) (r : Nat) : frOfWit w r 8025 = w.XM_SIB r 7 := by
  rfl

theorem at_8026 (w : Wit) (r : Nat) : frOfWit w r 8026 = w.XM_SIB r 8 := by
  rfl

theorem at_8027 (w : Wit) (r : Nat) : frOfWit w r 8027 = w.XM_SIB r 9 := by
  rfl

theorem at_8028 (w : Wit) (r : Nat) : frOfWit w r 8028 = w.XM_SIB r 10 := by
  rfl

theorem at_8029 (w : Wit) (r : Nat) : frOfWit w r 8029 = w.XM_SIB r 11 := by
  rfl

theorem at_8030 (w : Wit) (r : Nat) : frOfWit w r 8030 = w.XM_BIT r := by
  rfl

theorem at_8031 (w : Wit) (r : Nat) : frOfWit w r 8031 = w.XM_GIDX r := by
  rfl

theorem at_8032 (w : Wit) (r : Nat) : frOfWit w r 8032 = w.XM_PIDX r := by
  rfl

theorem at_8033 (w : Wit) (r : Nat) : frOfWit w r 8033 = w.XM_KPX r 0 := by
  rfl

theorem at_8034 (w : Wit) (r : Nat) : frOfWit w r 8034 = w.XM_KPX r 1 := by
  rfl

theorem at_8035 (w : Wit) (r : Nat) : frOfWit w r 8035 = w.XM_KPX r 2 := by
  rfl

theorem at_8036 (w : Wit) (r : Nat) : frOfWit w r 8036 = w.XM_KPX r 3 := by
  rfl

end Specie.Machines.WitnessInput
