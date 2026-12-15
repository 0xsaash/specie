import Specie.Machines.WorkUnique
import Specie.Machines.KoalaLift
import Specie.Machines.LemmasCore

/-!
Field-to-integer lift for work24.

The work24 lift steps (`WorkLift`, `WorkScan`, `WorkUnique`) run on `WorkSatZ`: the extracted gate
polynomials vanishing over the integers. The AIR checks them over KoalaBear, p = 2130706433.
This module shows that field satisfaction on a canonical trace implies integer satisfaction, under
one premise (`CanonW`: cells and public inputs are canonical representatives).
It is the modelling half only; that a verifying STARK proof yields such a trace is external.
The order is forced: booleanity gates lift by primality (the product can reach p^2), which makes
every column a bit; those bounds then let each value gate lift by size, |v| < p.
The scan-rail and carry booleanity gates, unneeded by the integer argument, are needed here.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Specie.Block.WorkFieldLift

open Specie.Trace
open Specie.Lift
open Specie.Extracted.WorkIndex
open Specie.Machines.WorkGates
open Specie.Machines.WorkNth
open Specie.Machines.WorkLift
open Specie.Machines.WorkScan


/-- Premise: every main cell and public input is a canonical field representative. -/
structure CanonW (t : Trace) : Prop where
  main : ∀ r c, c < 1892 → 0 ≤ t.main r c ∧ t.main r c < 2130706433
  pub : ∀ i, i < 272 → 0 ≤ t.pub_ i ∧ t.pub_ i < 2130706433


theorem satModP_at {t : Trace} (h : SatAllModP t allGates) {i : Nat} (hi : i < allGates.length) :
    SatModP t (nth allGates i) :=
  h _ (nth_mem allGates i hi)

theorem satModP_boolCol {t : Trace} (h : SatAllModP t allGates) {c : Nat} (hc : c < 1892) :
    SatModP t (boolCol c) := by
  refine satModP_at h (pos_lt boolColPos_bounded ?_)
  rw [boolColPos_length]; exact hc

theorem satModP_targetBit {t : Trace} (h : SatAllModP t allGates) {s : Nat} (hs : s < 256) :
    SatModP t (targetBit s) := by
  refine satModP_at h (pos_lt targetBitPos_bounded ?_)
  rw [targetBitPos_length]; exact hs

theorem satModP_workPiBind {t : Trace} (h : SatAllModP t allGates) {g : Nat} (hg : g < 16) :
    SatModP t (workPiBind g) := by
  refine satModP_at h (pos_lt workPiPos_bounded ?_)
  rw [workPiPos_length]; exact hg

theorem satModP_prodColumn {t : Trace} (h : SatAllModP t allGates) {k : Nat} (hk : k < 63) :
    SatModP t (prodColumn k) := by
  refine satModP_at h (pos_lt prodColPos_bounded ?_)
  rw [prodColPos_length]; exact hk

theorem satModP_scanDec {t : Trace} (h : SatAllModP t allGates) {s : Nat} (hs : s < 256) :
    SatModP t (scanDec s) := by
  refine satModP_at h (pos_lt scanDecPos_bounded ?_)
  rw [scanDecPos_length]; exact hs

theorem satModP_scanLtr {t : Trace} (h : SatAllModP t allGates) {s : Nat} (hs : s < 256) :
    SatModP t (scanLtr s) := by
  refine satModP_at h (pos_lt scanLtrPos_bounded ?_)
  rw [scanLtrPos_length]; exact hs

theorem satModP_scanBoundary {t : Trace} (h : SatAllModP t allGates) : SatModP t scanBoundary :=
  satModP_at h scanBoundaryPos_bounded


/-- The value of gate `g` at row `r` of trace `t`. -/
def valAt (t : Trace) (g : Gate) (r : Nat) : Int :=
  g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_
    (first r) (last t.T r) (trans t.T r)

/-- Vanishing mod p plus a magnitude bound below p at every row gives integer satisfaction. -/
theorem sat_of_modp {t : Trace} {g : Gate} (hm : SatModP t g)
    (hb : ∀ r, r < t.T → -2130706433 < valAt t g r ∧ valAt t g r < 2130706433) : Sat t g :=
  fun r hr => lift_small _ (hb r hr) (hm r hr)


theorem boolId_b0 {t : Trace} {r : Nat} :
    ∀ c, c < 256 → valAt t (boolCol c) r = t.main r c * (t.main r c - 1) := by
  intro c hc
  simp only [valAt, boolCol]
  interval_cases c <;>
    simp only [colBool_eq_0, colBool_eq_1, colBool_eq_2, colBool_eq_3, colBool_eq_4, colBool_eq_5, colBool_eq_6, colBool_eq_7,
      colBool_eq_8, colBool_eq_9, colBool_eq_10, colBool_eq_11, colBool_eq_12, colBool_eq_13, colBool_eq_14, colBool_eq_15,
      colBool_eq_16, colBool_eq_17, colBool_eq_18, colBool_eq_19, colBool_eq_20, colBool_eq_21, colBool_eq_22, colBool_eq_23,
      colBool_eq_24, colBool_eq_25, colBool_eq_26, colBool_eq_27, colBool_eq_28, colBool_eq_29, colBool_eq_30, colBool_eq_31,
      colBool_eq_32, colBool_eq_33, colBool_eq_34, colBool_eq_35, colBool_eq_36, colBool_eq_37, colBool_eq_38, colBool_eq_39,
      colBool_eq_40, colBool_eq_41, colBool_eq_42, colBool_eq_43, colBool_eq_44, colBool_eq_45, colBool_eq_46, colBool_eq_47,
      colBool_eq_48, colBool_eq_49, colBool_eq_50, colBool_eq_51, colBool_eq_52, colBool_eq_53, colBool_eq_54, colBool_eq_55,
      colBool_eq_56, colBool_eq_57, colBool_eq_58, colBool_eq_59, colBool_eq_60, colBool_eq_61, colBool_eq_62, colBool_eq_63,
      colBool_eq_64, colBool_eq_65, colBool_eq_66, colBool_eq_67, colBool_eq_68, colBool_eq_69, colBool_eq_70, colBool_eq_71,
      colBool_eq_72, colBool_eq_73, colBool_eq_74, colBool_eq_75, colBool_eq_76, colBool_eq_77, colBool_eq_78, colBool_eq_79,
      colBool_eq_80, colBool_eq_81, colBool_eq_82, colBool_eq_83, colBool_eq_84, colBool_eq_85, colBool_eq_86, colBool_eq_87,
      colBool_eq_88, colBool_eq_89, colBool_eq_90, colBool_eq_91, colBool_eq_92, colBool_eq_93, colBool_eq_94, colBool_eq_95,
      colBool_eq_96, colBool_eq_97, colBool_eq_98, colBool_eq_99, colBool_eq_100, colBool_eq_101, colBool_eq_102, colBool_eq_103,
      colBool_eq_104, colBool_eq_105, colBool_eq_106, colBool_eq_107, colBool_eq_108, colBool_eq_109, colBool_eq_110, colBool_eq_111,
      colBool_eq_112, colBool_eq_113, colBool_eq_114, colBool_eq_115, colBool_eq_116, colBool_eq_117, colBool_eq_118, colBool_eq_119,
      colBool_eq_120, colBool_eq_121, colBool_eq_122, colBool_eq_123, colBool_eq_124, colBool_eq_125, colBool_eq_126, colBool_eq_127,
      colBool_eq_128, colBool_eq_129, colBool_eq_130, colBool_eq_131, colBool_eq_132, colBool_eq_133, colBool_eq_134, colBool_eq_135,
      colBool_eq_136, colBool_eq_137, colBool_eq_138, colBool_eq_139, colBool_eq_140, colBool_eq_141, colBool_eq_142, colBool_eq_143,
      colBool_eq_144, colBool_eq_145, colBool_eq_146, colBool_eq_147, colBool_eq_148, colBool_eq_149, colBool_eq_150, colBool_eq_151,
      colBool_eq_152, colBool_eq_153, colBool_eq_154, colBool_eq_155, colBool_eq_156, colBool_eq_157, colBool_eq_158, colBool_eq_159,
      colBool_eq_160, colBool_eq_161, colBool_eq_162, colBool_eq_163, colBool_eq_164, colBool_eq_165, colBool_eq_166, colBool_eq_167,
      colBool_eq_168, colBool_eq_169, colBool_eq_170, colBool_eq_171, colBool_eq_172, colBool_eq_173, colBool_eq_174, colBool_eq_175,
      colBool_eq_176, colBool_eq_177, colBool_eq_178, colBool_eq_179, colBool_eq_180, colBool_eq_181, colBool_eq_182, colBool_eq_183,
      colBool_eq_184, colBool_eq_185, colBool_eq_186, colBool_eq_187, colBool_eq_188, colBool_eq_189, colBool_eq_190, colBool_eq_191,
      colBool_eq_192, colBool_eq_193, colBool_eq_194, colBool_eq_195, colBool_eq_196, colBool_eq_197, colBool_eq_198, colBool_eq_199,
      colBool_eq_200, colBool_eq_201, colBool_eq_202, colBool_eq_203, colBool_eq_204, colBool_eq_205, colBool_eq_206, colBool_eq_207,
      colBool_eq_208, colBool_eq_209, colBool_eq_210, colBool_eq_211, colBool_eq_212, colBool_eq_213, colBool_eq_214, colBool_eq_215,
      colBool_eq_216, colBool_eq_217, colBool_eq_218, colBool_eq_219, colBool_eq_220, colBool_eq_221, colBool_eq_222, colBool_eq_223,
      colBool_eq_224, colBool_eq_225, colBool_eq_226, colBool_eq_227, colBool_eq_228, colBool_eq_229, colBool_eq_230, colBool_eq_231,
      colBool_eq_232, colBool_eq_233, colBool_eq_234, colBool_eq_235, colBool_eq_236, colBool_eq_237, colBool_eq_238, colBool_eq_239,
      colBool_eq_240, colBool_eq_241, colBool_eq_242, colBool_eq_243, colBool_eq_244, colBool_eq_245, colBool_eq_246, colBool_eq_247,
      colBool_eq_248, colBool_eq_249, colBool_eq_250, colBool_eq_251, colBool_eq_252, colBool_eq_253, colBool_eq_254, colBool_eq_255]

theorem boolId_b1 {t : Trace} {r : Nat} :
    ∀ c, 256 ≤ c → c < 512 → valAt t (boolCol c) r = t.main r c * (t.main r c - 1) := by
  intro c hlo hhi
  simp only [valAt, boolCol]
  interval_cases c <;>
    simp only [colBool_eq_256, colBool_eq_257, colBool_eq_258, colBool_eq_259, colBool_eq_260, colBool_eq_261, colBool_eq_262, colBool_eq_263,
      colBool_eq_264, colBool_eq_265, colBool_eq_266, colBool_eq_267, colBool_eq_268, colBool_eq_269, colBool_eq_270, colBool_eq_271,
      colBool_eq_272, colBool_eq_273, colBool_eq_274, colBool_eq_275, colBool_eq_276, colBool_eq_277, colBool_eq_278, colBool_eq_279,
      colBool_eq_280, colBool_eq_281, colBool_eq_282, colBool_eq_283, colBool_eq_284, colBool_eq_285, colBool_eq_286, colBool_eq_287,
      colBool_eq_288, colBool_eq_289, colBool_eq_290, colBool_eq_291, colBool_eq_292, colBool_eq_293, colBool_eq_294, colBool_eq_295,
      colBool_eq_296, colBool_eq_297, colBool_eq_298, colBool_eq_299, colBool_eq_300, colBool_eq_301, colBool_eq_302, colBool_eq_303,
      colBool_eq_304, colBool_eq_305, colBool_eq_306, colBool_eq_307, colBool_eq_308, colBool_eq_309, colBool_eq_310, colBool_eq_311,
      colBool_eq_312, colBool_eq_313, colBool_eq_314, colBool_eq_315, colBool_eq_316, colBool_eq_317, colBool_eq_318, colBool_eq_319,
      colBool_eq_320, colBool_eq_321, colBool_eq_322, colBool_eq_323, colBool_eq_324, colBool_eq_325, colBool_eq_326, colBool_eq_327,
      colBool_eq_328, colBool_eq_329, colBool_eq_330, colBool_eq_331, colBool_eq_332, colBool_eq_333, colBool_eq_334, colBool_eq_335,
      colBool_eq_336, colBool_eq_337, colBool_eq_338, colBool_eq_339, colBool_eq_340, colBool_eq_341, colBool_eq_342, colBool_eq_343,
      colBool_eq_344, colBool_eq_345, colBool_eq_346, colBool_eq_347, colBool_eq_348, colBool_eq_349, colBool_eq_350, colBool_eq_351,
      colBool_eq_352, colBool_eq_353, colBool_eq_354, colBool_eq_355, colBool_eq_356, colBool_eq_357, colBool_eq_358, colBool_eq_359,
      colBool_eq_360, colBool_eq_361, colBool_eq_362, colBool_eq_363, colBool_eq_364, colBool_eq_365, colBool_eq_366, colBool_eq_367,
      colBool_eq_368, colBool_eq_369, colBool_eq_370, colBool_eq_371, colBool_eq_372, colBool_eq_373, colBool_eq_374, colBool_eq_375,
      colBool_eq_376, colBool_eq_377, colBool_eq_378, colBool_eq_379, colBool_eq_380, colBool_eq_381, colBool_eq_382, colBool_eq_383,
      colBool_eq_384, colBool_eq_385, colBool_eq_386, colBool_eq_387, colBool_eq_388, colBool_eq_389, colBool_eq_390, colBool_eq_391,
      colBool_eq_392, colBool_eq_393, colBool_eq_394, colBool_eq_395, colBool_eq_396, colBool_eq_397, colBool_eq_398, colBool_eq_399,
      colBool_eq_400, colBool_eq_401, colBool_eq_402, colBool_eq_403, colBool_eq_404, colBool_eq_405, colBool_eq_406, colBool_eq_407,
      colBool_eq_408, colBool_eq_409, colBool_eq_410, colBool_eq_411, colBool_eq_412, colBool_eq_413, colBool_eq_414, colBool_eq_415,
      colBool_eq_416, colBool_eq_417, colBool_eq_418, colBool_eq_419, colBool_eq_420, colBool_eq_421, colBool_eq_422, colBool_eq_423,
      colBool_eq_424, colBool_eq_425, colBool_eq_426, colBool_eq_427, colBool_eq_428, colBool_eq_429, colBool_eq_430, colBool_eq_431,
      colBool_eq_432, colBool_eq_433, colBool_eq_434, colBool_eq_435, colBool_eq_436, colBool_eq_437, colBool_eq_438, colBool_eq_439,
      colBool_eq_440, colBool_eq_441, colBool_eq_442, colBool_eq_443, colBool_eq_444, colBool_eq_445, colBool_eq_446, colBool_eq_447,
      colBool_eq_448, colBool_eq_449, colBool_eq_450, colBool_eq_451, colBool_eq_452, colBool_eq_453, colBool_eq_454, colBool_eq_455,
      colBool_eq_456, colBool_eq_457, colBool_eq_458, colBool_eq_459, colBool_eq_460, colBool_eq_461, colBool_eq_462, colBool_eq_463,
      colBool_eq_464, colBool_eq_465, colBool_eq_466, colBool_eq_467, colBool_eq_468, colBool_eq_469, colBool_eq_470, colBool_eq_471,
      colBool_eq_472, colBool_eq_473, colBool_eq_474, colBool_eq_475, colBool_eq_476, colBool_eq_477, colBool_eq_478, colBool_eq_479,
      colBool_eq_480, colBool_eq_481, colBool_eq_482, colBool_eq_483, colBool_eq_484, colBool_eq_485, colBool_eq_486, colBool_eq_487,
      colBool_eq_488, colBool_eq_489, colBool_eq_490, colBool_eq_491, colBool_eq_492, colBool_eq_493, colBool_eq_494, colBool_eq_495,
      colBool_eq_496, colBool_eq_497, colBool_eq_498, colBool_eq_499, colBool_eq_500, colBool_eq_501, colBool_eq_502, colBool_eq_503,
      colBool_eq_504, colBool_eq_505, colBool_eq_506, colBool_eq_507, colBool_eq_508, colBool_eq_509, colBool_eq_510, colBool_eq_511]

theorem boolId_b2 {t : Trace} {r : Nat} :
    ∀ c, 512 ≤ c → c < 768 → valAt t (boolCol c) r = t.main r c * (t.main r c - 1) := by
  intro c hlo hhi
  simp only [valAt, boolCol]
  interval_cases c <;>
    simp only [colBool_eq_512, colBool_eq_513, colBool_eq_514, colBool_eq_515, colBool_eq_516, colBool_eq_517, colBool_eq_518, colBool_eq_519,
      colBool_eq_520, colBool_eq_521, colBool_eq_522, colBool_eq_523, colBool_eq_524, colBool_eq_525, colBool_eq_526, colBool_eq_527,
      colBool_eq_528, colBool_eq_529, colBool_eq_530, colBool_eq_531, colBool_eq_532, colBool_eq_533, colBool_eq_534, colBool_eq_535,
      colBool_eq_536, colBool_eq_537, colBool_eq_538, colBool_eq_539, colBool_eq_540, colBool_eq_541, colBool_eq_542, colBool_eq_543,
      colBool_eq_544, colBool_eq_545, colBool_eq_546, colBool_eq_547, colBool_eq_548, colBool_eq_549, colBool_eq_550, colBool_eq_551,
      colBool_eq_552, colBool_eq_553, colBool_eq_554, colBool_eq_555, colBool_eq_556, colBool_eq_557, colBool_eq_558, colBool_eq_559,
      colBool_eq_560, colBool_eq_561, colBool_eq_562, colBool_eq_563, colBool_eq_564, colBool_eq_565, colBool_eq_566, colBool_eq_567,
      colBool_eq_568, colBool_eq_569, colBool_eq_570, colBool_eq_571, colBool_eq_572, colBool_eq_573, colBool_eq_574, colBool_eq_575,
      colBool_eq_576, colBool_eq_577, colBool_eq_578, colBool_eq_579, colBool_eq_580, colBool_eq_581, colBool_eq_582, colBool_eq_583,
      colBool_eq_584, colBool_eq_585, colBool_eq_586, colBool_eq_587, colBool_eq_588, colBool_eq_589, colBool_eq_590, colBool_eq_591,
      colBool_eq_592, colBool_eq_593, colBool_eq_594, colBool_eq_595, colBool_eq_596, colBool_eq_597, colBool_eq_598, colBool_eq_599,
      colBool_eq_600, colBool_eq_601, colBool_eq_602, colBool_eq_603, colBool_eq_604, colBool_eq_605, colBool_eq_606, colBool_eq_607,
      colBool_eq_608, colBool_eq_609, colBool_eq_610, colBool_eq_611, colBool_eq_612, colBool_eq_613, colBool_eq_614, colBool_eq_615,
      colBool_eq_616, colBool_eq_617, colBool_eq_618, colBool_eq_619, colBool_eq_620, colBool_eq_621, colBool_eq_622, colBool_eq_623,
      colBool_eq_624, colBool_eq_625, colBool_eq_626, colBool_eq_627, colBool_eq_628, colBool_eq_629, colBool_eq_630, colBool_eq_631,
      colBool_eq_632, colBool_eq_633, colBool_eq_634, colBool_eq_635, colBool_eq_636, colBool_eq_637, colBool_eq_638, colBool_eq_639,
      colBool_eq_640, colBool_eq_641, colBool_eq_642, colBool_eq_643, colBool_eq_644, colBool_eq_645, colBool_eq_646, colBool_eq_647,
      colBool_eq_648, colBool_eq_649, colBool_eq_650, colBool_eq_651, colBool_eq_652, colBool_eq_653, colBool_eq_654, colBool_eq_655,
      colBool_eq_656, colBool_eq_657, colBool_eq_658, colBool_eq_659, colBool_eq_660, colBool_eq_661, colBool_eq_662, colBool_eq_663,
      colBool_eq_664, colBool_eq_665, colBool_eq_666, colBool_eq_667, colBool_eq_668, colBool_eq_669, colBool_eq_670, colBool_eq_671,
      colBool_eq_672, colBool_eq_673, colBool_eq_674, colBool_eq_675, colBool_eq_676, colBool_eq_677, colBool_eq_678, colBool_eq_679,
      colBool_eq_680, colBool_eq_681, colBool_eq_682, colBool_eq_683, colBool_eq_684, colBool_eq_685, colBool_eq_686, colBool_eq_687,
      colBool_eq_688, colBool_eq_689, colBool_eq_690, colBool_eq_691, colBool_eq_692, colBool_eq_693, colBool_eq_694, colBool_eq_695,
      colBool_eq_696, colBool_eq_697, colBool_eq_698, colBool_eq_699, colBool_eq_700, colBool_eq_701, colBool_eq_702, colBool_eq_703,
      colBool_eq_704, colBool_eq_705, colBool_eq_706, colBool_eq_707, colBool_eq_708, colBool_eq_709, colBool_eq_710, colBool_eq_711,
      colBool_eq_712, colBool_eq_713, colBool_eq_714, colBool_eq_715, colBool_eq_716, colBool_eq_717, colBool_eq_718, colBool_eq_719,
      colBool_eq_720, colBool_eq_721, colBool_eq_722, colBool_eq_723, colBool_eq_724, colBool_eq_725, colBool_eq_726, colBool_eq_727,
      colBool_eq_728, colBool_eq_729, colBool_eq_730, colBool_eq_731, colBool_eq_732, colBool_eq_733, colBool_eq_734, colBool_eq_735,
      colBool_eq_736, colBool_eq_737, colBool_eq_738, colBool_eq_739, colBool_eq_740, colBool_eq_741, colBool_eq_742, colBool_eq_743,
      colBool_eq_744, colBool_eq_745, colBool_eq_746, colBool_eq_747, colBool_eq_748, colBool_eq_749, colBool_eq_750, colBool_eq_751,
      colBool_eq_752, colBool_eq_753, colBool_eq_754, colBool_eq_755, colBool_eq_756, colBool_eq_757, colBool_eq_758, colBool_eq_759,
      colBool_eq_760, colBool_eq_761, colBool_eq_762, colBool_eq_763, colBool_eq_764, colBool_eq_765, colBool_eq_766, colBool_eq_767]

theorem boolId_b3 {t : Trace} {r : Nat} :
    ∀ c, 768 ≤ c → c < 1024 → valAt t (boolCol c) r = t.main r c * (t.main r c - 1) := by
  intro c hlo hhi
  simp only [valAt, boolCol]
  interval_cases c <;>
    simp only [colBool_eq_768, colBool_eq_769, colBool_eq_770, colBool_eq_771, colBool_eq_772, colBool_eq_773, colBool_eq_774, colBool_eq_775,
      colBool_eq_776, colBool_eq_777, colBool_eq_778, colBool_eq_779, colBool_eq_780, colBool_eq_781, colBool_eq_782, colBool_eq_783,
      colBool_eq_784, colBool_eq_785, colBool_eq_786, colBool_eq_787, colBool_eq_788, colBool_eq_789, colBool_eq_790, colBool_eq_791,
      colBool_eq_792, colBool_eq_793, colBool_eq_794, colBool_eq_795, colBool_eq_796, colBool_eq_797, colBool_eq_798, colBool_eq_799,
      colBool_eq_800, colBool_eq_801, colBool_eq_802, colBool_eq_803, colBool_eq_804, colBool_eq_805, colBool_eq_806, colBool_eq_807,
      colBool_eq_808, colBool_eq_809, colBool_eq_810, colBool_eq_811, colBool_eq_812, colBool_eq_813, colBool_eq_814, colBool_eq_815,
      colBool_eq_816, colBool_eq_817, colBool_eq_818, colBool_eq_819, colBool_eq_820, colBool_eq_821, colBool_eq_822, colBool_eq_823,
      colBool_eq_824, colBool_eq_825, colBool_eq_826, colBool_eq_827, colBool_eq_828, colBool_eq_829, colBool_eq_830, colBool_eq_831,
      colBool_eq_832, colBool_eq_833, colBool_eq_834, colBool_eq_835, colBool_eq_836, colBool_eq_837, colBool_eq_838, colBool_eq_839,
      colBool_eq_840, colBool_eq_841, colBool_eq_842, colBool_eq_843, colBool_eq_844, colBool_eq_845, colBool_eq_846, colBool_eq_847,
      colBool_eq_848, colBool_eq_849, colBool_eq_850, colBool_eq_851, colBool_eq_852, colBool_eq_853, colBool_eq_854, colBool_eq_855,
      colBool_eq_856, colBool_eq_857, colBool_eq_858, colBool_eq_859, colBool_eq_860, colBool_eq_861, colBool_eq_862, colBool_eq_863,
      colBool_eq_864, colBool_eq_865, colBool_eq_866, colBool_eq_867, colBool_eq_868, colBool_eq_869, colBool_eq_870, colBool_eq_871,
      colBool_eq_872, colBool_eq_873, colBool_eq_874, colBool_eq_875, colBool_eq_876, colBool_eq_877, colBool_eq_878, colBool_eq_879,
      colBool_eq_880, colBool_eq_881, colBool_eq_882, colBool_eq_883, colBool_eq_884, colBool_eq_885, colBool_eq_886, colBool_eq_887,
      colBool_eq_888, colBool_eq_889, colBool_eq_890, colBool_eq_891, colBool_eq_892, colBool_eq_893, colBool_eq_894, colBool_eq_895,
      colBool_eq_896, colBool_eq_897, colBool_eq_898, colBool_eq_899, colBool_eq_900, colBool_eq_901, colBool_eq_902, colBool_eq_903,
      colBool_eq_904, colBool_eq_905, colBool_eq_906, colBool_eq_907, colBool_eq_908, colBool_eq_909, colBool_eq_910, colBool_eq_911,
      colBool_eq_912, colBool_eq_913, colBool_eq_914, colBool_eq_915, colBool_eq_916, colBool_eq_917, colBool_eq_918, colBool_eq_919,
      colBool_eq_920, colBool_eq_921, colBool_eq_922, colBool_eq_923, colBool_eq_924, colBool_eq_925, colBool_eq_926, colBool_eq_927,
      colBool_eq_928, colBool_eq_929, colBool_eq_930, colBool_eq_931, colBool_eq_932, colBool_eq_933, colBool_eq_934, colBool_eq_935,
      colBool_eq_936, colBool_eq_937, colBool_eq_938, colBool_eq_939, colBool_eq_940, colBool_eq_941, colBool_eq_942, colBool_eq_943,
      colBool_eq_944, colBool_eq_945, colBool_eq_946, colBool_eq_947, colBool_eq_948, colBool_eq_949, colBool_eq_950, colBool_eq_951,
      colBool_eq_952, colBool_eq_953, colBool_eq_954, colBool_eq_955, colBool_eq_956, colBool_eq_957, colBool_eq_958, colBool_eq_959,
      colBool_eq_960, colBool_eq_961, colBool_eq_962, colBool_eq_963, colBool_eq_964, colBool_eq_965, colBool_eq_966, colBool_eq_967,
      colBool_eq_968, colBool_eq_969, colBool_eq_970, colBool_eq_971, colBool_eq_972, colBool_eq_973, colBool_eq_974, colBool_eq_975,
      colBool_eq_976, colBool_eq_977, colBool_eq_978, colBool_eq_979, colBool_eq_980, colBool_eq_981, colBool_eq_982, colBool_eq_983,
      colBool_eq_984, colBool_eq_985, colBool_eq_986, colBool_eq_987, colBool_eq_988, colBool_eq_989, colBool_eq_990, colBool_eq_991,
      colBool_eq_992, colBool_eq_993, colBool_eq_994, colBool_eq_995, colBool_eq_996, colBool_eq_997, colBool_eq_998, colBool_eq_999,
      colBool_eq_1000, colBool_eq_1001, colBool_eq_1002, colBool_eq_1003, colBool_eq_1004, colBool_eq_1005, colBool_eq_1006, colBool_eq_1007,
      colBool_eq_1008, colBool_eq_1009, colBool_eq_1010, colBool_eq_1011, colBool_eq_1012, colBool_eq_1013, colBool_eq_1014, colBool_eq_1015,
      colBool_eq_1016, colBool_eq_1017, colBool_eq_1018, colBool_eq_1019, colBool_eq_1020, colBool_eq_1021, colBool_eq_1022, colBool_eq_1023]

theorem boolId_b4 {t : Trace} {r : Nat} :
    ∀ c, 1024 ≤ c → c < 1280 → valAt t (boolCol c) r = t.main r c * (t.main r c - 1) := by
  intro c hlo hhi
  simp only [valAt, boolCol]
  interval_cases c <;>
    simp only [colBool_eq_1024, colBool_eq_1025, colBool_eq_1026, colBool_eq_1027, colBool_eq_1028, colBool_eq_1029, colBool_eq_1030, colBool_eq_1031,
      colBool_eq_1032, colBool_eq_1033, colBool_eq_1034, colBool_eq_1035, colBool_eq_1036, colBool_eq_1037, colBool_eq_1038, colBool_eq_1039,
      colBool_eq_1040, colBool_eq_1041, colBool_eq_1042, colBool_eq_1043, colBool_eq_1044, colBool_eq_1045, colBool_eq_1046, colBool_eq_1047,
      colBool_eq_1048, colBool_eq_1049, colBool_eq_1050, colBool_eq_1051, colBool_eq_1052, colBool_eq_1053, colBool_eq_1054, colBool_eq_1055,
      colBool_eq_1056, colBool_eq_1057, colBool_eq_1058, colBool_eq_1059, colBool_eq_1060, colBool_eq_1061, colBool_eq_1062, colBool_eq_1063,
      colBool_eq_1064, colBool_eq_1065, colBool_eq_1066, colBool_eq_1067, colBool_eq_1068, colBool_eq_1069, colBool_eq_1070, colBool_eq_1071,
      colBool_eq_1072, colBool_eq_1073, colBool_eq_1074, colBool_eq_1075, colBool_eq_1076, colBool_eq_1077, colBool_eq_1078, colBool_eq_1079,
      colBool_eq_1080, colBool_eq_1081, colBool_eq_1082, colBool_eq_1083, colBool_eq_1084, colBool_eq_1085, colBool_eq_1086, colBool_eq_1087,
      colBool_eq_1088, colBool_eq_1089, colBool_eq_1090, colBool_eq_1091, colBool_eq_1092, colBool_eq_1093, colBool_eq_1094, colBool_eq_1095,
      colBool_eq_1096, colBool_eq_1097, colBool_eq_1098, colBool_eq_1099, colBool_eq_1100, colBool_eq_1101, colBool_eq_1102, colBool_eq_1103,
      colBool_eq_1104, colBool_eq_1105, colBool_eq_1106, colBool_eq_1107, colBool_eq_1108, colBool_eq_1109, colBool_eq_1110, colBool_eq_1111,
      colBool_eq_1112, colBool_eq_1113, colBool_eq_1114, colBool_eq_1115, colBool_eq_1116, colBool_eq_1117, colBool_eq_1118, colBool_eq_1119,
      colBool_eq_1120, colBool_eq_1121, colBool_eq_1122, colBool_eq_1123, colBool_eq_1124, colBool_eq_1125, colBool_eq_1126, colBool_eq_1127,
      colBool_eq_1128, colBool_eq_1129, colBool_eq_1130, colBool_eq_1131, colBool_eq_1132, colBool_eq_1133, colBool_eq_1134, colBool_eq_1135,
      colBool_eq_1136, colBool_eq_1137, colBool_eq_1138, colBool_eq_1139, colBool_eq_1140, colBool_eq_1141, colBool_eq_1142, colBool_eq_1143,
      colBool_eq_1144, colBool_eq_1145, colBool_eq_1146, colBool_eq_1147, colBool_eq_1148, colBool_eq_1149, colBool_eq_1150, colBool_eq_1151,
      colBool_eq_1152, colBool_eq_1153, colBool_eq_1154, colBool_eq_1155, colBool_eq_1156, colBool_eq_1157, colBool_eq_1158, colBool_eq_1159,
      colBool_eq_1160, colBool_eq_1161, colBool_eq_1162, colBool_eq_1163, colBool_eq_1164, colBool_eq_1165, colBool_eq_1166, colBool_eq_1167,
      colBool_eq_1168, colBool_eq_1169, colBool_eq_1170, colBool_eq_1171, colBool_eq_1172, colBool_eq_1173, colBool_eq_1174, colBool_eq_1175,
      colBool_eq_1176, colBool_eq_1177, colBool_eq_1178, colBool_eq_1179, colBool_eq_1180, colBool_eq_1181, colBool_eq_1182, colBool_eq_1183,
      colBool_eq_1184, colBool_eq_1185, colBool_eq_1186, colBool_eq_1187, colBool_eq_1188, colBool_eq_1189, colBool_eq_1190, colBool_eq_1191,
      colBool_eq_1192, colBool_eq_1193, colBool_eq_1194, colBool_eq_1195, colBool_eq_1196, colBool_eq_1197, colBool_eq_1198, colBool_eq_1199,
      colBool_eq_1200, colBool_eq_1201, colBool_eq_1202, colBool_eq_1203, colBool_eq_1204, colBool_eq_1205, colBool_eq_1206, colBool_eq_1207,
      colBool_eq_1208, colBool_eq_1209, colBool_eq_1210, colBool_eq_1211, colBool_eq_1212, colBool_eq_1213, colBool_eq_1214, colBool_eq_1215,
      colBool_eq_1216, colBool_eq_1217, colBool_eq_1218, colBool_eq_1219, colBool_eq_1220, colBool_eq_1221, colBool_eq_1222, colBool_eq_1223,
      colBool_eq_1224, colBool_eq_1225, colBool_eq_1226, colBool_eq_1227, colBool_eq_1228, colBool_eq_1229, colBool_eq_1230, colBool_eq_1231,
      colBool_eq_1232, colBool_eq_1233, colBool_eq_1234, colBool_eq_1235, colBool_eq_1236, colBool_eq_1237, colBool_eq_1238, colBool_eq_1239,
      colBool_eq_1240, colBool_eq_1241, colBool_eq_1242, colBool_eq_1243, colBool_eq_1244, colBool_eq_1245, colBool_eq_1246, colBool_eq_1247,
      colBool_eq_1248, colBool_eq_1249, colBool_eq_1250, colBool_eq_1251, colBool_eq_1252, colBool_eq_1253, colBool_eq_1254, colBool_eq_1255,
      colBool_eq_1256, colBool_eq_1257, colBool_eq_1258, colBool_eq_1259, colBool_eq_1260, colBool_eq_1261, colBool_eq_1262, colBool_eq_1263,
      colBool_eq_1264, colBool_eq_1265, colBool_eq_1266, colBool_eq_1267, colBool_eq_1268, colBool_eq_1269, colBool_eq_1270, colBool_eq_1271,
      colBool_eq_1272, colBool_eq_1273, colBool_eq_1274, colBool_eq_1275, colBool_eq_1276, colBool_eq_1277, colBool_eq_1278, colBool_eq_1279]

theorem boolId_b5 {t : Trace} {r : Nat} :
    ∀ c, 1280 ≤ c → c < 1536 → valAt t (boolCol c) r = t.main r c * (t.main r c - 1) := by
  intro c hlo hhi
  simp only [valAt, boolCol]
  interval_cases c <;>
    simp only [colBool_eq_1280, colBool_eq_1281, colBool_eq_1282, colBool_eq_1283, colBool_eq_1284, colBool_eq_1285, colBool_eq_1286, colBool_eq_1287,
      colBool_eq_1288, colBool_eq_1289, colBool_eq_1290, colBool_eq_1291, colBool_eq_1292, colBool_eq_1293, colBool_eq_1294, colBool_eq_1295,
      colBool_eq_1296, colBool_eq_1297, colBool_eq_1298, colBool_eq_1299, colBool_eq_1300, colBool_eq_1301, colBool_eq_1302, colBool_eq_1303,
      colBool_eq_1304, colBool_eq_1305, colBool_eq_1306, colBool_eq_1307, colBool_eq_1308, colBool_eq_1309, colBool_eq_1310, colBool_eq_1311,
      colBool_eq_1312, colBool_eq_1313, colBool_eq_1314, colBool_eq_1315, colBool_eq_1316, colBool_eq_1317, colBool_eq_1318, colBool_eq_1319,
      colBool_eq_1320, colBool_eq_1321, colBool_eq_1322, colBool_eq_1323, colBool_eq_1324, colBool_eq_1325, colBool_eq_1326, colBool_eq_1327,
      colBool_eq_1328, colBool_eq_1329, colBool_eq_1330, colBool_eq_1331, colBool_eq_1332, colBool_eq_1333, colBool_eq_1334, colBool_eq_1335,
      colBool_eq_1336, colBool_eq_1337, colBool_eq_1338, colBool_eq_1339, colBool_eq_1340, colBool_eq_1341, colBool_eq_1342, colBool_eq_1343,
      colBool_eq_1344, colBool_eq_1345, colBool_eq_1346, colBool_eq_1347, colBool_eq_1348, colBool_eq_1349, colBool_eq_1350, colBool_eq_1351,
      colBool_eq_1352, colBool_eq_1353, colBool_eq_1354, colBool_eq_1355, colBool_eq_1356, colBool_eq_1357, colBool_eq_1358, colBool_eq_1359,
      colBool_eq_1360, colBool_eq_1361, colBool_eq_1362, colBool_eq_1363, colBool_eq_1364, colBool_eq_1365, colBool_eq_1366, colBool_eq_1367,
      colBool_eq_1368, colBool_eq_1369, colBool_eq_1370, colBool_eq_1371, colBool_eq_1372, colBool_eq_1373, colBool_eq_1374, colBool_eq_1375,
      colBool_eq_1376, colBool_eq_1377, colBool_eq_1378, colBool_eq_1379, colBool_eq_1380, colBool_eq_1381, colBool_eq_1382, colBool_eq_1383,
      colBool_eq_1384, colBool_eq_1385, colBool_eq_1386, colBool_eq_1387, colBool_eq_1388, colBool_eq_1389, colBool_eq_1390, colBool_eq_1391,
      colBool_eq_1392, colBool_eq_1393, colBool_eq_1394, colBool_eq_1395, colBool_eq_1396, colBool_eq_1397, colBool_eq_1398, colBool_eq_1399,
      colBool_eq_1400, colBool_eq_1401, colBool_eq_1402, colBool_eq_1403, colBool_eq_1404, colBool_eq_1405, colBool_eq_1406, colBool_eq_1407,
      colBool_eq_1408, colBool_eq_1409, colBool_eq_1410, colBool_eq_1411, colBool_eq_1412, colBool_eq_1413, colBool_eq_1414, colBool_eq_1415,
      colBool_eq_1416, colBool_eq_1417, colBool_eq_1418, colBool_eq_1419, colBool_eq_1420, colBool_eq_1421, colBool_eq_1422, colBool_eq_1423,
      colBool_eq_1424, colBool_eq_1425, colBool_eq_1426, colBool_eq_1427, colBool_eq_1428, colBool_eq_1429, colBool_eq_1430, colBool_eq_1431,
      colBool_eq_1432, colBool_eq_1433, colBool_eq_1434, colBool_eq_1435, colBool_eq_1436, colBool_eq_1437, colBool_eq_1438, colBool_eq_1439,
      colBool_eq_1440, colBool_eq_1441, colBool_eq_1442, colBool_eq_1443, colBool_eq_1444, colBool_eq_1445, colBool_eq_1446, colBool_eq_1447,
      colBool_eq_1448, colBool_eq_1449, colBool_eq_1450, colBool_eq_1451, colBool_eq_1452, colBool_eq_1453, colBool_eq_1454, colBool_eq_1455,
      colBool_eq_1456, colBool_eq_1457, colBool_eq_1458, colBool_eq_1459, colBool_eq_1460, colBool_eq_1461, colBool_eq_1462, colBool_eq_1463,
      colBool_eq_1464, colBool_eq_1465, colBool_eq_1466, colBool_eq_1467, colBool_eq_1468, colBool_eq_1469, colBool_eq_1470, colBool_eq_1471,
      colBool_eq_1472, colBool_eq_1473, colBool_eq_1474, colBool_eq_1475, colBool_eq_1476, colBool_eq_1477, colBool_eq_1478, colBool_eq_1479,
      colBool_eq_1480, colBool_eq_1481, colBool_eq_1482, colBool_eq_1483, colBool_eq_1484, colBool_eq_1485, colBool_eq_1486, colBool_eq_1487,
      colBool_eq_1488, colBool_eq_1489, colBool_eq_1490, colBool_eq_1491, colBool_eq_1492, colBool_eq_1493, colBool_eq_1494, colBool_eq_1495,
      colBool_eq_1496, colBool_eq_1497, colBool_eq_1498, colBool_eq_1499, colBool_eq_1500, colBool_eq_1501, colBool_eq_1502, colBool_eq_1503,
      colBool_eq_1504, colBool_eq_1505, colBool_eq_1506, colBool_eq_1507, colBool_eq_1508, colBool_eq_1509, colBool_eq_1510, colBool_eq_1511,
      colBool_eq_1512, colBool_eq_1513, colBool_eq_1514, colBool_eq_1515, colBool_eq_1516, colBool_eq_1517, colBool_eq_1518, colBool_eq_1519,
      colBool_eq_1520, colBool_eq_1521, colBool_eq_1522, colBool_eq_1523, colBool_eq_1524, colBool_eq_1525, colBool_eq_1526, colBool_eq_1527,
      colBool_eq_1528, colBool_eq_1529, colBool_eq_1530, colBool_eq_1531, colBool_eq_1532, colBool_eq_1533, colBool_eq_1534, colBool_eq_1535]

theorem boolId_b6 {t : Trace} {r : Nat} :
    ∀ c, 1536 ≤ c → c < 1792 → valAt t (boolCol c) r = t.main r c * (t.main r c - 1) := by
  intro c hlo hhi
  simp only [valAt, boolCol]
  interval_cases c <;>
    simp only [colBool_eq_1536, colBool_eq_1537, colBool_eq_1538, colBool_eq_1539, colBool_eq_1540, colBool_eq_1541, colBool_eq_1542, colBool_eq_1543,
      colBool_eq_1544, colBool_eq_1545, colBool_eq_1546, colBool_eq_1547, colBool_eq_1548, colBool_eq_1549, colBool_eq_1550, colBool_eq_1551,
      colBool_eq_1552, colBool_eq_1553, colBool_eq_1554, colBool_eq_1555, colBool_eq_1556, colBool_eq_1557, colBool_eq_1558, colBool_eq_1559,
      colBool_eq_1560, colBool_eq_1561, colBool_eq_1562, colBool_eq_1563, colBool_eq_1564, colBool_eq_1565, colBool_eq_1566, colBool_eq_1567,
      colBool_eq_1568, colBool_eq_1569, colBool_eq_1570, colBool_eq_1571, colBool_eq_1572, colBool_eq_1573, colBool_eq_1574, colBool_eq_1575,
      colBool_eq_1576, colBool_eq_1577, colBool_eq_1578, colBool_eq_1579, colBool_eq_1580, colBool_eq_1581, colBool_eq_1582, colBool_eq_1583,
      colBool_eq_1584, colBool_eq_1585, colBool_eq_1586, colBool_eq_1587, colBool_eq_1588, colBool_eq_1589, colBool_eq_1590, colBool_eq_1591,
      colBool_eq_1592, colBool_eq_1593, colBool_eq_1594, colBool_eq_1595, colBool_eq_1596, colBool_eq_1597, colBool_eq_1598, colBool_eq_1599,
      colBool_eq_1600, colBool_eq_1601, colBool_eq_1602, colBool_eq_1603, colBool_eq_1604, colBool_eq_1605, colBool_eq_1606, colBool_eq_1607,
      colBool_eq_1608, colBool_eq_1609, colBool_eq_1610, colBool_eq_1611, colBool_eq_1612, colBool_eq_1613, colBool_eq_1614, colBool_eq_1615,
      colBool_eq_1616, colBool_eq_1617, colBool_eq_1618, colBool_eq_1619, colBool_eq_1620, colBool_eq_1621, colBool_eq_1622, colBool_eq_1623,
      colBool_eq_1624, colBool_eq_1625, colBool_eq_1626, colBool_eq_1627, colBool_eq_1628, colBool_eq_1629, colBool_eq_1630, colBool_eq_1631,
      colBool_eq_1632, colBool_eq_1633, colBool_eq_1634, colBool_eq_1635, colBool_eq_1636, colBool_eq_1637, colBool_eq_1638, colBool_eq_1639,
      colBool_eq_1640, colBool_eq_1641, colBool_eq_1642, colBool_eq_1643, colBool_eq_1644, colBool_eq_1645, colBool_eq_1646, colBool_eq_1647,
      colBool_eq_1648, colBool_eq_1649, colBool_eq_1650, colBool_eq_1651, colBool_eq_1652, colBool_eq_1653, colBool_eq_1654, colBool_eq_1655,
      colBool_eq_1656, colBool_eq_1657, colBool_eq_1658, colBool_eq_1659, colBool_eq_1660, colBool_eq_1661, colBool_eq_1662, colBool_eq_1663,
      colBool_eq_1664, colBool_eq_1665, colBool_eq_1666, colBool_eq_1667, colBool_eq_1668, colBool_eq_1669, colBool_eq_1670, colBool_eq_1671,
      colBool_eq_1672, colBool_eq_1673, colBool_eq_1674, colBool_eq_1675, colBool_eq_1676, colBool_eq_1677, colBool_eq_1678, colBool_eq_1679,
      colBool_eq_1680, colBool_eq_1681, colBool_eq_1682, colBool_eq_1683, colBool_eq_1684, colBool_eq_1685, colBool_eq_1686, colBool_eq_1687,
      colBool_eq_1688, colBool_eq_1689, colBool_eq_1690, colBool_eq_1691, colBool_eq_1692, colBool_eq_1693, colBool_eq_1694, colBool_eq_1695,
      colBool_eq_1696, colBool_eq_1697, colBool_eq_1698, colBool_eq_1699, colBool_eq_1700, colBool_eq_1701, colBool_eq_1702, colBool_eq_1703,
      colBool_eq_1704, colBool_eq_1705, colBool_eq_1706, colBool_eq_1707, colBool_eq_1708, colBool_eq_1709, colBool_eq_1710, colBool_eq_1711,
      colBool_eq_1712, colBool_eq_1713, colBool_eq_1714, colBool_eq_1715, colBool_eq_1716, colBool_eq_1717, colBool_eq_1718, colBool_eq_1719,
      colBool_eq_1720, colBool_eq_1721, colBool_eq_1722, colBool_eq_1723, colBool_eq_1724, colBool_eq_1725, colBool_eq_1726, colBool_eq_1727,
      colBool_eq_1728, colBool_eq_1729, colBool_eq_1730, colBool_eq_1731, colBool_eq_1732, colBool_eq_1733, colBool_eq_1734, colBool_eq_1735,
      colBool_eq_1736, colBool_eq_1737, colBool_eq_1738, colBool_eq_1739, colBool_eq_1740, colBool_eq_1741, colBool_eq_1742, colBool_eq_1743,
      colBool_eq_1744, colBool_eq_1745, colBool_eq_1746, colBool_eq_1747, colBool_eq_1748, colBool_eq_1749, colBool_eq_1750, colBool_eq_1751,
      colBool_eq_1752, colBool_eq_1753, colBool_eq_1754, colBool_eq_1755, colBool_eq_1756, colBool_eq_1757, colBool_eq_1758, colBool_eq_1759,
      colBool_eq_1760, colBool_eq_1761, colBool_eq_1762, colBool_eq_1763, colBool_eq_1764, colBool_eq_1765, colBool_eq_1766, colBool_eq_1767,
      colBool_eq_1768, colBool_eq_1769, colBool_eq_1770, colBool_eq_1771, colBool_eq_1772, colBool_eq_1773, colBool_eq_1774, colBool_eq_1775,
      colBool_eq_1776, colBool_eq_1777, colBool_eq_1778, colBool_eq_1779, colBool_eq_1780, colBool_eq_1781, colBool_eq_1782, colBool_eq_1783,
      colBool_eq_1784, colBool_eq_1785, colBool_eq_1786, colBool_eq_1787, colBool_eq_1788, colBool_eq_1789, colBool_eq_1790, colBool_eq_1791]

theorem boolId_b7 {t : Trace} {r : Nat} :
    ∀ c, 1792 ≤ c → c < 1892 → valAt t (boolCol c) r = t.main r c * (t.main r c - 1) := by
  intro c hlo hhi
  simp only [valAt, boolCol]
  interval_cases c <;>
    simp only [colBool_eq_1792, colBool_eq_1793, colBool_eq_1794, colBool_eq_1795, colBool_eq_1796, colBool_eq_1797, colBool_eq_1798, colBool_eq_1799,
      colBool_eq_1800, colBool_eq_1801, colBool_eq_1802, colBool_eq_1803, colBool_eq_1804, colBool_eq_1805, colBool_eq_1806, colBool_eq_1807,
      colBool_eq_1808, colBool_eq_1809, colBool_eq_1810, colBool_eq_1811, colBool_eq_1812, colBool_eq_1813, colBool_eq_1814, colBool_eq_1815,
      colBool_eq_1816, colBool_eq_1817, colBool_eq_1818, colBool_eq_1819, colBool_eq_1820, colBool_eq_1821, colBool_eq_1822, colBool_eq_1823,
      colBool_eq_1824, colBool_eq_1825, colBool_eq_1826, colBool_eq_1827, colBool_eq_1828, colBool_eq_1829, colBool_eq_1830, colBool_eq_1831,
      colBool_eq_1832, colBool_eq_1833, colBool_eq_1834, colBool_eq_1835, colBool_eq_1836, colBool_eq_1837, colBool_eq_1838, colBool_eq_1839,
      colBool_eq_1840, colBool_eq_1841, colBool_eq_1842, colBool_eq_1843, colBool_eq_1844, colBool_eq_1845, colBool_eq_1846, colBool_eq_1847,
      colBool_eq_1848, colBool_eq_1849, colBool_eq_1850, colBool_eq_1851, colBool_eq_1852, colBool_eq_1853, colBool_eq_1854, colBool_eq_1855,
      colBool_eq_1856, colBool_eq_1857, colBool_eq_1858, colBool_eq_1859, colBool_eq_1860, colBool_eq_1861, colBool_eq_1862, colBool_eq_1863,
      colBool_eq_1864, colBool_eq_1865, colBool_eq_1866, colBool_eq_1867, colBool_eq_1868, colBool_eq_1869, colBool_eq_1870, colBool_eq_1871,
      colBool_eq_1872, colBool_eq_1873, colBool_eq_1874, colBool_eq_1875, colBool_eq_1876, colBool_eq_1877, colBool_eq_1878, colBool_eq_1879,
      colBool_eq_1880, colBool_eq_1881, colBool_eq_1882, colBool_eq_1883, colBool_eq_1884, colBool_eq_1885, colBool_eq_1886, colBool_eq_1887,
      colBool_eq_1888, colBool_eq_1889, colBool_eq_1890, colBool_eq_1891]

/-- The booleanity gate's value is x*(x-1) at each of the 1892 main columns. -/
theorem boolCol_id {t : Trace} {r : Nat} :
    ∀ c, c < 1892 → valAt t (boolCol c) r = t.main r c * (t.main r c - 1) := by
  intro c hc
  by_cases h0 : c < 256
  · exact boolId_b0 c h0
  by_cases h1 : c < 512
  · exact boolId_b1 c (by omega) h1
  by_cases h2 : c < 768
  · exact boolId_b2 c (by omega) h2
  by_cases h3 : c < 1024
  · exact boolId_b3 c (by omega) h3
  by_cases h4 : c < 1280
  · exact boolId_b4 c (by omega) h4
  by_cases h5 : c < 1536
  · exact boolId_b5 c (by omega) h5
  by_cases h6 : c < 1792
  · exact boolId_b6 c (by omega) h6
  exact boolId_b7 c (by omega) (by omega)


/-- The same identity for the 256 target public inputs. -/
theorem targetBit_id {t : Trace} {r : Nat} :
    ∀ s, s < 256 → valAt t (targetBit s) r = t.pub_ s * (t.pub_ s - 1) := by
  intro s hs
  simp only [valAt, targetBit]
  interval_cases s <;>
    simp only [tbitG, tbitBool_eq_0, tbitBool_eq_1, tbitBool_eq_2, tbitBool_eq_3, tbitBool_eq_4, tbitBool_eq_5, tbitBool_eq_6, tbitBool_eq_7,
      tbitBool_eq_8, tbitBool_eq_9, tbitBool_eq_10, tbitBool_eq_11, tbitBool_eq_12, tbitBool_eq_13, tbitBool_eq_14, tbitBool_eq_15,
      tbitBool_eq_16, tbitBool_eq_17, tbitBool_eq_18, tbitBool_eq_19, tbitBool_eq_20, tbitBool_eq_21, tbitBool_eq_22, tbitBool_eq_23,
      tbitBool_eq_24, tbitBool_eq_25, tbitBool_eq_26, tbitBool_eq_27, tbitBool_eq_28, tbitBool_eq_29, tbitBool_eq_30, tbitBool_eq_31,
      tbitBool_eq_32, tbitBool_eq_33, tbitBool_eq_34, tbitBool_eq_35, tbitBool_eq_36, tbitBool_eq_37, tbitBool_eq_38, tbitBool_eq_39,
      tbitBool_eq_40, tbitBool_eq_41, tbitBool_eq_42, tbitBool_eq_43, tbitBool_eq_44, tbitBool_eq_45, tbitBool_eq_46, tbitBool_eq_47,
      tbitBool_eq_48, tbitBool_eq_49, tbitBool_eq_50, tbitBool_eq_51, tbitBool_eq_52, tbitBool_eq_53, tbitBool_eq_54, tbitBool_eq_55,
      tbitBool_eq_56, tbitBool_eq_57, tbitBool_eq_58, tbitBool_eq_59, tbitBool_eq_60, tbitBool_eq_61, tbitBool_eq_62, tbitBool_eq_63,
      tbitBool_eq_64, tbitBool_eq_65, tbitBool_eq_66, tbitBool_eq_67, tbitBool_eq_68, tbitBool_eq_69, tbitBool_eq_70, tbitBool_eq_71,
      tbitBool_eq_72, tbitBool_eq_73, tbitBool_eq_74, tbitBool_eq_75, tbitBool_eq_76, tbitBool_eq_77, tbitBool_eq_78, tbitBool_eq_79,
      tbitBool_eq_80, tbitBool_eq_81, tbitBool_eq_82, tbitBool_eq_83, tbitBool_eq_84, tbitBool_eq_85, tbitBool_eq_86, tbitBool_eq_87,
      tbitBool_eq_88, tbitBool_eq_89, tbitBool_eq_90, tbitBool_eq_91, tbitBool_eq_92, tbitBool_eq_93, tbitBool_eq_94, tbitBool_eq_95,
      tbitBool_eq_96, tbitBool_eq_97, tbitBool_eq_98, tbitBool_eq_99, tbitBool_eq_100, tbitBool_eq_101, tbitBool_eq_102, tbitBool_eq_103,
      tbitBool_eq_104, tbitBool_eq_105, tbitBool_eq_106, tbitBool_eq_107, tbitBool_eq_108, tbitBool_eq_109, tbitBool_eq_110, tbitBool_eq_111,
      tbitBool_eq_112, tbitBool_eq_113, tbitBool_eq_114, tbitBool_eq_115, tbitBool_eq_116, tbitBool_eq_117, tbitBool_eq_118, tbitBool_eq_119,
      tbitBool_eq_120, tbitBool_eq_121, tbitBool_eq_122, tbitBool_eq_123, tbitBool_eq_124, tbitBool_eq_125, tbitBool_eq_126, tbitBool_eq_127,
      tbitBool_eq_128, tbitBool_eq_129, tbitBool_eq_130, tbitBool_eq_131, tbitBool_eq_132, tbitBool_eq_133, tbitBool_eq_134, tbitBool_eq_135,
      tbitBool_eq_136, tbitBool_eq_137, tbitBool_eq_138, tbitBool_eq_139, tbitBool_eq_140, tbitBool_eq_141, tbitBool_eq_142, tbitBool_eq_143,
      tbitBool_eq_144, tbitBool_eq_145, tbitBool_eq_146, tbitBool_eq_147, tbitBool_eq_148, tbitBool_eq_149, tbitBool_eq_150, tbitBool_eq_151,
      tbitBool_eq_152, tbitBool_eq_153, tbitBool_eq_154, tbitBool_eq_155, tbitBool_eq_156, tbitBool_eq_157, tbitBool_eq_158, tbitBool_eq_159,
      tbitBool_eq_160, tbitBool_eq_161, tbitBool_eq_162, tbitBool_eq_163, tbitBool_eq_164, tbitBool_eq_165, tbitBool_eq_166, tbitBool_eq_167,
      tbitBool_eq_168, tbitBool_eq_169, tbitBool_eq_170, tbitBool_eq_171, tbitBool_eq_172, tbitBool_eq_173, tbitBool_eq_174, tbitBool_eq_175,
      tbitBool_eq_176, tbitBool_eq_177, tbitBool_eq_178, tbitBool_eq_179, tbitBool_eq_180, tbitBool_eq_181, tbitBool_eq_182, tbitBool_eq_183,
      tbitBool_eq_184, tbitBool_eq_185, tbitBool_eq_186, tbitBool_eq_187, tbitBool_eq_188, tbitBool_eq_189, tbitBool_eq_190, tbitBool_eq_191,
      tbitBool_eq_192, tbitBool_eq_193, tbitBool_eq_194, tbitBool_eq_195, tbitBool_eq_196, tbitBool_eq_197, tbitBool_eq_198, tbitBool_eq_199,
      tbitBool_eq_200, tbitBool_eq_201, tbitBool_eq_202, tbitBool_eq_203, tbitBool_eq_204, tbitBool_eq_205, tbitBool_eq_206, tbitBool_eq_207,
      tbitBool_eq_208, tbitBool_eq_209, tbitBool_eq_210, tbitBool_eq_211, tbitBool_eq_212, tbitBool_eq_213, tbitBool_eq_214, tbitBool_eq_215,
      tbitBool_eq_216, tbitBool_eq_217, tbitBool_eq_218, tbitBool_eq_219, tbitBool_eq_220, tbitBool_eq_221, tbitBool_eq_222, tbitBool_eq_223,
      tbitBool_eq_224, tbitBool_eq_225, tbitBool_eq_226, tbitBool_eq_227, tbitBool_eq_228, tbitBool_eq_229, tbitBool_eq_230, tbitBool_eq_231,
      tbitBool_eq_232, tbitBool_eq_233, tbitBool_eq_234, tbitBool_eq_235, tbitBool_eq_236, tbitBool_eq_237, tbitBool_eq_238, tbitBool_eq_239,
      tbitBool_eq_240, tbitBool_eq_241, tbitBool_eq_242, tbitBool_eq_243, tbitBool_eq_244, tbitBool_eq_245, tbitBool_eq_246, tbitBool_eq_247,
      tbitBool_eq_248, tbitBool_eq_249, tbitBool_eq_250, tbitBool_eq_251, tbitBool_eq_252, tbitBool_eq_253, tbitBool_eq_254, tbitBool_eq_255]

/-- Every main column is a bit, by primality. -/
theorem main_bits {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ c, c < 1892 → t.main r c = 0 ∨ t.main r c = 1 := by
  intro c hc
  have hz := satModP_boolCol h hc r hr
  rw [show (boolCol c (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_
      (first r) (last t.T r) (trans t.T r)) = valAt t (boolCol c) r from rfl, boolCol_id c hc] at hz
  exact Specie.Machines.LemmasCore.bool_of (lift_bool0 _ (C.main r c hc) hz)

/-- Every target public input is a bit. -/
theorem pub_bits {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → t.pub_ s = 0 ∨ t.pub_ s = 1 := by
  intro s hs
  have hz := satModP_targetBit h hs r hr
  rw [show (targetBit s (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_
      (first r) (last t.T r) (trans t.T r)) = valAt t (targetBit s) r from rfl, targetBit_id s hs] at hz
  exact Specie.Machines.LemmasCore.bool_of (lift_bool0 _ (C.pub s (by omega)) hz)


theorem wbyte_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ i, i < 32 → 0 ≤ wbyteG (t.main r) i ∧ wbyteG (t.main r) i ≤ 255 :=
  fun i hi => wbyte_bounds (fun b hb => bit_le _ (main_bits C h hr (8 * i + b) (by omega)))

theorem rbyte_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ i, i < 32 → 0 ≤ rbyteG (t.main r) i ∧ rbyteG (t.main r) i ≤ 255 :=
  fun i hi => rbyte_bounds (fun b hb => bit_le _ (main_bits C h hr (256 + 8 * i + b) (by omega)))

theorem tbyte_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ j, j < 32 → 0 ≤ tbyteG t.pub_ j ∧ tbyteG t.pub_ j ≤ 255 :=
  fun j hj => tbyte_bounds (fun b hb => bit_le _ (pub_bits C h hr (8 * (31 - j) + b) (by omega)))

/-- The 14-bit carry columns lie in [0, 16383]. -/
theorem carry_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ k, k < 62 → 0 ≤ carryG (t.main r) k ∧ carryG (t.main r) k ≤ 16383 :=
  fun k hk => carry_bounds (fun b hb => bit_le _ (main_bits C h hr (512 + 14 * k + b) (by omega)))

/-- The scan `dec` rail columns are bits. -/
theorem dec_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → 0 ≤ decG (t.main r) s ∧ decG (t.main r) s ≤ 1 :=
  fun s hs => bit_le _ (main_bits C h hr (1380 + s) (by omega))

theorem ltr_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → 0 ≤ ltrG (t.main r) s ∧ ltrG (t.main r) s ≤ 1 :=
  fun s hs => bit_le _ (main_bits C h hr (1636 + s) (by omega))

theorem rbit_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → 0 ≤ rbitG (t.main r) s ∧ rbitG (t.main r) s ≤ 1 :=
  fun s hs => bit_le _ (main_bits C h hr (256 + 8 * (31 - s / 8) + (7 - s % 8)) (by omega))

theorem tbit_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → 0 ≤ tbitG t.pub_ s ∧ tbitG t.pub_ s ≤ 1 :=
  fun s hs => bit_le _ (pub_bits C h hr s hs)

/-- The `dec` rail entering a step is a bit. -/
theorem prevDec_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → 0 ≤ prevDecG (t.main r) s ∧ prevDecG (t.main r) s ≤ 1 := by
  intro s hs
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · simp only [prevDecG]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    rw [prevDec_succ]; exact dec_rangeF C h hr m (by omega)

theorem prevLtr_rangeF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → 0 ≤ prevLtrG (t.main r) s ∧ prevLtrG (t.main r) s ≤ 1 := by
  intro s hs
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · simp only [prevLtrG]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    rw [prevLtr_succ]; exact ltr_rangeF C h hr m (by omega)


theorem scanDec_val {t : Trace} {r : Nat} :
    ∀ s, s < 256 → valAt t (scanDec s) r = scanDecPoly (t.main r) t.pub_ s := by
  intro s hs
  simp only [valAt, scanDec]
  interval_cases s <;>
    simp only [scanDec_eq_0, scanDec_eq_1, scanDec_eq_2, scanDec_eq_3, scanDec_eq_4, scanDec_eq_5, scanDec_eq_6, scanDec_eq_7,
      scanDec_eq_8, scanDec_eq_9, scanDec_eq_10, scanDec_eq_11, scanDec_eq_12, scanDec_eq_13, scanDec_eq_14, scanDec_eq_15,
      scanDec_eq_16, scanDec_eq_17, scanDec_eq_18, scanDec_eq_19, scanDec_eq_20, scanDec_eq_21, scanDec_eq_22, scanDec_eq_23,
      scanDec_eq_24, scanDec_eq_25, scanDec_eq_26, scanDec_eq_27, scanDec_eq_28, scanDec_eq_29, scanDec_eq_30, scanDec_eq_31,
      scanDec_eq_32, scanDec_eq_33, scanDec_eq_34, scanDec_eq_35, scanDec_eq_36, scanDec_eq_37, scanDec_eq_38, scanDec_eq_39,
      scanDec_eq_40, scanDec_eq_41, scanDec_eq_42, scanDec_eq_43, scanDec_eq_44, scanDec_eq_45, scanDec_eq_46, scanDec_eq_47,
      scanDec_eq_48, scanDec_eq_49, scanDec_eq_50, scanDec_eq_51, scanDec_eq_52, scanDec_eq_53, scanDec_eq_54, scanDec_eq_55,
      scanDec_eq_56, scanDec_eq_57, scanDec_eq_58, scanDec_eq_59, scanDec_eq_60, scanDec_eq_61, scanDec_eq_62, scanDec_eq_63,
      scanDec_eq_64, scanDec_eq_65, scanDec_eq_66, scanDec_eq_67, scanDec_eq_68, scanDec_eq_69, scanDec_eq_70, scanDec_eq_71,
      scanDec_eq_72, scanDec_eq_73, scanDec_eq_74, scanDec_eq_75, scanDec_eq_76, scanDec_eq_77, scanDec_eq_78, scanDec_eq_79,
      scanDec_eq_80, scanDec_eq_81, scanDec_eq_82, scanDec_eq_83, scanDec_eq_84, scanDec_eq_85, scanDec_eq_86, scanDec_eq_87,
      scanDec_eq_88, scanDec_eq_89, scanDec_eq_90, scanDec_eq_91, scanDec_eq_92, scanDec_eq_93, scanDec_eq_94, scanDec_eq_95,
      scanDec_eq_96, scanDec_eq_97, scanDec_eq_98, scanDec_eq_99, scanDec_eq_100, scanDec_eq_101, scanDec_eq_102, scanDec_eq_103,
      scanDec_eq_104, scanDec_eq_105, scanDec_eq_106, scanDec_eq_107, scanDec_eq_108, scanDec_eq_109, scanDec_eq_110, scanDec_eq_111,
      scanDec_eq_112, scanDec_eq_113, scanDec_eq_114, scanDec_eq_115, scanDec_eq_116, scanDec_eq_117, scanDec_eq_118, scanDec_eq_119,
      scanDec_eq_120, scanDec_eq_121, scanDec_eq_122, scanDec_eq_123, scanDec_eq_124, scanDec_eq_125, scanDec_eq_126, scanDec_eq_127,
      scanDec_eq_128, scanDec_eq_129, scanDec_eq_130, scanDec_eq_131, scanDec_eq_132, scanDec_eq_133, scanDec_eq_134, scanDec_eq_135,
      scanDec_eq_136, scanDec_eq_137, scanDec_eq_138, scanDec_eq_139, scanDec_eq_140, scanDec_eq_141, scanDec_eq_142, scanDec_eq_143,
      scanDec_eq_144, scanDec_eq_145, scanDec_eq_146, scanDec_eq_147, scanDec_eq_148, scanDec_eq_149, scanDec_eq_150, scanDec_eq_151,
      scanDec_eq_152, scanDec_eq_153, scanDec_eq_154, scanDec_eq_155, scanDec_eq_156, scanDec_eq_157, scanDec_eq_158, scanDec_eq_159,
      scanDec_eq_160, scanDec_eq_161, scanDec_eq_162, scanDec_eq_163, scanDec_eq_164, scanDec_eq_165, scanDec_eq_166, scanDec_eq_167,
      scanDec_eq_168, scanDec_eq_169, scanDec_eq_170, scanDec_eq_171, scanDec_eq_172, scanDec_eq_173, scanDec_eq_174, scanDec_eq_175,
      scanDec_eq_176, scanDec_eq_177, scanDec_eq_178, scanDec_eq_179, scanDec_eq_180, scanDec_eq_181, scanDec_eq_182, scanDec_eq_183,
      scanDec_eq_184, scanDec_eq_185, scanDec_eq_186, scanDec_eq_187, scanDec_eq_188, scanDec_eq_189, scanDec_eq_190, scanDec_eq_191,
      scanDec_eq_192, scanDec_eq_193, scanDec_eq_194, scanDec_eq_195, scanDec_eq_196, scanDec_eq_197, scanDec_eq_198, scanDec_eq_199,
      scanDec_eq_200, scanDec_eq_201, scanDec_eq_202, scanDec_eq_203, scanDec_eq_204, scanDec_eq_205, scanDec_eq_206, scanDec_eq_207,
      scanDec_eq_208, scanDec_eq_209, scanDec_eq_210, scanDec_eq_211, scanDec_eq_212, scanDec_eq_213, scanDec_eq_214, scanDec_eq_215,
      scanDec_eq_216, scanDec_eq_217, scanDec_eq_218, scanDec_eq_219, scanDec_eq_220, scanDec_eq_221, scanDec_eq_222, scanDec_eq_223,
      scanDec_eq_224, scanDec_eq_225, scanDec_eq_226, scanDec_eq_227, scanDec_eq_228, scanDec_eq_229, scanDec_eq_230, scanDec_eq_231,
      scanDec_eq_232, scanDec_eq_233, scanDec_eq_234, scanDec_eq_235, scanDec_eq_236, scanDec_eq_237, scanDec_eq_238, scanDec_eq_239,
      scanDec_eq_240, scanDec_eq_241, scanDec_eq_242, scanDec_eq_243, scanDec_eq_244, scanDec_eq_245, scanDec_eq_246, scanDec_eq_247,
      scanDec_eq_248, scanDec_eq_249, scanDec_eq_250, scanDec_eq_251, scanDec_eq_252, scanDec_eq_253, scanDec_eq_254, scanDec_eq_255]

theorem scanLtr_val {t : Trace} {r : Nat} :
    ∀ s, s < 256 → valAt t (scanLtr s) r = scanLtrPoly (t.main r) t.pub_ s := by
  intro s hs
  simp only [valAt, scanLtr]
  interval_cases s <;>
    simp only [scanLtr_eq_0, scanLtr_eq_1, scanLtr_eq_2, scanLtr_eq_3, scanLtr_eq_4, scanLtr_eq_5, scanLtr_eq_6, scanLtr_eq_7,
      scanLtr_eq_8, scanLtr_eq_9, scanLtr_eq_10, scanLtr_eq_11, scanLtr_eq_12, scanLtr_eq_13, scanLtr_eq_14, scanLtr_eq_15,
      scanLtr_eq_16, scanLtr_eq_17, scanLtr_eq_18, scanLtr_eq_19, scanLtr_eq_20, scanLtr_eq_21, scanLtr_eq_22, scanLtr_eq_23,
      scanLtr_eq_24, scanLtr_eq_25, scanLtr_eq_26, scanLtr_eq_27, scanLtr_eq_28, scanLtr_eq_29, scanLtr_eq_30, scanLtr_eq_31,
      scanLtr_eq_32, scanLtr_eq_33, scanLtr_eq_34, scanLtr_eq_35, scanLtr_eq_36, scanLtr_eq_37, scanLtr_eq_38, scanLtr_eq_39,
      scanLtr_eq_40, scanLtr_eq_41, scanLtr_eq_42, scanLtr_eq_43, scanLtr_eq_44, scanLtr_eq_45, scanLtr_eq_46, scanLtr_eq_47,
      scanLtr_eq_48, scanLtr_eq_49, scanLtr_eq_50, scanLtr_eq_51, scanLtr_eq_52, scanLtr_eq_53, scanLtr_eq_54, scanLtr_eq_55,
      scanLtr_eq_56, scanLtr_eq_57, scanLtr_eq_58, scanLtr_eq_59, scanLtr_eq_60, scanLtr_eq_61, scanLtr_eq_62, scanLtr_eq_63,
      scanLtr_eq_64, scanLtr_eq_65, scanLtr_eq_66, scanLtr_eq_67, scanLtr_eq_68, scanLtr_eq_69, scanLtr_eq_70, scanLtr_eq_71,
      scanLtr_eq_72, scanLtr_eq_73, scanLtr_eq_74, scanLtr_eq_75, scanLtr_eq_76, scanLtr_eq_77, scanLtr_eq_78, scanLtr_eq_79,
      scanLtr_eq_80, scanLtr_eq_81, scanLtr_eq_82, scanLtr_eq_83, scanLtr_eq_84, scanLtr_eq_85, scanLtr_eq_86, scanLtr_eq_87,
      scanLtr_eq_88, scanLtr_eq_89, scanLtr_eq_90, scanLtr_eq_91, scanLtr_eq_92, scanLtr_eq_93, scanLtr_eq_94, scanLtr_eq_95,
      scanLtr_eq_96, scanLtr_eq_97, scanLtr_eq_98, scanLtr_eq_99, scanLtr_eq_100, scanLtr_eq_101, scanLtr_eq_102, scanLtr_eq_103,
      scanLtr_eq_104, scanLtr_eq_105, scanLtr_eq_106, scanLtr_eq_107, scanLtr_eq_108, scanLtr_eq_109, scanLtr_eq_110, scanLtr_eq_111,
      scanLtr_eq_112, scanLtr_eq_113, scanLtr_eq_114, scanLtr_eq_115, scanLtr_eq_116, scanLtr_eq_117, scanLtr_eq_118, scanLtr_eq_119,
      scanLtr_eq_120, scanLtr_eq_121, scanLtr_eq_122, scanLtr_eq_123, scanLtr_eq_124, scanLtr_eq_125, scanLtr_eq_126, scanLtr_eq_127,
      scanLtr_eq_128, scanLtr_eq_129, scanLtr_eq_130, scanLtr_eq_131, scanLtr_eq_132, scanLtr_eq_133, scanLtr_eq_134, scanLtr_eq_135,
      scanLtr_eq_136, scanLtr_eq_137, scanLtr_eq_138, scanLtr_eq_139, scanLtr_eq_140, scanLtr_eq_141, scanLtr_eq_142, scanLtr_eq_143,
      scanLtr_eq_144, scanLtr_eq_145, scanLtr_eq_146, scanLtr_eq_147, scanLtr_eq_148, scanLtr_eq_149, scanLtr_eq_150, scanLtr_eq_151,
      scanLtr_eq_152, scanLtr_eq_153, scanLtr_eq_154, scanLtr_eq_155, scanLtr_eq_156, scanLtr_eq_157, scanLtr_eq_158, scanLtr_eq_159,
      scanLtr_eq_160, scanLtr_eq_161, scanLtr_eq_162, scanLtr_eq_163, scanLtr_eq_164, scanLtr_eq_165, scanLtr_eq_166, scanLtr_eq_167,
      scanLtr_eq_168, scanLtr_eq_169, scanLtr_eq_170, scanLtr_eq_171, scanLtr_eq_172, scanLtr_eq_173, scanLtr_eq_174, scanLtr_eq_175,
      scanLtr_eq_176, scanLtr_eq_177, scanLtr_eq_178, scanLtr_eq_179, scanLtr_eq_180, scanLtr_eq_181, scanLtr_eq_182, scanLtr_eq_183,
      scanLtr_eq_184, scanLtr_eq_185, scanLtr_eq_186, scanLtr_eq_187, scanLtr_eq_188, scanLtr_eq_189, scanLtr_eq_190, scanLtr_eq_191,
      scanLtr_eq_192, scanLtr_eq_193, scanLtr_eq_194, scanLtr_eq_195, scanLtr_eq_196, scanLtr_eq_197, scanLtr_eq_198, scanLtr_eq_199,
      scanLtr_eq_200, scanLtr_eq_201, scanLtr_eq_202, scanLtr_eq_203, scanLtr_eq_204, scanLtr_eq_205, scanLtr_eq_206, scanLtr_eq_207,
      scanLtr_eq_208, scanLtr_eq_209, scanLtr_eq_210, scanLtr_eq_211, scanLtr_eq_212, scanLtr_eq_213, scanLtr_eq_214, scanLtr_eq_215,
      scanLtr_eq_216, scanLtr_eq_217, scanLtr_eq_218, scanLtr_eq_219, scanLtr_eq_220, scanLtr_eq_221, scanLtr_eq_222, scanLtr_eq_223,
      scanLtr_eq_224, scanLtr_eq_225, scanLtr_eq_226, scanLtr_eq_227, scanLtr_eq_228, scanLtr_eq_229, scanLtr_eq_230, scanLtr_eq_231,
      scanLtr_eq_232, scanLtr_eq_233, scanLtr_eq_234, scanLtr_eq_235, scanLtr_eq_236, scanLtr_eq_237, scanLtr_eq_238, scanLtr_eq_239,
      scanLtr_eq_240, scanLtr_eq_241, scanLtr_eq_242, scanLtr_eq_243, scanLtr_eq_244, scanLtr_eq_245, scanLtr_eq_246, scanLtr_eq_247,
      scanLtr_eq_248, scanLtr_eq_249, scanLtr_eq_250, scanLtr_eq_251, scanLtr_eq_252, scanLtr_eq_253, scanLtr_eq_254, scanLtr_eq_255]

theorem workPi_val {t : Trace} {r : Nat} :
    ∀ g, g < 16 → valAt t (workPiBind g) r = workPiGate g (t.main r) (t.main (nextRow t.T r)) (t.pp r)
      (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r) := by
  intro g hg
  simp only [valAt, workPiBind]
  interval_cases g <;> rfl

theorem boundary_val {t : Trace} {r : Nat} :
    valAt t scanBoundary r = scanBoundaryPoly (t.main r) := by
  simp only [valAt, scanBoundary]
  rw [scanBoundary_eq]


/-- The `dec` scan recurrence lifts: its value is in [-2, 1]. -/
theorem sat_scanDecF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {s : Nat} (hs : s < 256) :
    Sat t (scanDec s) := by
  refine sat_of_modp (satModP_scanDec h hs) (fun r hr => ?_)
  rw [scanDec_val s hs]
  obtain ⟨hd0, hd1⟩ := dec_rangeF C h hr s hs
  obtain ⟨hp0, hp1⟩ := prevDec_rangeF C h hr s hs
  obtain ⟨hb0, hb1⟩ := rbit_rangeF C h hr s hs
  obtain ⟨ht0, ht1⟩ := tbit_rangeF C h hr s hs
  simp only [scanDecPoly]
  constructor <;> nlinarith [sq_nonneg (rbitG (t.main r) s - tbitG t.pub_ s)]

/-- The `ltr` scan recurrence lifts to integer satisfaction. -/
theorem sat_scanLtrF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {s : Nat} (hs : s < 256) :
    Sat t (scanLtr s) := by
  refine sat_of_modp (satModP_scanLtr h hs) (fun r hr => ?_)
  rw [scanLtr_val s hs]
  obtain ⟨hl0, hl1⟩ := ltr_rangeF C h hr s hs
  obtain ⟨hq0, hq1⟩ := prevLtr_rangeF C h hr s hs
  obtain ⟨hp0, hp1⟩ := prevDec_rangeF C h hr s hs
  obtain ⟨hb0, hb1⟩ := rbit_rangeF C h hr s hs
  obtain ⟨ht0, ht1⟩ := tbit_rangeF C h hr s hs
  have hpd : prevDecG (t.main r) s = 0 ∨ prevDecG (t.main r) s = 1 := by omega
  have hrb : rbitG (t.main r) s = 0 ∨ rbitG (t.main r) s = 1 := by omega
  have htb : tbitG t.pub_ s = 0 ∨ tbitG t.pub_ s = 1 := by omega
  have hP : 0 ≤ (1 - prevDecG (t.main r) s) * ((1 - rbitG (t.main r) s) * tbitG t.pub_ s)
      ∧ (1 - prevDecG (t.main r) s) * ((1 - rbitG (t.main r) s) * tbitG t.pub_ s) ≤ 1 := by
    rcases hpd with e1 | e1 <;> rcases hrb with e2 | e2 <;> rcases htb with e3 | e3 <;>
      rw [e1, e2, e3] <;> norm_num
  simp only [scanLtrPoly]
  omega

/-- The terminal scan gate, a product of two bits, lifts. -/
theorem sat_scanBoundaryF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) :
    Sat t scanBoundary := by
  refine sat_of_modp (satModP_scanBoundary h) (fun r hr => ?_)
  rw [boundary_val]
  obtain ⟨hd0, hd1⟩ := dec_rangeF C h hr 255 (by norm_num)
  obtain ⟨hl0, hl1⟩ := ltr_rangeF C h hr 255 (by norm_num)
  simp only [scanBoundaryPoly]
  constructor <;> nlinarith

/-- The work public-input binding lifts; the value lies in (-p, 65535]. -/
theorem sat_workPiBindF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {g : Nat} (hg : g < 16) :
    Sat t (workPiBind g) := by
  refine sat_of_modp (satModP_workPiBind h hg) (fun r hr => ?_)
  rw [workPi_val g hg]
  have hb : ∀ j, j < 16 → 0 ≤ t.main r (16 * g + j) ∧ t.main r (16 * g + j) ≤ 1 :=
    fun j hj => bit_le _ (main_bits C h hr (16 * g + j) (by omega))
  obtain ⟨hp0, hp1⟩ := C.pub (256 + g) (by omega)
  have h0 := hb 0 (by norm_num); have h1 := hb 1 (by norm_num); have h2 := hb 2 (by norm_num)
  have h3 := hb 3 (by norm_num); have h4 := hb 4 (by norm_num); have h5 := hb 5 (by norm_num)
  have h6 := hb 6 (by norm_num); have h7 := hb 7 (by norm_num); have h8 := hb 8 (by norm_num)
  have h9 := hb 9 (by norm_num); have h10 := hb 10 (by norm_num); have h11 := hb 11 (by norm_num)
  have h12 := hb 12 (by norm_num); have h13 := hb 13 (by norm_num); have h14 := hb 14 (by norm_num)
  have h15 := hb 15 (by norm_num)
  simp only [workPiGate]
  omega


theorem sat_prodColumnF {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) {k : Nat} (hk : k < 63) :
    Sat t (prodColumn k) := by
  refine sat_of_modp (satModP_prodColumn h hk) (fun r hr => ?_)
  have hw := wbyte_rangeF C h hr
  have hrb := rbyte_rangeF C h hr
  have ht := tbyte_rangeF C h hr
  have hc := carry_rangeF C h hr
  simp only [valAt, prodColumn]
  interval_cases k
  · rw [prodColumn_eq_0]; exact prodColumn_boundF_0 _ _ hw hrb ht hc
  · rw [prodColumn_eq_1]; exact prodColumn_boundF_1 _ _ hw hrb ht hc
  · rw [prodColumn_eq_2]; exact prodColumn_boundF_2 _ _ hw hrb ht hc
  · rw [prodColumn_eq_3]; exact prodColumn_boundF_3 _ _ hw hrb ht hc
  · rw [prodColumn_eq_4]; exact prodColumn_boundF_4 _ _ hw hrb ht hc
  · rw [prodColumn_eq_5]; exact prodColumn_boundF_5 _ _ hw hrb ht hc
  · rw [prodColumn_eq_6]; exact prodColumn_boundF_6 _ _ hw hrb ht hc
  · rw [prodColumn_eq_7]; exact prodColumn_boundF_7 _ _ hw hrb ht hc
  · rw [prodColumn_eq_8]; exact prodColumn_boundF_8 _ _ hw hrb ht hc
  · rw [prodColumn_eq_9]; exact prodColumn_boundF_9 _ _ hw hrb ht hc
  · rw [prodColumn_eq_10]; exact prodColumn_boundF_10 _ _ hw hrb ht hc
  · rw [prodColumn_eq_11]; exact prodColumn_boundF_11 _ _ hw hrb ht hc
  · rw [prodColumn_eq_12]; exact prodColumn_boundF_12 _ _ hw hrb ht hc
  · rw [prodColumn_eq_13]; exact prodColumn_boundF_13 _ _ hw hrb ht hc
  · rw [prodColumn_eq_14]; exact prodColumn_boundF_14 _ _ hw hrb ht hc
  · rw [prodColumn_eq_15]; exact prodColumn_boundF_15 _ _ hw hrb ht hc
  · rw [prodColumn_eq_16]; exact prodColumn_boundF_16 _ _ hw hrb ht hc
  · rw [prodColumn_eq_17]; exact prodColumn_boundF_17 _ _ hw hrb ht hc
  · rw [prodColumn_eq_18]; exact prodColumn_boundF_18 _ _ hw hrb ht hc
  · rw [prodColumn_eq_19]; exact prodColumn_boundF_19 _ _ hw hrb ht hc
  · rw [prodColumn_eq_20]; exact prodColumn_boundF_20 _ _ hw hrb ht hc
  · rw [prodColumn_eq_21]; exact prodColumn_boundF_21 _ _ hw hrb ht hc
  · rw [prodColumn_eq_22]; exact prodColumn_boundF_22 _ _ hw hrb ht hc
  · rw [prodColumn_eq_23]; exact prodColumn_boundF_23 _ _ hw hrb ht hc
  · rw [prodColumn_eq_24]; exact prodColumn_boundF_24 _ _ hw hrb ht hc
  · rw [prodColumn_eq_25]; exact prodColumn_boundF_25 _ _ hw hrb ht hc
  · rw [prodColumn_eq_26]; exact prodColumn_boundF_26 _ _ hw hrb ht hc
  · rw [prodColumn_eq_27]; exact prodColumn_boundF_27 _ _ hw hrb ht hc
  · rw [prodColumn_eq_28]; exact prodColumn_boundF_28 _ _ hw hrb ht hc
  · rw [prodColumn_eq_29]; exact prodColumn_boundF_29 _ _ hw hrb ht hc
  · rw [prodColumn_eq_30]; exact prodColumn_boundF_30 _ _ hw hrb ht hc
  · rw [prodColumn_eq_31]; exact prodColumn_boundF_31 _ _ hw hrb ht hc
  · rw [prodColumn_eq_32]; exact prodColumn_boundF_32 _ _ hw hrb ht hc
  · rw [prodColumn_eq_33]; exact prodColumn_boundF_33 _ _ hw hrb ht hc
  · rw [prodColumn_eq_34]; exact prodColumn_boundF_34 _ _ hw hrb ht hc
  · rw [prodColumn_eq_35]; exact prodColumn_boundF_35 _ _ hw hrb ht hc
  · rw [prodColumn_eq_36]; exact prodColumn_boundF_36 _ _ hw hrb ht hc
  · rw [prodColumn_eq_37]; exact prodColumn_boundF_37 _ _ hw hrb ht hc
  · rw [prodColumn_eq_38]; exact prodColumn_boundF_38 _ _ hw hrb ht hc
  · rw [prodColumn_eq_39]; exact prodColumn_boundF_39 _ _ hw hrb ht hc
  · rw [prodColumn_eq_40]; exact prodColumn_boundF_40 _ _ hw hrb ht hc
  · rw [prodColumn_eq_41]; exact prodColumn_boundF_41 _ _ hw hrb ht hc
  · rw [prodColumn_eq_42]; exact prodColumn_boundF_42 _ _ hw hrb ht hc
  · rw [prodColumn_eq_43]; exact prodColumn_boundF_43 _ _ hw hrb ht hc
  · rw [prodColumn_eq_44]; exact prodColumn_boundF_44 _ _ hw hrb ht hc
  · rw [prodColumn_eq_45]; exact prodColumn_boundF_45 _ _ hw hrb ht hc
  · rw [prodColumn_eq_46]; exact prodColumn_boundF_46 _ _ hw hrb ht hc
  · rw [prodColumn_eq_47]; exact prodColumn_boundF_47 _ _ hw hrb ht hc
  · rw [prodColumn_eq_48]; exact prodColumn_boundF_48 _ _ hw hrb ht hc
  · rw [prodColumn_eq_49]; exact prodColumn_boundF_49 _ _ hw hrb ht hc
  · rw [prodColumn_eq_50]; exact prodColumn_boundF_50 _ _ hw hrb ht hc
  · rw [prodColumn_eq_51]; exact prodColumn_boundF_51 _ _ hw hrb ht hc
  · rw [prodColumn_eq_52]; exact prodColumn_boundF_52 _ _ hw hrb ht hc
  · rw [prodColumn_eq_53]; exact prodColumn_boundF_53 _ _ hw hrb ht hc
  · rw [prodColumn_eq_54]; exact prodColumn_boundF_54 _ _ hw hrb ht hc
  · rw [prodColumn_eq_55]; exact prodColumn_boundF_55 _ _ hw hrb ht hc
  · rw [prodColumn_eq_56]; exact prodColumn_boundF_56 _ _ hw hrb ht hc
  · rw [prodColumn_eq_57]; exact prodColumn_boundF_57 _ _ hw hrb ht hc
  · rw [prodColumn_eq_58]; exact prodColumn_boundF_58 _ _ hw hrb ht hc
  · rw [prodColumn_eq_59]; exact prodColumn_boundF_59 _ _ hw hrb ht hc
  · rw [prodColumn_eq_60]; exact prodColumn_boundF_60 _ _ hw hrb ht hc
  · rw [prodColumn_eq_61]; exact prodColumn_boundF_61 _ _ hw hrb ht hc
  · rw [prodColumn_eq_62]; exact prodColumn_boundF_62 _ _ hw hrb ht hc


/-- Field satisfaction of the extracted gates on a canonical trace gives `WorkSatZ`. -/
theorem workSatZ_of_field {t : Trace} (C : CanonW t) (h : SatAllModP t allGates) : WorkSatZ t where
  bools := fun c hc => fun r hr => by
    have hb := main_bits C h hr c hc
    show valAt t (boolCol c) r = 0
    rw [boolCol_id c hc]
    rcases hb with h0 | h0 <;> rw [h0] <;> ring
  tbits := fun s hs => fun r hr => by
    have hb := pub_bits C h hr s hs
    show valAt t (targetBit s) r = 0
    rw [targetBit_id s hs]
    rcases hb with h0 | h0 <;> rw [h0] <;> ring
  piw := fun g hg => sat_workPiBindF C h hg
  prods := fun k hk => sat_prodColumnF C h hk
  dec := fun s hs => sat_scanDecF C h hs
  ltr := fun s hs => sat_scanLtrF C h hs
  bdy := sat_scanBoundaryF C h


end Specie.Block.WorkFieldLift
