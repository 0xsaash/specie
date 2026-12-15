import Specie.Machines.WorkLift
import Mathlib.Tactic

/-!
Derives `r <= target` from the work24 comparison scan.
The work uniqueness theorem needs this bound beside the integer product equation: without it the
division witness (work, r) could be shifted by any multiple of target + 1.
The AIR unrolls all 256 scan steps in one row, giving 256 distinct `dec` and `ltr` gates. The
generated identities are assembled once for every step `s < 256`, then an abstract induction
over the rails runs independent of 256. `dec s` means a differing bit was seen at or above `s`;
`ltr s` means the first differing bit had r = 0 and target = 1. The terminal gate kills the one
unreachable state, so the invariant has three states: equal so far, decided below, decided above.
Rail booleanity is derived from the step recurrences, not lifted from gates.
Satisfaction here is over the integers; the field-to-integer step and the cryptographic soundness
of the proof system are separate obligations not discharged in this file.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Specie.Machines.WorkScan

open Specie.Trace
open Specie.Extracted.WorkIndex
open Specie.Machines.WorkGates
open Specie.Machines.WorkNth
open Specie.Machines.WorkLift


/-- From the identity for step s, the `dec` recurrence at step s vanishes. -/
theorem scanDec_zero_of {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T)
    {s : Nat} (hs : s < 256)
    (hid : nth allGates (nthN scanDecPos s) (t.main r) (t.main (nextRow t.T r)) (t.pp r)
      (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r)
        = scanDecPoly (t.main r) t.pub_ s) :
    scanDecPoly (t.main r) t.pub_ s = 0 := by
  rw [← hid]; exact sat_scanDec h hs r hr

/-- From the identity for step s, the `ltr` recurrence at step s vanishes. -/
theorem scanLtr_zero_of {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T)
    {s : Nat} (hs : s < 256)
    (hid : nth allGates (nthN scanLtrPos s) (t.main r) (t.main (nextRow t.T r)) (t.pp r)
      (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r)
        = scanLtrPoly (t.main r) t.pub_ s) :
    scanLtrPoly (t.main r) t.pub_ s = 0 := by
  rw [← hid]; exact sat_scanLtr h hs r hr

/-- A column constrained boolean is a bit, given the identity for that column. -/
theorem bool_bound_of {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T)
    {c : Nat} (hc : c < 1892)
    (hid : nth allGates (nthN boolColPos c) (t.main r) (t.main (nextRow t.T r)) (t.pp r)
      (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r)
        = t.main r c * (t.main r c - 1)) :
    0 ≤ t.main r c ∧ t.main r c ≤ 1 := by
  have hz := sat_boolCol h hc r hr
  simp only [boolCol] at hz
  rw [hid] at hz
  rcases mul_eq_zero.mp hz with h0 | h1
  · omega
  · omega

/-- A target public-input bit is a bit, given the identity for that bit. -/
theorem tbit_bound_of {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T)
    {s : Nat} (hs : s < 256)
    (hid : nth allGates (nthN targetBitPos s) (t.main r) (t.main (nextRow t.T r)) (t.pp r)
      (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r)
        = tbitG t.pub_ s * (tbitG t.pub_ s - 1)) :
    0 ≤ tbitG t.pub_ s ∧ tbitG t.pub_ s ≤ 1 := by
  have hz := sat_targetBit h hs r hr
  simp only [targetBit] at hz
  rw [hid] at hz
  rcases mul_eq_zero.mp hz with h0 | h1
  · omega
  · omega


theorem scanDec_all {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → scanDecPoly (t.main r) t.pub_ s = 0 := by
  intro s hs
  refine scanDec_zero_of h hr hs ?_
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

theorem scanLtr_all {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → scanLtrPoly (t.main r) t.pub_ s = 0 := by
  intro s hs
  refine scanLtr_zero_of h hr hs ?_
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

theorem bits_lo {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ c, c < 256 → 0 ≤ t.main r c ∧ t.main r c ≤ 1 := by
  intro c hc
  refine bool_bound_of h hr (show c < 1892 by omega) ?_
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

theorem bits_hi {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ c, 256 ≤ c → c < 512 → 0 ≤ t.main r c ∧ t.main r c ≤ 1 := by
  intro c hlo hhi
  refine bool_bound_of h hr (show c < 1892 by omega) ?_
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

/-- Every work-bit and remainder-bit column is a bit. -/
theorem col_bits {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ c, c < 512 → 0 ≤ t.main r c ∧ t.main r c ≤ 1 := fun c hc =>
  if h1 : c < 256 then bits_lo h hr c h1 else bits_hi h hr c (by omega) hc

/-- Every target public-input bit is a bit. -/
theorem tbit_bits {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → 0 ≤ tbitG t.pub_ s ∧ tbitG t.pub_ s ≤ 1 := by
  intro s hs
  refine tbit_bound_of h hr hs ?_
  interval_cases s <;>
    simp only [tbitBool_eq_0, tbitBool_eq_1, tbitBool_eq_2, tbitBool_eq_3, tbitBool_eq_4, tbitBool_eq_5, tbitBool_eq_6, tbitBool_eq_7,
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

/-- The scan's remainder bit at each MSB-first position is a bit. -/
theorem rbit_bits {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ s, s < 256 → 0 ≤ rbitG (t.main r) s ∧ rbitG (t.main r) s ≤ 1 := by
  intro s hs
  simpa only [rbitG] using col_bits h hr (256 + 8 * (31 - s / 8) + (7 - s % 8)) (by omega)

/-- Terminal gate: if the scan decided, the first difference went r's way. -/
theorem boundary_zero {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    scanBoundaryPoly (t.main r) = 0 := by
  have hz := sat_scanBoundary h r hr
  simp only [scanBoundary] at hz
  rw [scanBoundary_eq] at hz
  exact hz


/-- Value of the top n bits of f, most significant first. -/
def pre (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => 2 * pre f n + f n

/-- The three reachable scan states: undecided equal, decided below, decided above. -/
def Inv (D L R T : Int) : Prop :=
  (D = 0 ∧ L = 0 ∧ R = T) ∨ (D = 1 ∧ L = 1 ∧ R < T) ∨ (D = 1 ∧ L = 0 ∧ T < R)

/-- One scan step preserves the invariant. -/
theorem inv_step {D L R T rb tb : Int}
    (hrb : 0 ≤ rb ∧ rb ≤ 1) (htb : 0 ≤ tb ∧ tb ≤ 1) (hinv : Inv D L R T) :
    Inv (D + (1 - D) * (rb - tb) ^ 2) (L + (1 - D) * ((1 - rb) * tb)) (2 * R + rb) (2 * T + tb) := by
  obtain ⟨hrb0, hrb1⟩ := hrb; obtain ⟨htb0, htb1⟩ := htb
  simp only [Inv] at hinv ⊢
  interval_cases rb <;> interval_cases tb <;>
    rcases hinv with ⟨hd, hl, hx⟩ | ⟨hd, hl, hx⟩ | ⟨hd, hl, hx⟩ <;>
      subst hd <;> subst hl <;> norm_num <;> omega

theorem prevDec_zero (l : Specie.Extracted.Work.Row) : prevDecG l 0 = 0 := by simp [prevDecG]

theorem prevLtr_zero (l : Specie.Extracted.Work.Row) : prevLtrG l 0 = 0 := by simp [prevLtrG]

theorem prevDec_succ (l : Specie.Extracted.Work.Row) (k : Nat) : prevDecG l (k + 1) = decG l k := by
  simp only [prevDecG]; norm_num

theorem prevLtr_succ (l : Specie.Extracted.Work.Row) (k : Nat) : prevLtrG l (k + 1) = ltrG l k := by
  simp only [prevLtrG]; norm_num

/-- The 256-step chain: the rails entering step m satisfy the invariant with the prefix values. -/
theorem inv_chain {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ m, m ≤ 256 → Inv (prevDecG (t.main r) m) (prevLtrG (t.main r) m)
      (pre (rbitG (t.main r)) m) (pre (tbitG t.pub_) m) := by
  intro m
  induction m with
  | zero =>
    intro _
    left
    refine ⟨prevDec_zero _, prevLtr_zero _, by simp only [pre]⟩
  | succ k ih =>
    intro hk
    have hk' : k < 256 := by omega
    have hd := scanDec_all h hr k hk'
    have hl := scanLtr_all h hr k hk'
    simp only [scanDecPoly] at hd
    simp only [scanLtrPoly] at hl
    have hD : decG (t.main r) k = prevDecG (t.main r) k
        + (1 - prevDecG (t.main r) k) * (rbitG (t.main r) k - tbitG t.pub_ k) ^ 2 := by
      linear_combination hd
    have hL : ltrG (t.main r) k = prevLtrG (t.main r) k
        + (1 - prevDecG (t.main r) k) * ((1 - rbitG (t.main r) k) * tbitG t.pub_ k) := by
      linear_combination hl
    have hpr : pre (rbitG (t.main r)) (k + 1)
        = 2 * pre (rbitG (t.main r)) k + rbitG (t.main r) k := rfl
    have hpt : pre (tbitG t.pub_) (k + 1) = 2 * pre (tbitG t.pub_) k + tbitG t.pub_ k := rfl
    rw [prevDec_succ, prevLtr_succ, hD, hL, hpr, hpt]
    exact inv_step (rbit_bits h hr k hk') (tbit_bits h hr k hk') (ih (by omega))

/-- In scan terms, the 256-bit value of r is at most the target's. -/
theorem scan_le {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    pre (rbitG (t.main r)) 256 ≤ pre (tbitG t.pub_) 256 := by
  have hinv := inv_chain h hr 256 (le_refl 256)
  have hdec : prevDecG (t.main r) 256 = decG (t.main r) 255 := prevDec_succ (t.main r) 255
  have hltr : prevLtrG (t.main r) 256 = ltrG (t.main r) 255 := prevLtr_succ (t.main r) 255
  rw [hdec, hltr] at hinv
  have hb := boundary_zero h hr
  simp only [scanBoundaryPoly] at hb
  rcases hinv with ⟨_, _, he⟩ | ⟨_, _, hlt⟩ | ⟨hd, hl, _⟩
  · exact le_of_eq he
  · exact le_of_lt hlt
  · rw [hd, hl] at hb; norm_num at hb


set_option maxHeartbeats 4000000 in
theorem pre_rbit_eq_rInt (l : Specie.Extracted.Work.Row) : pre (rbitG l) 256 = rInt l := by
  simp only [pre, rbitG, rInt, limbVal, rbyteG]
  norm_num
  ring

set_option maxHeartbeats 4000000 in
theorem pre_tbit_eq_tInt (pub_ : Specie.Extracted.Work.Row) : pre (tbitG pub_) 256 = tInt pub_ := by
  simp only [pre, tbitG, tInt, limbVal, tbyteG]
  norm_num
  ring

/-- The remainder integer is at most the target integer, as step 2's equation uses them. -/
theorem rInt_le_tInt {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    rInt (t.main r) ≤ tInt t.pub_ := by
  have hle := scan_le h hr
  rwa [pre_rbit_eq_rInt, pre_tbit_eq_tInt] at hle

end Specie.Machines.WorkScan
