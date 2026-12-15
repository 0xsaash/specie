import Specie.Machines.AuthorizationModP
import Specie.Machines.OpDigest
import Specie.Machines.Grammar
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Lifts the op-digest region from mod-p premises to integer statements.

Produces `Specie.Machines.OpDigest.OdSat`, the op-digest region over the integers,
from `ModPremises`.
The accumulator seed, weld, advance and hold gates go through the generated `LiftOpDigest`.
The 12 `RIGHTB` selector-mux gates are lifted by hand: under the op one-hot, a release row is
neither a lock nor a register row, so the mux reduces to one canonical-cell difference,
which the mod-p equation lifts. Consumed by `BlockComposition`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.OpDigestLift

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Machines.LiftCore

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- The `RIGHTB` selector-mux gate of limb `i`, as the extractor prints it. -/
def rightbGate (i : Nat) : Gate := fun l n lp np pub_ FIRST LAST TRANS =>
  ((l (1018 + i)) - ((((l c_SRELW) * (l (2634 + i))) + (((l c_SLOCKW) + (l c_SREGW)) * (l (48 + i)))) + ((((1) - (l c_SRELW)) - ((l c_SLOCKW) + (l c_SREGW))) * (l (263 + i)))))

theorem rightbGates_eq : rightbGates = (List.range 12).map rightbGate := by rfl
theorem rightb_mem (i : Nat) (hi : i < 12) : rightbGate i ∈ rightbGates := by
  rw [rightbGates_eq]; exact List.mem_map_of_mem (List.mem_range.2 hi)

/-- Each of the twelve `RIGHTB` mux gates holds as an integer identity on every row. -/
theorem rightb_lift (M : ModPremises t segs h E P) : SatAll t rightbGates := by
  intro g hg
  rw [rightbGates_eq] at hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  have hi12 : i < 12 := List.mem_range.1 hi
  intro r hr
  have C := canon M; have B := bools M; have S := parseSat M
  have hg := M.rightb_gates _ (rightb_mem i hi12) r hr
  simp only [rightbGate] at hg ⊢
  obtain ⟨ba, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools S.bools r hr
  have hoh := Specie.Machines.Grammar.one_hot S.bools S.partition r hr
  have hpart := Specie.Machines.Grammar.partition S.partition r hr
  have hrel := (Specie.Machines.DerivedRanges.ins_impl C B M.deriv r hr).2
  have c0 := C.main r (1018 + i); have c1 := C.main r (2634 + i); have c2 := C.main r (48 + i); have c3 := C.main r (263 + i)
  rcases brel with e1 | e1 <;> rcases bl with e2 | e2 <;> rcases bg with e3 | e3
  all_goals (first
    | (exfalso
       rcases ba with a0 | a1
       · have := hoh.1 a0; rcases this with ⟨_, _, hl, hg', _⟩; simp_all
       · have hs := hoh.2.1 a1; rcases bd with f | f <;> rcases bi with g' | g' <;> rcases bm with m | m <;> simp only [e1, e2, e3, f, g', m] at hs hrel <;> linarith)
    | (simp only [e1, e2, e3, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] at hg ⊢
       have hz := lift1 C.prime hg (by omega)
       linarith))

/-- Every listed op-digest gate belongs to the generated lift. -/
theorem gen_mem (g : Gate) (hg : g ∈ ([Specie.Extracted.OpDigest.ogc0, Specie.Extracted.OpDigest.ogc1, Specie.Extracted.OpDigest.ogc2, Specie.Extracted.OpDigest.ogc3, Specie.Extracted.OpDigest.ogc4, Specie.Extracted.OpDigest.ogc5, Specie.Extracted.OpDigest.ogc6, Specie.Extracted.OpDigest.ogc7, Specie.Extracted.OpDigest.ogc8, Specie.Extracted.OpDigest.ogc9, Specie.Extracted.OpDigest.ogc10, Specie.Extracted.OpDigest.ogc11, Specie.Extracted.OpDigest.ogc12, Specie.Extracted.OpDigest.ogc13, Specie.Extracted.OpDigest.ogc14, Specie.Extracted.OpDigest.ogc15, Specie.Extracted.OpDigest.ogc16, Specie.Extracted.OpDigest.ogc17, Specie.Extracted.OpDigest.ogc18, Specie.Extracted.OpDigest.ogc19, Specie.Extracted.OpDigest.ogc20, Specie.Extracted.OpDigest.ogc21, Specie.Extracted.OpDigest.ogc22, Specie.Extracted.OpDigest.ogc23, Specie.Extracted.OpDigest.ogc24, Specie.Extracted.OpDigest.ogc25, Specie.Extracted.OpDigest.ogc26, Specie.Extracted.OpDigest.ogc27, Specie.Extracted.OpDigest.ogc28, Specie.Extracted.OpDigest.ogc29, Specie.Extracted.OpDigest.ogc30, Specie.Extracted.OpDigest.ogc31, Specie.Extracted.OpDigest.ogc32, Specie.Extracted.OpDigest.ogc33, Specie.Extracted.OpDigest.ogc34, Specie.Extracted.OpDigest.ogc35, Specie.Extracted.OpDigest.ogc36, Specie.Extracted.OpDigest.ogc37, Specie.Extracted.OpDigest.ogc38, Specie.Extracted.OpDigest.ogc39, Specie.Extracted.OpDigest.ogc40, Specie.Extracted.OpDigest.ogc41, Specie.Extracted.OpDigest.ogc42, Specie.Extracted.OpDigest.ogc43, Specie.Extracted.OpDigest.ogc44, Specie.Extracted.OpDigest.ogc45, Specie.Extracted.OpDigest.ogc46, Specie.Extracted.OpDigest.ogc47] : List Gate)) :
    g ∈ Specie.Gen.LiftOpDigest.gates := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Specie.Gen.LiftOpDigest.gates, Specie.Gen.LiftOpDigest.gates0, Specie.Gen.LiftOpDigest.gates1, Specie.Gen.LiftOpDigest.gates2]

/-- The op-digest region over the integers follows from the mod-p premises. -/
theorem odsat_of_M (M : ModPremises t segs h E P) : Specie.Machines.OpDigest.OdSat t :=
  { seed := fun g hg => sat_opdigest M g (gen_mem g (by simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    weld := fun g hg => sat_opdigest M g (gen_mem g (by simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    adv := fun g hg => sat_opdigest M g (gen_mem g (by simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    hold := fun g hg => sat_opdigest M g (gen_mem g (by simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    rightb := fun g hg => rightb_lift M g (by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rightbGates]) }

end Specie.Machines.OpDigestLift
