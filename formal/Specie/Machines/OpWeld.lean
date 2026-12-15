import Specie.Machines.DigestMR
import Specie.Machines.HbOf

/-!
The op-digest weld on the constructed trace.

The weld gates (`Specie.Extracted.OpDigest.ogc12..23`: `LAST * (DACC - pub_42..)`) force the
last-row accumulator `DACC` to equal the public op digest. The builder defines `DACC` (c1006..c1017)
as a recurrence that takes the fold perm's output when the op gate fires and holds otherwise.
With the perm faithfulness facts (leaf = `PZ opWord RIGHTB`, fold = `PZ DACC leaf`) this is the fold
of the executed op leaves; with `opList = opTable` the last row's `DACC` is the op digest.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.OpWeld

open Specie.Trace Specie.Machines.LockAuth Specie.Machines.OpDigest Specie.Machines.ConstructProbe
open Specie.Machines.ColBuilder (col)

theorem dacc_rec (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    col (1006 + i) fr pp pub (r + 1) =
      ((pp r 1 - pp r 32 - pp r 1 * fr r 4608) * fr r 2953) * fr r (982 + i)
        + (1 - ((pp r 1 - pp r 32 - pp r 1 * fr r 4608) * fr r 2953)) * col (1006 + i) fr pp pub r := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1006, Specie.Machines.ColBuilder.c1007, Specie.Machines.ColBuilder.c1008, Specie.Machines.ColBuilder.c1009, Specie.Machines.ColBuilder.c1010, Specie.Machines.ColBuilder.c1011, Specie.Machines.ColBuilder.c1012, Specie.Machines.ColBuilder.c1013, Specie.Machines.ColBuilder.c1014, Specie.Machines.ColBuilder.c1015, Specie.Machines.ColBuilder.c1016, Specie.Machines.ColBuilder.c1017, Specie.Machines.ColBuilder.c4824]

theorem dacc_zero (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) :
    col (1006 + i) fr pp pub 0 = 0 := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1006, Specie.Machines.ColBuilder.c1007, Specie.Machines.ColBuilder.c1008, Specie.Machines.ColBuilder.c1009, Specie.Machines.ColBuilder.c1010, Specie.Machines.ColBuilder.c1011, Specie.Machines.ColBuilder.c1012, Specie.Machines.ColBuilder.c1013, Specie.Machines.ColBuilder.c1014, Specie.Machines.ColBuilder.c1015, Specie.Machines.ColBuilder.c1016, Specie.Machines.ColBuilder.c1017]

theorem col_unb982 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r c : Nat)
    (hc : 982 ≤ c ∧ c < 994) : col c fr pp pub r = fr r c := by
  obtain ⟨h1, h2⟩ := hc
  refine Specie.Machines.HbOf.col_unbuilt fr pp pub r c (by omega) ?_
  interval_cases c <;> decide +kernel

/-- On the constructed trace, `DACC` is the fold of the executed op leaves. -/
theorem dacc_foldl (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (F : OpPermFaithful (traceOfFree T fr pp pub) Specie.Poseidon2.PZ)
    (hG : ∀ r, opGate (traceOfFree T fr pp pub) r = 0 ∨ opGate (traceOfFree T fr pp pub) r = 1) :
    ∀ r, r < T → word (traceOfFree T fr pp pub) r 1006
      = (opList (traceOfFree T fr pp pub) Specie.Poseidon2.PZ r).foldl Specie.Poseidon2.PZ ZERO := by
  intro r
  induction r with
  | zero =>
    intro _
    funext i
    simp only [opList, List.foldl_nil, ZERO]
    show (traceOfFree T fr pp pub).main 0 (1006 + i.val) = 0
    rw [Specie.Machines.DigestSpend.main_col]; exact dacc_zero fr pp pub i.val i.isLt
  | succ r ih =>
    intro hT
    have ihr := ih (by omega)
    have hrT : r < (traceOfFree T fr pp pub).T := by show r < T; omega
    have hGe := Specie.Machines.DigestRows.opGate_traceOfFree T fr pp pub r
    have hstep : ∀ i : Fin 12, (traceOfFree T fr pp pub).main (r + 1) (1006 + i.val) =
        opGate (traceOfFree T fr pp pub) r * (traceOfFree T fr pp pub).main r (982 + i.val)
          + (1 - opGate (traceOfFree T fr pp pub) r) * (traceOfFree T fr pp pub).main r (1006 + i.val) := by
      intro i
      rw [Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestSpend.main_col, dacc_rec fr pp pub r i.val i.isLt, hGe,
        col_unb982 fr pp pub r (982 + i.val) ⟨by omega, by omega⟩]
    simp only [opList]
    rcases hG r with h0 | h1
    · simp only [h0, if_true, List.append_nil]
      rw [← ihr]
      funext i
      show (traceOfFree T fr pp pub).main (r + 1) (1006 + i.val) = (traceOfFree T fr pp pub).main r (1006 + i.val)
      rw [hstep i, h0]; simp
    · have hne : opGate (traceOfFree T fr pp pub) r ≠ 0 := by rw [h1]; exact one_ne_zero
      simp only [hne, if_false, foldl_append_single]
      rw [← ihr, ← F.leaf r hrT, ← F.fold r hrT]
      funext i
      show (traceOfFree T fr pp pub).main (r + 1) (1006 + i.val) = (traceOfFree T fr pp pub).main r (982 + i.val)
      rw [hstep i, h1]; simp

open Specie.Machines.DigestSpend Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Gen.PubOfBlock in
/-- On the last row `DACC` is the body's op digest, lane by lane (`ogc12..23`). -/
theorem weld_opdigest {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
    {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}
    (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) (hL : (segSpecsOf H b).length ≤ segs)
    (FO : OpPermFaithful (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (hpub : ∀ i : Fin 12, pub (42 + i.val) = lb ((Specie.Protocol.opTable H b).foldl Specie.Poseidon2.PZ ZERO) i.val)
    (i : Nat) (hi : i < 12) :
    Specie.Lift.SatModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      (fun l n lp np pub_ FIRST LAST TRANS => LAST * ((l (1006 + i)) - (pub_ (42 + i)))) := by
  intro r hr
  show (Specie.Trace.last T r * ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (1006 + i)
    - pub (42 + i))) % 2130706433 = 0
  by_cases hlast : r + 1 = T
  · have hh := F.hh
    have hrT : r < T := by omega
    obtain ⟨hz, hne1⟩ := Specie.Machines.DigestRows.gate_rows T segs h n s wired (segSpecsOf H b) pub F.hp (by omega) b.coinbase.length F.h1 F.h2 hL F.hscb
      (fun j hj _ => Specie.Machines.RecFactsOf.hops_of H b j _ (List.getElem?_eq_getElem hj))
    have hG : ∀ r, opGate (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r = 0 ∨
        opGate (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r = 1 := by
      intro r
      by_cases hex : ∃ j, b.coinbase.length ≤ j ∧ j < (segSpecsOf H b).length ∧ r = j * h + 1
      · obtain ⟨j, hj1, hj2, rfl⟩ := hex; exact Or.inr (hne1 j hj1 hj2)
      · exact Or.inl (hz r hex)
    have hD := dacc_foldl T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub FO hG r hrT
    have hE := Specie.Machines.DigestMR.oplist_eq_table_all F hT hL
    have hrr : r = (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).T - 1 := by show r = T - 1; omega
    rw [← hrr] at hE
    have hl : Specie.Trace.last T r = 1 := by simp [Specie.Trace.last, hlast]
    have hv : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (1006 + i)
        = pub (42 + i) := by
      have := congrFun hD ⟨i, hi⟩
      show word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1006 ⟨i, hi⟩ = _
      rw [hD, hE, hpub ⟨i, hi⟩]
      simp [lb, hi]
    rw [hv, hl]; simp
  · have hl : Specie.Trace.last T r = 0 := by simp [Specie.Trace.last, hlast]
    rw [hl]; simp

open Specie.Machines.DigestSpend Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Gen.PubOfBlock Specie.Extracted.OpDigest in
/-- The twelve extracted weld gates, by name. -/
theorem weld_gates {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
    {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}
    (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) (hL : (segSpecsOf H b).length ≤ segs)
    (FO : OpPermFaithful (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (hpub : ∀ i : Fin 12, pub (42 + i.val) = lb ((Specie.Protocol.opTable H b).foldl Specie.Poseidon2.PZ ZERO) i.val) :
    Specie.Lift.SatAllModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23] := by
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact weld_opdigest F hT hL FO hpub 0 (by omega)
  · exact weld_opdigest F hT hL FO hpub 1 (by omega)
  · exact weld_opdigest F hT hL FO hpub 2 (by omega)
  · exact weld_opdigest F hT hL FO hpub 3 (by omega)
  · exact weld_opdigest F hT hL FO hpub 4 (by omega)
  · exact weld_opdigest F hT hL FO hpub 5 (by omega)
  · exact weld_opdigest F hT hL FO hpub 6 (by omega)
  · exact weld_opdigest F hT hL FO hpub 7 (by omega)
  · exact weld_opdigest F hT hL FO hpub 8 (by omega)
  · exact weld_opdigest F hT hL FO hpub 9 (by omega)
  · exact weld_opdigest F hT hL FO hpub 10 (by omega)
  · exact weld_opdigest F hT hL FO hpub 11 (by omega)

end Specie.Machines.OpWeld
