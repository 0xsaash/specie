import Specie.Machines.ReleaseCount
import Specie.Machines.BridgeShape
import Mathlib.Tactic

/-!
Release correspondence, body side: the segment count `ReleaseCount.segTotal` equals
`body.releases.length`.

`ReleaseCount` stops at the trace: `RELACC + SREL` on the last real row counts the segments
carrying the release selector. This file matches that count to the wire body through the exec
link: a body with no release spec forces every flag to zero, and a body with one produces
exactly one. Uniqueness comes from `BdUnique`, which `BridgeShape` derives from the body.
The case split on block shape lives one layer down, in `BridgeDispatch`.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.ReleaseBody
open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP Specie.Protocol Specie.Machines.LiftCore

variable {Sig : Type} {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- No spec of a transaction has op 4; op 4 is reserved for releases. -/
theorem txSpecs_op_ne_four (H : Prim) (k : Nat) (tx : Tx Sig) :
    ∀ sp ∈ Specie.Protocol.ExecLink.txSpecs H k tx, sp.op ≠ 4 := by
  obtain ⟨kind, ins, outs, fm, ex⟩ := tx
  intro sp hsp
  cases kind <;>
    simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map, List.mem_cons,
               List.not_mem_nil, or_false, false_or] at hsp <;>
    first
      | (rcases hsp with (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | rfl; all_goals simp)
      | (rcases hsp with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩; all_goals simp)

/-- A spend transaction's specs carry only ops 0 and 1. -/
theorem txSpecs_spend_op (H : Prim) (m : Nat) (tx : Tx Sig) (hk : tx.kind = .spend) :
    ∀ sp ∈ Specie.Protocol.ExecLink.txSpecs H m tx, sp.op = 0 ∨ sp.op = 1 := by
  obtain ⟨kind, ins, outs, fm, ex⟩ := tx
  simp only at hk
  subst hk
  intro sp hsp
  simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hsp
  rcases hsp with ⟨x, _, hx⟩ | ⟨x, _, hx⟩
  · exact Or.inl (by rw [← hx])
  · exact Or.inr (by rw [← hx])

/-- An all-spend body's op table carries only ops 0, 1, 2 and 4. -/
theorem opSpecs_op_of_spend_body (H : Prim) (b : Body Sig)
    (hspend : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → tx.kind = .spend) :
    ∀ sp ∈ Specie.Protocol.ExecLink.opSpecs H b, sp.op = 0 ∨ sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4 := by
  intro sp hsp
  rw [Specie.Machines.DigestStructural.opSpecs_three] at hsp
  simp only [List.mem_append] at hsp
  rcases hsp with (hm | hb2) | hr
  · exact Or.inr (Or.inr (Or.inl (Specie.Machines.DigestStructural.maturedSpecs_op H b sp hm)))
  · simp only [List.mem_flatMap, List.mem_range] at hb2
    obtain ⟨k, hk, hsk⟩ := hb2
    rcases hbx : b.txs[k]? with _ | tx
    · simp only [Specie.Machines.DigestStructural.txSpecsOf, hbx] at hsk; simp at hsk
    · simp only [Specie.Machines.DigestStructural.txSpecsOf, hbx] at hsk
      rcases txSpecs_spend_op H (k + 1) tx (hspend k tx hbx) sp hsk with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inr (Specie.Machines.DigestStructural.releaseSpecs_op H b sp hr)))

/-- A body with no release has no op-4 spec. -/
theorem opSpecs_op_ne_four (H : Prim) (b : Body Sig) (hrel : b.releases = []) :
    ∀ sp ∈ Specie.Protocol.ExecLink.opSpecs H b, sp.op ≠ 4 := by
  intro sp hsp
  simp only [Specie.Protocol.ExecLink.opSpecs, hrel, List.map_nil, List.append_nil, List.mem_append,
             List.mem_map, List.mem_flatMap, List.mem_range] at hsp
  rcases hsp with ⟨m, _, hm⟩ | ⟨k, _, hk⟩
  · rw [← hm]; simp
  · rcases hb : b.txs[k]? with _ | tx
    · rw [hb] at hk; simp at hk
    · rw [hb] at hk; exact txSpecs_op_ne_four H (k + 1) tx sp hk

open Specie.Machines.StateSeq Specie.Machines.DigestStructural Specie.Machines.ReleaseCount

theorem release_count_wire (H : Prim) (b : Body Sig) :
    ((ExecLink.opSpecs H b).filter (fun a => decide (a.op = 4))).length = b.releases.length := by
  let preOps := (ExecLink.opSpecs H { b with releases := [] })
  have split : ExecLink.opSpecs H b = preOps ++ b.releases.map (fun r =>
      (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf,
        commit H (releaseCoin H r), r.gross.toNat⟩ : ExecLink.OpSpec)) := by
    simp [preOps, ExecLink.opSpecs]
  have noRel : preOps.filter (fun a => decide (a.op = 4)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simpa using opSpecs_op_ne_four H { b with releases := [] } rfl a ha
  rw [split, List.filter_append, noRel, List.nil_append, List.filter_map]
  simp [Function.comp_def]

theorem segTotal_of_body (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b)
    (hncl : ¬ ExecLink.LeafCollision t P H b) :
    segTotal t h segs = (b.releases.length : Int) := by
  let ops := ExecLink.opSpecs H b
  let isRel := fun a : ExecLink.OpSpec => decide (a.op = 4)
  have countPrefix : ∀ n, n ≤ segs → segTotal t h n =
      (((ops.take (opSegs t h n).length).filter isRel).length : Int) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have room := Nat.mul_le_mul_right h hj
      have hr := Specie.Machines.TxWindows.row1_lt M j room
      rw [segTotal_succ, ih (by omega), opSegs_length_succ, segFlag_eq_row1 M M.layout j room]
      by_cases gate : Specie.Machines.OpDigest.opGate t (j * h + 1) = 0
      · have off : Specie.Machines.BridgeOpFold.bdGate t (j * h + 1) = 0 := by
          by_contra active
          obtain ⟨_, _, _, on, _⟩ := Specie.Machines.BridgeShape.bdGate_row M _ hr active
          exact on gate
        simp [gate, srel_zero_of_bdGate M M.layout j room off]
      · obtain ⟨hi, wordEq, _⟩ := spec_at_segment M H hP b hlink hncl j room gate
        have ix : (opSegs t h j).length < ops.length := hi
        have release := spec_op_release M j room gate _ wordEq
        have bit := (bools M).b 4375 (by decide) (j * h + 1) hr
        simp only [if_neg gate, List.take_succ, List.getElem?_eq_getElem ix,
          List.filter_append, List.length_append, Nat.cast_add]
        by_cases hit : ops[(opSegs t h j).length].op = 4
        · have flag := release.mp hit
          simp [isRel, hit, flag]
        · have flag : t.main (j * h + 1) 4375 = 0 := bit.resolve_right (fun h => hit (release.mpr h))
          simp [isRel, hit, flag]
  have len := (ExecLink.op_components H hP b hlink hncl).1
  rw [opRows_real M, opRows_eq_opSegs M segs le_rfl, List.length_map] at len
  simpa [len, ops, isRel, release_count_wire] using countPrefix segs le_rfl

/-- A body with no release yields zero release segments. -/
theorem segTotal_zero_of_body (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ ExecLink.LeafCollision t P H b)
    (hrel : b.releases = []) : segTotal t h segs = 0 := by
  simpa [hrel] using segTotal_of_body M H hP b hlink hncl

/-- A body with exactly one release yields exactly one release segment. -/
theorem segTotal_one_of_body (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ ExecLink.LeafCollision t P H b)
    (rl : Release) (hrel : b.releases = [rl]) : segTotal t h segs = 1 := by
  simpa [hrel] using segTotal_of_body M H hP b hlink hncl

end Specie.Machines.ReleaseBody
