import Specie.Block.TxLatch
import Specie.Machines.GateLedger

/-!
The two HeadCounts gates on the constructed trace.

At a transaction's end window, `HeadCounts.ogc2` and `ogc3` require the counters (columns 4827 and
4828) to equal the signed head's input and output counts. The head lanes W0F[0..1] carry the
record's n_in and n_out on row 1 of the transaction's first delete and are latched by columns
5423 and 5424; both counters and latches hold the transaction's counts at its end window.
This module proves both gates vanish modulo the prime on the constructed trace.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.HeadSat

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Block.TxLatch Specie.Machines.DigestSpend

/-- Both HeadCounts gates hold modulo the prime on the trace built from the witness selectors. -/
theorem head_counts_sat {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
    {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}
    (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.GateLedger.residual_head_counts := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hf01 : ∀ r, (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2963 = 0 ∨ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2963 = 1 := fun r => by
    rw [at_2963]
    show s.dSTXEW r = 0 ∨ s.dSTXEW r = 1
    rw [hstx]; unfold stxewAt; split_ifs <;> simp
  have hw0row : ∀ k, k < 6 → (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) 0 (2971 + k) = 0 := by
    intro k hk
    rw [frOf_w0f _ _ _ _ hk]
    show s.dW0F 0 k = 0
    rw [hw0]; unfold w0fOf; simp
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_head_counts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · intro r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    simp only [Specie.Extracted.HeadCounts.ogc2, mc]
    rw [Specie.Machines.HbOf.col_unb2963]
    show ((Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2963 * (Specie.Machines.ColBuilder.c4827 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c5423 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)) % 2130706433 = 0
    rcases hf01 r with hf | hf
    · rw [hf]; simp
    · obtain ⟨q, hqr, hqlen, hqs, hlnt⟩ := window_seg F hstx r hf
      obtain ⟨i, tx, htx, hst, hdec⟩ := lnt_state H b hsh q hlnt
      have c1 := (counts_core F q hqs hqlen tx hst).1
      have c2 := latch_core F hsh hw0 0 (by omega) (Specie.Machines.ColBuilder.c5423 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (by have := hw0row 0 (by omega); first | exact this | simpa [Specie.Machines.ColBuilder.c5423] using this)
        (by intro rr; show _ = _; simp only [Nat.add_zero]; show Specie.Machines.ColBuilder.c3444 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) * (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (rr + 1) 2971 + (1 - Specie.Machines.ColBuilder.c3444 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1)) * Specie.Machines.ColBuilder.c5423 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr = _; ring)
        q hqs hqlen i tx htx hdec
      rw [hf, hqr, c1, c2]
      simp [w0Lane]
  · intro r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    simp only [Specie.Extracted.HeadCounts.ogc3, mc]
    rw [Specie.Machines.HbOf.col_unb2963]
    show ((Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2963 * (Specie.Machines.ColBuilder.c4828 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c5424 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)) % 2130706433 = 0
    rcases hf01 r with hf | hf
    · rw [hf]; simp
    · obtain ⟨q, hqr, hqlen, hqs, hlnt⟩ := window_seg F hstx r hf
      obtain ⟨i, tx, htx, hst, hdec⟩ := lnt_state H b hsh q hlnt
      have c1 := (counts_core F q hqs hqlen tx hst).2
      have c2 := latch_core F hsh hw0 1 (by omega) (Specie.Machines.ColBuilder.c5424 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (by have := hw0row 1 (by omega); first | exact this | simpa [Specie.Machines.ColBuilder.c5424] using this)
        (by intro rr; show _ = _; show Specie.Machines.ColBuilder.c3444 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1) * (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (rr + 1) (2971 + 1) + (1 - Specie.Machines.ColBuilder.c3444 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1)) * Specie.Machines.ColBuilder.c5424 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr = _; ring)
        q hqs hqlen i tx htx hdec
      rw [hf, hqr, c1, c2]
      simp [w0Lane]

end Specie.Block.HeadSat
