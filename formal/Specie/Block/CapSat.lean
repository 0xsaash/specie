import Specie.Block.TxCountsRows
import Specie.Machines.GateLedger
import Specie.Machines.Lemmas

/-!
The two Cap gates hold on the constructed trace.
At a transaction's end window the gates require n_in + (the 6 bits of 32 - n_in) = 32,
and the same for n_out. The bit columns are defined by the trace builder (bit k of 32 - n_in
and of 32 - n_out, gated by the window flag), and the counters are the transaction's
(n_in, n_out) at that window, both at most 32. The per-bit column lemmas unfold the builder;
cap_alg is the arithmetic core and cap_sat assembles the satisfaction of both gates.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.CapSat

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Machines.Lemmas

theorem cap_in_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4829 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4827 fr pp pub r) / 1) % 2) := rfl

theorem cap_in_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4830 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4827 fr pp pub r) / 2) % 2) := rfl

theorem cap_in_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4831 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4827 fr pp pub r) / 4) % 2) := rfl

theorem cap_in_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4832 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4827 fr pp pub r) / 8) % 2) := rfl

theorem cap_in_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4833 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4827 fr pp pub r) / 16) % 2) := rfl

theorem cap_in_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4834 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4827 fr pp pub r) / 32) % 2) := rfl

theorem cap_out_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4835 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4828 fr pp pub r) / 1) % 2) := rfl

theorem cap_out_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4836 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4828 fr pp pub r) / 2) % 2) := rfl

theorem cap_out_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4837 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4828 fr pp pub r) / 4) % 2) := rfl

theorem cap_out_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4838 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4828 fr pp pub r) / 8) % 2) := rfl

theorem cap_out_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4839 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4828 fr pp pub r) / 16) % 2) := rfl

theorem cap_out_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4840 fr pp pub r = fr r 2963 * (((32 - Specie.Machines.ColBuilder.c4828 fr pp pub r) / 32) % 2) := rfl


/-- Arithmetic core of both Cap gates: flag times (x plus its complement bits minus 32) is zero. -/
theorem cap_alg (f x : Int) (hf : f = 0 ∨ f = 1) (hx : f = 1 → 0 ≤ x ∧ x ≤ 32) :
    f * (x + ((((((0 + (f * (((32 - x) / 1) % 2)) * 1) + (f * (((32 - x) / 2) % 2)) * 2) + (f * (((32 - x) / 4) % 2)) * 4) + (f * (((32 - x) / 8) % 2)) * 8) + (f * (((32 - x) / 16) % 2)) * 16) + (f * (((32 - x) / 32) % 2)) * 32) - 32) = 0 := by
  rcases hf with rfl | rfl
  · simp
  · obtain ⟨h0, h1⟩ := hx rfl
    have : x + ((((((0 + (1 * (((32 - x) / 1) % 2)) * 1) + (1 * (((32 - x) / 2) % 2)) * 2) + (1 * (((32 - x) / 4) % 2)) * 4) + (1 * (((32 - x) / 8) % 2)) * 8) + (1 * (((32 - x) / 16) % 2)) * 16) + (1 * (((32 - x) / 32) % 2)) * 32) - 32 = 0 := by omega
    simp only [one_mul] at this ⊢
    exact this

/-- Both Cap gates are satisfied on the constructed trace, given input and output counts of at most 32. -/
theorem cap_sat {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
    {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}
    (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.GateLedger.residual_cap_gates := by
  have hf01 : ∀ r, (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2963 = 0 ∨ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2963 = 1 := fun r => by
    rw [at_2963]
    show s.dSTXEW r = 0 ∨ s.dSTXEW r = 1
    rw [hstx]; unfold stxewAt; split_ifs <;> simp
  have hwin : ∀ r, (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2963 = 1 →
      0 ≤ Specie.Machines.ColBuilder.c4827 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ∧ Specie.Machines.ColBuilder.c4827 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 32
      ∧ 0 ≤ Specie.Machines.ColBuilder.c4828 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ∧ Specie.Machines.ColBuilder.c4828 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 32 := by
    intro r hr
    obtain ⟨i, tx, htx, e1, e2⟩ := Specie.Block.TxCountsRows.counts_at_window F hsh hstx r hr
    have := hbound tx (List.mem_of_getElem? htx)
    rw [e1, e2]
    omega
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_cap_gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · intro r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    simp only [Specie.Extracted.Cap.ogc0, mc]
    rw [cap_in_0, cap_in_1, cap_in_2, cap_in_3, cap_in_4, cap_in_5, col4827, Specie.Machines.HbOf.col_unb2963]
    have hh := hwin r
    have hff := hf01 r
    generalize (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2963 = f at *
    generalize Specie.Machines.ColBuilder.c4827 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = x at *
    rcases hff with p | p
    · subst p; simp
    · subst p
      obtain ⟨a0, a1, a2, a3⟩ := hh rfl
      simp only [one_mul]
      omega
  · intro r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    simp only [Specie.Extracted.Cap.ogc1, mc]
    rw [cap_out_0, cap_out_1, cap_out_2, cap_out_3, cap_out_4, cap_out_5, col4828, Specie.Machines.HbOf.col_unb2963]
    have hh := hwin r
    have hff := hf01 r
    generalize (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2963 = f at *
    generalize Specie.Machines.ColBuilder.c4828 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = x at *
    rcases hff with p | p
    · subst p; simp
    · subst p
      obtain ⟨a0, a1, a2, a3⟩ := hh rfl
      clear a0 a1
      have a0 := a2
      have a1 := a3
      simp only [one_mul]
      omega

end Specie.Block.CapSat
