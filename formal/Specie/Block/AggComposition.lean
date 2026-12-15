import Specie.Block.AggWorkWeld

/-!
Conditional composition: what an accepted aggregate supplies to the native endpoint.

This module derives base-step fold facts: the three inputs that
`Specie.Block.ChainEndpoint.chained_one_block_of_endpoint` takes (the work equation, `work_weld`
and `AccChain`), in the shape that theorem wants them. It does not apply that theorem; the
application lives in `Specie.Block.AggFullHistory`. It is not a completed composition: the
register below separates retained trust assumptions, which stay boundaries, from temporary
application obligations, which are unfinished work.
-/

set_option autoImplicit false

namespace Specie.Block.AggComposition

open Specie.Block.AggInterface
open Specie.Block.AggDescent
open Specie.Block.AggWorkWeld


/-- The retained trust assumptions this model can state: soundness, the work field trace, history. -/
structure RetainedTrust (V : ProofSystem) (cfg : Config) : Prop where
  ps : Soundness V cfg
  work_field : WorkFieldTraceOf V cfg
  history : cfg.historyEnabled = true

/-- An accepted aggregate yields a base proof with decoded target, work equality and `AccChain`. -/
theorem fold_inputs_of_accepted {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true) (WF : WorkFieldTraceOf V cfg)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ (base : V.Proof) (wb : StepWitness V) (T : Nat),
      V.InnerVerified cfg.vkTag base
      ∧ VPath V cfg agg base
      ∧ StepConstraints V cfg (V.pisOf base) wb
      ∧ WorkComponents V cfg wb
      ∧ NBitsComponents V wb
      ∧ wb.cond = 0
      ∧ 0 < T
      ∧ Specie.Machines.PowSpec.targetOfNBits (wb.nbitsLo + 65536 * wb.nbitsHi) = some T
      ∧ Specie.Machines.WorkSpec.ofGroups wb.workGroups = Specie.Machines.WorkSpec.workFromTarget T
      ∧ Specie.Machines.WorkSpec.AccChain 1 (effEntering wb.cond wb.inner.cum) wb.workGroups (V.pisOf base).cum 0 0
      ∧ Specie.Machines.WorkSpec.ofGroups (V.pisOf base).cum = Specie.Machines.WorkSpec.workFromTarget T := by
  obtain ⟨base, wb, hvb, hvpath, hsc, hsk, hsw, hsb, hsn, hc0, -⟩ :=
    base_target_decodes S hist tip agg hacc
  have hdec : Specie.Machines.PowSpec.targetOfNBits (wb.nbitsLo + 65536 * wb.nbitsHi)
      = some (Specie.Block.NBitsGadget.beValue wb.targetBits) := step_target_bits_decode hsn
  obtain ⟨hpos, hval⟩ := work_weld_of_field WF hsw hsn hdec
  have hein : ∀ g, g < 16 → wb.cond * (wb.inner.cum.getD g 0) < Specie.Machines.WorkSpec.groupBase := by
    intro g _
    rw [hc0, Nat.zero_mul]
    unfold Specie.Machines.WorkSpec.groupBase; norm_num
  have hrange := (work24Range_of_field WF).work_groups_bounded wb hsw
  refine ⟨base, wb, Specie.Block.NBitsGadget.beValue wb.targetBits, hvb, hvpath, hsc, hsw, hsn, hc0,
    hpos, hdec, hval, acc_chain_of_step hsc hsw hrange hein, ?_⟩
  rw [cum_advance_base hsc hsw hrange hc0, hval]

/-- The same, taking the retained trust assumptions as one bundle. -/
theorem fold_inputs_of_accepted_trusted {V : ProofSystem} {cfg : Config}
    (RT : RetainedTrust V cfg)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ (base : V.Proof) (wb : StepWitness V) (T : Nat),
      V.InnerVerified cfg.vkTag base
      ∧ VPath V cfg agg base
      ∧ StepConstraints V cfg (V.pisOf base) wb
      ∧ WorkComponents V cfg wb
      ∧ NBitsComponents V wb
      ∧ wb.cond = 0
      ∧ 0 < T
      ∧ Specie.Machines.PowSpec.targetOfNBits (wb.nbitsLo + 65536 * wb.nbitsHi) = some T
      ∧ Specie.Machines.WorkSpec.ofGroups wb.workGroups = Specie.Machines.WorkSpec.workFromTarget T
      ∧ Specie.Machines.WorkSpec.AccChain 1 (effEntering wb.cond wb.inner.cum) wb.workGroups (V.pisOf base).cum 0 0
      ∧ Specie.Machines.WorkSpec.ofGroups (V.pisOf base).cum = Specie.Machines.WorkSpec.workFromTarget T :=
  fold_inputs_of_accepted RT.ps RT.history RT.work_field tip agg hacc

/-- Given the limbs equal a header's `nBits`, the decode is about that header's own field. -/
theorem retarget_to_header {V : ProofSystem} {wb : StepWitness V} (N : NBitsComponents V wb)
    {hdrNBits : Nat} (henc : wb.nbitsLo + 65536 * wb.nbitsHi = hdrNBits) :
    Specie.Machines.PowSpec.targetOfNBits hdrNBits = some (Specie.Block.NBitsGadget.beValue wb.targetBits) := by
  rw [← henc]; exact step_target_bits_decode N


namespace Usable

open Specie.Block.AggDescent.Usable

/-- At the model's own limbs the limbs equal the anchor `nBits` `0x1e010000`. -/
theorem o1_meetable_at_the_anchor (h hi c : Nat) :
    (wit h hi c).nbitsLo + 65536 * (wit h hi c).nbitsHi = 503382016 := by
  have h1 : (wit h hi c).nbitsLo = 0 := rfl
  have h2 : (wit h hi c).nbitsHi = 7681 := rfl
  rw [h1, h2]

theorem retarget_usable (h hi c : Nat) :
    Specie.Machines.PowSpec.targetOfNBits 503382016
      = some (Specie.Block.NBitsGadget.beValue (wit h hi c).targetBits) :=
  retarget_to_header (mk_sn h hi c) (o1_meetable_at_the_anchor h hi c)

end Usable


end Specie.Block.AggComposition
