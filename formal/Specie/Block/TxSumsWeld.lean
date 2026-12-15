import Specie.Block.OutSum

/-!
The four TxSums welds: on the last real row, the input and output amount-limb accumulators
equal the public AIN and AOUT cells.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.TxSumsWeld

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.DigestSpend Specie.Block.DelSum Specie.Block.OutSum

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem last_row (hh : 2 ≤ h) (hs : 1 ≤ segs) (r : Nat) (hr : Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 1) :
    r = (segs - 1) * h + (h - 1) := by
  rw [Specie.Machines.EnvOf.pp_8] at hr
  by_cases hc : r + 1 = segs * h
  · obtain ⟨q, rfl⟩ : ∃ q, segs = q + 1 := ⟨segs - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rw [Nat.add_mul, Nat.one_mul] at hc
    omega
  · simp [hc] at hr

theorem txsums_welds (F : RecFacts H b T segs h n s wired pub rest) (hseg2 : 2 ≤ segs)
    (p38 : pub 38 = (b.txs.map (fun tx => (tx.inputs.map (fun i => lo16 i.coin.amount)).sum)).sum)
    (p39 : pub 39 = (b.txs.map (fun tx => (tx.inputs.map (fun i => hi16 i.coin.amount)).sum)).sum)
    (p40 : pub 40 = (b.txs.map (fun tx => (tx.outputs.map (fun o => lo16 o.coin.amount)).sum + lo16 (Specie.Gen.PubOfBlock.lockAmount tx.kind))).sum)
    (p41 : pub 41 = (b.txs.map (fun tx => (tx.outputs.map (fun o => hi16 o.coin.amount)).sum + hi16 (Specie.Gen.PubOfBlock.lockAmount tx.kind))).sum) :
    (∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 1 → Specie.Machines.ColBuilder.col 527 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 38)
    ∧ (∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 1 → Specie.Machines.ColBuilder.col 528 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 39)
    ∧ (∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 1 → Specie.Machines.ColBuilder.col 529 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 40)
    ∧ (∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 1 → Specie.Machines.ColBuilder.col 530 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 41) := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hs : 1 ≤ segs := by omega
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [last_row h2 hs r hr, p38, Specie.Machines.ColBuilder.col_527]
    exact ain_total F hseg2 0 (Or.inl rfl) _ (by simp [Specie.Machines.ColBuilder.c527]) (fun r => by simp only [Specie.Machines.ColBuilder.c527]; ring)
  · rw [last_row h2 hs r hr, p39, Specie.Machines.ColBuilder.col_528]
    exact ain_total F hseg2 1 (Or.inr rfl) _ (by simp [Specie.Machines.ColBuilder.c528]) (fun r => by simp only [Specie.Machines.ColBuilder.c528]; ring)
  · rw [last_row h2 hs r hr, p40, Specie.Machines.ColBuilder.col_529]
    exact aout_total F hseg2 0 (Or.inl rfl) _ (by simp only [Specie.Machines.ColBuilder.c529, Ecoef]) (fun r => by simp only [Specie.Machines.ColBuilder.c529, Ecoef]; ring)
  · rw [last_row h2 hs r hr, p41, Specie.Machines.ColBuilder.col_530]
    exact aout_total F hseg2 1 (Or.inr rfl) _ (by simp only [Specie.Machines.ColBuilder.c530, Ecoef]) (fun r => by simp only [Specie.Machines.ColBuilder.c530, Ecoef]; ring)

end Specie.Block.TxSumsWeld
