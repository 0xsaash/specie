import Specie.Block.SecShard4
import Specie.Block.SecShard12
import Specie.Block.SecShard16
import Specie.Block.SecShard18
import Specie.Block.SecShard19
import Specie.Block.SecShard20
import Specie.Block.EraBps
import Specie.Gen.ExtractedSecDiv

/-!
The three security-fee division gates, satisfied for every era rate.
Combines the per-era-rate shards (rates 4, 12, 16, 18, 19, 20) into one satisfaction theorem.
It has no ledger dependency, so a ledger regeneration does not recompile it.
-/


set_option maxHeartbeats 8000000

namespace Specie.Block.SecAlg

theorem sec_gates_sat {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (ht : Int) (hht : 0 ≤ ht)
    (h1 : pub 118 + 65536 * pub 119 = ht)
    (hf01 : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1)
    (hwin : ∀ r, fr r 2963 = 1 → (0 ≤ Specie.Machines.ColBuilder.c538 fr pp pub r ∧ Specie.Machines.ColBuilder.c538 fr pp pub r ≤ 65535 * 32)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c539 fr pp pub r ∧ Specie.Machines.ColBuilder.c539 fr pp pub r ≤ 65535 * 32)) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub)
      [Specie.Extracted.Emission.ogc3, Specie.Extracted.Emission.ogc4, Specie.Extracted.SecDiv.ogc2] := by
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  have hera := fun r => Specie.Block.EraBps.era_bps_val fr pp pub ht hht h1 r
  rcases Specie.Machines.SecFee.rate_cases ht with h | h | h | h | h | h
  · rcases hg with rfl | rfl | rfl
    · exact Specie.Block.SecShard4.secg3_4 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard4.secg4_4 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard4.secg2_4 fr pp pub ht hht h1 hf01 hwin
  · rcases hg with rfl | rfl | rfl
    · exact Specie.Block.SecShard12.secg3_12 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard12.secg4_12 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard12.secg2_12 fr pp pub ht hht h1 hf01 hwin
  · rcases hg with rfl | rfl | rfl
    · exact Specie.Block.SecShard16.secg3_16 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard16.secg4_16 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard16.secg2_16 fr pp pub ht hht h1 hf01 hwin
  · rcases hg with rfl | rfl | rfl
    · exact Specie.Block.SecShard18.secg3_18 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard18.secg4_18 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard18.secg2_18 fr pp pub ht hht h1 hf01 hwin
  · rcases hg with rfl | rfl | rfl
    · exact Specie.Block.SecShard19.secg3_19 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard19.secg4_19 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard19.secg2_19 fr pp pub ht hht h1 hf01 hwin
  · rcases hg with rfl | rfl | rfl
    · exact Specie.Block.SecShard20.secg3_20 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard20.secg4_20 fr pp pub ht hht h1 hf01 hwin (fun r => (hera r).1.trans h) (fun r => (hera r).2.trans h)
    · exact Specie.Block.SecShard20.secg2_20 fr pp pub ht hht h1 hf01 hwin

end Specie.Block.SecAlg
