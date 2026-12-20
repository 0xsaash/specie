import Aeneas
import FullV2W.Coinbase
import FullV2W.LeBridge

/-!
Facts about the production decoder `tx_wire.producer_body_batch_v2_rec`.
It is the recursive twin of `deserialize_producer_body_batch_v2`, the decoder the fold calls;
boundary harnesses check that it preserves the behaviour of production's own code.
The axiom audit of these theorems lists the three opaque tail parsers (`parse_tx`,
`parse_matured`, `deserialize_batch_witnesses`) because they occur in the definition of the
decoder, even where the proof never reaches them. The audit is sound but over-reports: it is
not the proof's trust footprint.
-/

namespace Specie.AeneasWire
open Aeneas Aeneas.Std Result
open specie_prover

/-- A body shorter than eight bytes is rejected before anything else is read. -/
theorem decoder_rejects_short_emission (bytes : Slice Std.U8)
    (hshort : bytes.length < 8) :
    tx_wire.producer_body_batch_v2_rec bytes
      ⦃ res => res = none ⦄ := by
  unfold tx_wire.producer_body_batch_v2_rec
  step* by scalar_tac
  rcases r_post with ⟨amt, hamt, hcur, hfit⟩ | ⟨herr, hieq, hlt⟩
  · omega
  · simp only [herr, core.result.Result.ok,
               core.option.Option.Insts.CoreOpsTry_traitTry.branch,
               core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    step*

/-- A body whose leading emission exceeds `MAXCB * A_MAX` is rejected, whatever follows. -/
theorem decoder_rejects_large_emission (bytes : Slice Std.U8) (amt : Std.U64)
    (hread : tx_wire.Cur.u64 { b := bytes, i := 0#usize }
               = Aeneas.Std.Result.ok (.Ok amt, { b := bytes, i := 8#usize }))
    (hbig : 2 * ((1 <<< 32) - 1) < amt.val) :
    tx_wire.producer_body_batch_v2_rec bytes ⦃ res => res = none ⦄ := by
  unfold tx_wire.producer_body_batch_v2_rec
  rw [hread]
  simp only [core.result.Result.ok,
             core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  unfold state_machine.MAXCB hash.A_MAX
  step* by omega
  all_goals (first | omega | step*)


end Specie.AeneasWire
