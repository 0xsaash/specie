import FullV2W.Adapter

/-!
Top-level result of the wire-decoder correspondence: `attestation` concludes
`WireCorrespondence` between the Rust decoder and the model decoder under named assumptions,
and `attestation_not_vacuous` shows its tail hypothesis can be met.

The `#print axioms` lines put both theorems' axiom sets into the build output, which exposes a
`sorry` reached through a helper lemma. The repository gate rejects any module whose output
contains `sorryAx`, and the attestation check compares the axiom sets with the expected list.
-/

namespace Specie.AeneasWire
open Aeneas Aeneas.Std Result
open Specie.CV2 Specie.Block.BodyWireDecode
open Specie.Machines.LockAuth (Word)
open Specie.Protocol (Tx Release)
open specie_prover

/-- The Rust decoder corresponds to the model decoder under the stated reader assumptions. -/
theorem attestation {Sig : Type}
    (fieldToInt : p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters → Int)
    (mkTx : tx_wire.WireTx → Tx Sig) (mkRel : tx_wire.WireReleaseGross → Release)
    (mkWit : tx_wire.WireBatchWitness → WireWitness)
    (wordOf : Std.Array Std.U8 48#usize → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (wordOfBytes : List Std.U8 → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (modelWord : BodyBytes → Word)
    (hwordok : ∀ a, ∃ o, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok o)
    (hfaith : ∀ a w, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some w) →
      w = wordOf a)
    (hwagree : ∀ a : Std.Array Std.U8 48#usize, wordOfBytes a.val = wordOf a)
    (hmodel : ∀ l : List Std.U8,
      rustDecode.wordOfArray fieldToInt (wordOfBytes l) = modelWord (listBytesOf l))
    (tailOf : List Std.U8 → Option (TailTuple × List Std.U8))
    (htail : TailAgrees tailOf) :
    WireCorrespondence fieldToInt mkTx mkRel mkWit modelWord 4294967295
      (tailFrom mkTx mkRel mkWit tailOf) :=
  wire_correspondence_of_assumptions fieldToInt mkTx mkRel mkWit wordOf wordOfBytes modelWord
    hwordok hfaith hwagree hmodel tailOf htail

/-- `TailAgrees` is satisfiable whenever `TailLocal` holds. -/
theorem attestation_not_vacuous (hloc : TailLocal) : ∃ t, TailAgrees t :=
  tailAgrees_satisfiable_of_local hloc

end Specie.AeneasWire

#print axioms Specie.AeneasWire.attestation
#print axioms Specie.AeneasWire.attestation_not_vacuous
