
import Specie.Block.WireSeam

/-!
Word-level wire decoder `List Nat → Option WBlock` with a round-trip proof.

The composition theorem `Specie.Block.WireSeam.provable_implies_node_valid` is stated over a
structured `WBlock`. For it to hold over the wire, node and prover must recover the same block
from the same stream, with no parse ambiguity that could reintroduce a tx-boundary split. This
module gives a length-prefixed encoder and decoder, proves `decBlock (encBlock b) = some b`,
derives injectivity of the encoding, and lifts the composition theorem to word streams.

Scope: structured-level only. Word packing and the SHA-256 payload root binding stay external
premises; this is not the byte layout of the node's deserializer.
-/

set_option linter.unusedVariables false

namespace Specie.Wire


def encInput  (i : WInput)  : List Nat := [i.leaf, i.amount]
def encOutput (o : WOutput) : List Nat := [o.leaf, o.amount]
def encTx (t : WTx) : List Nat :=
  t.version :: t.inputs.length :: t.outputs.length :: t.expiry :: t.feeMax ::
    (t.inputs.flatMap encInput ++ t.outputs.flatMap encOutput)
def encBlock (b : WBlock) : List Nat := b.txs.length :: b.txs.flatMap encTx


def decInput : List Nat → Option (WInput × List Nat)
  | l :: a :: rest => some (⟨l, a⟩, rest)
  | _ => none
def decOutput : List Nat → Option (WOutput × List Nat)
  | l :: a :: rest => some (⟨l, a⟩, rest)
  | _ => none

/-- Decodes exactly n items with the given decoder, threading the remaining stream. -/
def decList {α} (dec : List Nat → Option (α × List Nat)) : Nat → List Nat → Option (List α × List Nat)
  | 0,     l => some ([], l)
  | n + 1, l =>
      match dec l with
      | some (x, l') =>
          match decList dec n l' with
          | some (xs, l'') => some (x :: xs, l'')
          | none => none
      | none => none

def decTx : List Nat → Option (WTx × List Nat)
  | ver :: nin :: nout :: exp :: fmax :: rest =>
      match decList decInput nin rest with
      | some (ins, r1) =>
          match decList decOutput nout r1 with
          | some (outs, r2) => some (⟨ver, ins, outs, exp, fmax⟩, r2)
          | none => none
      | none => none
  | _ => none

def decBlock : List Nat → Option WBlock
  | ntx :: rest =>
      match decList decTx ntx rest with
      | some (txs, _) => some ⟨txs⟩
      | none => none
  | _ => none


theorem decInput_enc (i : WInput) (rest : List Nat) :
    decInput (encInput i ++ rest) = some (i, rest) := rfl
theorem decOutput_enc (o : WOutput) (rest : List Nat) :
    decOutput (encOutput o ++ rest) = some (o, rest) := rfl

/-- A list round-trips through decList at its own length, given the element round-trip. -/
theorem decList_enc {α} (dec : List Nat → Option (α × List Nat)) (enc : α → List Nat)
    (hrt : ∀ x rest, dec (enc x ++ rest) = some (x, rest)) :
    ∀ (xs : List α) (rest : List Nat),
      decList dec xs.length (xs.flatMap enc ++ rest) = some (xs, rest) := by
  intro xs
  induction xs with
  | nil => intro rest; rfl
  | cons x xs ih =>
      intro rest
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decList, hrt x, ih rest]

theorem decTx_enc (t : WTx) (rest : List Nat) :
    decTx (encTx t ++ rest) = some (t, rest) := by
  obtain ⟨ver, ins, outs, exp, fmax⟩ := t
  have e1 : encTx ⟨ver, ins, outs, exp, fmax⟩ ++ rest
      = ver :: ins.length :: outs.length :: exp :: fmax ::
          (ins.flatMap encInput ++ (outs.flatMap encOutput ++ rest)) := by
    simp only [encTx, List.cons_append, List.append_assoc]
  rw [e1]
  simp only [decTx, decList_enc decInput encInput decInput_enc ins,
             decList_enc decOutput encOutput decOutput_enc outs]

theorem decBlock_enc (b : WBlock) : decBlock (encBlock b) = some b := by
  obtain ⟨txs⟩ := b
  have hl := decList_enc decTx encTx decTx_enc txs []
  simp only [List.append_nil] at hl
  simp only [encBlock, decBlock, hl]

/-- The block encoding is injective: distinct blocks cannot share a wire. -/
theorem encBlock_injective (b1 b2 : WBlock) (h : encBlock b1 = encBlock b2) : b1 = b2 := by
  have h1 := decBlock_enc b1
  rw [h, decBlock_enc b2] at h1
  exact (Option.some_inj).mp h1.symm


/-- provable implies node_valid for any word stream that decodes to the block. -/
theorem provable_implies_node_valid_wire
    (c : Ctx) (w : List Nat) (b : WBlock)
    (hdec : decBlock w = some b)
    (h : Provable c b) :
    NodeValid c b :=
  provable_implies_node_valid c b h

end Specie.Wire
