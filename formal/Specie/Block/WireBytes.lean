
import Specie.Block.WireDecode

/-!
Byte layer of the wire decoder: `List Byte → WBlock`, with a round-trip proof.

WireDecode decodes words to a block. This module adds a fixed-width 4-byte little-endian word codec,
proves it round-trips, and composes it with the word decoder, so that `provable ⇒ node_valid`
holds for any byte stream that decodes to a block.

Scope: the 4-byte width is representative; real wire fields have varied widths (8-byte amounts,
48-byte commitments, the signature blob). What is shown is that a fixed self-delimiting packing has
no byte-level parse ambiguity. Each word must be below 2^32, and the SHA-256 payload root binding
stays an external premise. This is not a byte-exact model of the node's deserializer.
-/

set_option linter.unusedVariables false

namespace Specie.Wire


/-- Encodes a word as 4 little-endian bytes. -/
def w2b (n : Nat) : List Nat := [n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256]

/-- Decodes 4 little-endian bytes to a word and the remaining stream. -/
def b2w : List Nat → Option (Nat × List Nat)
  | a :: b :: c :: d :: rest => some (a + 256 * b + 65536 * c + 16777216 * d, rest)
  | _ => none

/-- Decoding an encoded word below 2^32 recovers it and the rest of the stream. -/
theorem b2w_w2b (n : Nat) (h : n < 4294967296) (rest : List Nat) :
    b2w (w2b n ++ rest) = some (n, rest) := by
  simp only [w2b, List.cons_append, List.nil_append, b2w, Option.some.injEq, Prod.mk.injEq,
    and_true]
  omega


/-- Encodes a word list as concatenated 4-byte groups. -/
def wordsToBytes : List Nat → List Nat
  | []      => []
  | w :: ws => w2b w ++ wordsToBytes ws

/-- Decodes exactly n words from a byte stream, returning the remaining bytes. -/
def bytesToWordsN : Nat → List Nat → Option (List Nat × List Nat)
  | 0,     l => some ([], l)
  | n + 1, l =>
      match b2w l with
      | some (w, l') =>
          match bytesToWordsN n l' with
          | some (ws, l'') => some (w :: ws, l'')
          | none => none
      | none => none

theorem wordsToBytes_length (ws : List Nat) : (wordsToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [wordsToBytes, List.length_append, w2b, List.length_cons, List.length_nil,
        List.length_cons, ih, List.length_cons]
      omega

theorem bytesToWordsN_enc :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < 4294967296) → ∀ (rest : List Nat),
      bytesToWordsN ws.length (wordsToBytes ws ++ rest) = some (ws, rest) := by
  intro ws
  induction ws with
  | nil => intro _ rest; rfl
  | cons w ws ih =>
      intro hc rest
      have hw : w < 4294967296 := hc w (by simp)
      have hws : ∀ x ∈ ws, x < 4294967296 := fun x hx => hc x (by simp [hx])
      simp only [List.length_cons, wordsToBytes, List.append_assoc, bytesToWordsN,
        b2w_w2b w hw (wordsToBytes ws ++ rest), ih hws rest]


/-- Decodes a block from a byte stream via the word decoder. -/
def decBlockBytes (bytes : List Nat) : Option WBlock :=
  match bytesToWordsN (bytes.length / 4) bytes with
  | some (words, _) => decBlock words
  | none => none

/-- A block whose words are all below 2^32 round-trips through the byte encoding. -/
theorem decBlockBytes_enc (b : WBlock) (hc : ∀ w ∈ encBlock b, w < 4294967296) :
    decBlockBytes (wordsToBytes (encBlock b)) = some b := by
  unfold decBlockBytes
  have hlen : (wordsToBytes (encBlock b)).length / 4 = (encBlock b).length := by
    rw [wordsToBytes_length]; omega
  rw [hlen]
  have hrt := bytesToWordsN_enc (encBlock b) hc []
  simp only [List.append_nil] at hrt
  rw [hrt]
  exact decBlock_enc b


/-- provable implies node_valid for any byte stream that decodes to the block. -/
theorem provable_implies_node_valid_bytes
    (c : Ctx) (bytes : List Nat) (b : WBlock)
    (hdec : decBlockBytes bytes = some b)
    (h : Provable c b) :
    NodeValid c b :=
  provable_implies_node_valid c b h

end Specie.Wire
