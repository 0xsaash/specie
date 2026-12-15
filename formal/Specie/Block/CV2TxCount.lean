import Specie.Protocol.ValidBlock
import Mathlib.Tactic

/-!
Transaction-count bound for a decoded body, with each supporting fact named.

The body gate requires fewer than 2130706432 transactions, but the production decoder reads
the count as a u32 with no cap. The bound follows from four unrelated facts: (P1) the decoded
list's length is the count the parser looped over; (P2) every accepted transaction record is at
least 19 bytes; (P3) the records are disjoint and lie inside the body; (P4) the node caps the
body at MAX_PAYLOAD.

(P2) to (P4) are the fields of ParseSizeLinks, so a caller supplies them by name rather than
asserting the arithmetic. All four are correspondence obligations; none is proved here.
-/

set_option autoImplicit false

namespace Specie.CV2

/-- The node's cap on the raw body length in bytes. -/
def MAX_PAYLOAD : Nat := 33488896

/-- The fewest bytes a transaction record can occupy: 1+1+1+8+8. -/
def WIRE_FIXED : Nat := 19

/-- The strict upper bound on transaction count the body gate demands. -/
def TX_COUNT_BOUND : Nat := 2130706432

/-- Minimum record size, disjoint records within the body, and the body cap. -/
structure ParseSizeLinks (n consumed bodyBytes : Nat) : Prop where
  min_record : WIRE_FIXED * n ≤ consumed
  consumed_le_body : consumed ≤ bodyBytes
  body_le_cap : bodyBytes ≤ MAX_PAYLOAD

/-- Under ParseSizeLinks the transaction count is below TX_COUNT_BOUND. -/
theorem count_lt_of_links {n consumed bodyBytes : Nat} (L : ParseSizeLinks n consumed bodyBytes) :
    n < TX_COUNT_BOUND := by
  obtain ⟨h1, h2, h3⟩ := L
  simp only [WIRE_FIXED, MAX_PAYLOAD, TX_COUNT_BOUND] at *
  omega

/-- A capped body holds at most 1762573 transaction records. -/
theorem count_max_under_cap {n consumed bodyBytes : Nat} (L : ParseSizeLinks n consumed bodyBytes) :
    n ≤ 1762573 := by
  obtain ⟨h1, h2, h3⟩ := L
  simp only [WIRE_FIXED, MAX_PAYLOAD] at *
  omega


/-- The body gate's count conjunct from the size links and the identification. -/
theorem bodyGate_count {Sig : Type} {txs : List (Protocol.Tx Sig)} {n consumed bodyBytes : Nat}
    (hid : txs.length = n)
    (L : ParseSizeLinks n consumed bodyBytes) :
    txs.length < TX_COUNT_BOUND := by
  rw [hid]; exact count_lt_of_links L

/-- The same, with the count taken as the list's own length. -/
theorem bodyGate_count' {Sig : Type} {txs : List (Protocol.Tx Sig)} {consumed bodyBytes : Nat}
    (L : ParseSizeLinks txs.length consumed bodyBytes) :
    txs.length < TX_COUNT_BOUND :=
  count_lt_of_links L


/-- The size links are jointly satisfiable at a count of 1762573. -/
theorem links_satisfiable : ParseSizeLinks 1762573 33488887 33488896 :=
  { min_record := by simp only [WIRE_FIXED]; omega
    consumed_le_body := by omega
    body_le_cap := by simp only [MAX_PAYLOAD]; omega }

/-- One more record than 1762573 would exceed MAX_PAYLOAD. -/
theorem count_max_is_tight : WIRE_FIXED * (1762573 + 1) > MAX_PAYLOAD := by
  simp only [WIRE_FIXED, MAX_PAYLOAD]; omega

end Specie.CV2
