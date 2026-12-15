import Specie.Block.SecCols
import Specie.Gen.ExtractedAcbBind

/-!
The two coinbase-carry gates, as an arithmetic fact about the block's last row.

The gates (AcbBind.ogc4 and ogc5) state at the last row (pp 8) that the coinbase total equals
emission plus the sum of security fees plus 2 * releases, as a two-limb comparison. The signed
borrow Q = X / 2^16 between the limbs is held in 12 range bits shifted by 2048. The borrow is
builder-defined from the accumulators, so each gate reduces to arithmetic once the limb equation
X + 2^16 * Y = 0 holds and Q fits 12 bits. There is no dependency on the ledger.
The col* lemmas unfold the column builder; acb_alg shows both gates hold modulo p.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.AcbAlg

open Specie.Machines.ColBuilder (col)

theorem col5978 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5978 fr pp pub r = Specie.Machines.ColBuilder.c5978 fr pp pub r := rfl

theorem col5979 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5979 fr pp pub r = Specie.Machines.ColBuilder.c5979 fr pp pub r := rfl

theorem col5980 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5980 fr pp pub r = Specie.Machines.ColBuilder.c5980 fr pp pub r := rfl

theorem col5981 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5981 fr pp pub r = Specie.Machines.ColBuilder.c5981 fr pp pub r := rfl

theorem col5982 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5982 fr pp pub r = Specie.Machines.ColBuilder.c5982 fr pp pub r := rfl

theorem col5983 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5983 fr pp pub r = Specie.Machines.ColBuilder.c5983 fr pp pub r := rfl

theorem col5984 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5984 fr pp pub r = Specie.Machines.ColBuilder.c5984 fr pp pub r := rfl

theorem col5985 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5985 fr pp pub r = Specie.Machines.ColBuilder.c5985 fr pp pub r := rfl

theorem col5986 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5986 fr pp pub r = Specie.Machines.ColBuilder.c5986 fr pp pub r := rfl

theorem col5987 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5987 fr pp pub r = Specie.Machines.ColBuilder.c5987 fr pp pub r := rfl

theorem col5988 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5988 fr pp pub r = Specie.Machines.ColBuilder.c5988 fr pp pub r := rfl

theorem col5989 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5989 fr pp pub r = Specie.Machines.ColBuilder.c5989 fr pp pub r := rfl

theorem col531 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 531 fr pp pub r = Specie.Machines.ColBuilder.c531 fr pp pub r := rfl

theorem col532 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 532 fr pp pub r = Specie.Machines.ColBuilder.c532 fr pp pub r := rfl

theorem col5941 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5941 fr pp pub r = Specie.Machines.ColBuilder.c5941 fr pp pub r := rfl

theorem col5942 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5942 fr pp pub r = Specie.Machines.ColBuilder.c5942 fr pp pub r := rfl

theorem col5388 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5388 fr pp pub r = Specie.Machines.ColBuilder.c5388 fr pp pub r := rfl

theorem col_unb4375 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4375 fr pp pub r = fr r 4375 := Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

theorem col6058 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6058 fr pp pub r = Specie.Machines.ColBuilder.c6058 fr pp pub r := rfl

theorem col6059 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6059 fr pp pub r = Specie.Machines.ColBuilder.c6059 fr pp pub r := rfl

theorem col6060 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6060 fr pp pub r = Specie.Machines.ColBuilder.c6060 fr pp pub r := rfl

theorem col6061 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6061 fr pp pub r = Specie.Machines.ColBuilder.c6061 fr pp pub r := rfl

/-- The 12 low bits of v, weighted by powers of two, sum to v mod 4096. -/
theorem bits12 (v : Int) : 0 + (v / 1 % 2) * 1 + (v / 2 % 2) * 2 + (v / 4 % 2) * 4 + (v / 8 % 2) * 8 + (v / 16 % 2) * 16 + (v / 32 % 2) * 32 + (v / 64 % 2) * 64 + (v / 128 % 2) * 128 + (v / 256 % 2) * 256 + (v / 512 % 2) * 512 + (v / 1024 % 2) * 1024 + (v / 2048 % 2) * 2048 = v % 4096 := by omega

/-- Both coinbase-carry gates hold when the last-row limb equation and range window do. -/
theorem acb_alg {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hp8 : ∀ r, pp r 8 = 0 ∨ pp r 8 = 1)
    (hwin : ∀ r, pp r 8 = 1 →
      (-(2048 * 65536) ≤ (Specie.Machines.ColBuilder.c531 fr pp pub r - pub 24) - (Specie.Machines.ColBuilder.c5941 fr pp pub r + fr r 2963 * Specie.Machines.ColBuilder.c5864 fr pp pub r)
          - (Specie.Machines.ColBuilder.c6060 fr pp pub r + Specie.Machines.ColBuilder.c6058 fr pp pub r))
      ∧ ((Specie.Machines.ColBuilder.c531 fr pp pub r - pub 24) - (Specie.Machines.ColBuilder.c5941 fr pp pub r + fr r 2963 * Specie.Machines.ColBuilder.c5864 fr pp pub r)
          - (Specie.Machines.ColBuilder.c6060 fr pp pub r + Specie.Machines.ColBuilder.c6058 fr pp pub r) < 2048 * 65536)
      ∧ ((Specie.Machines.ColBuilder.c531 fr pp pub r - pub 24) - (Specie.Machines.ColBuilder.c5941 fr pp pub r + fr r 2963 * Specie.Machines.ColBuilder.c5864 fr pp pub r)
          - (Specie.Machines.ColBuilder.c6060 fr pp pub r + Specie.Machines.ColBuilder.c6058 fr pp pub r))
        + 65536 * ((Specie.Machines.ColBuilder.c532 fr pp pub r - pub 25) - (Specie.Machines.ColBuilder.c5942 fr pp pub r + fr r 2963 * Specie.Machines.ColBuilder.c5865 fr pp pub r) - (Specie.Machines.ColBuilder.c6061 fr pp pub r + Specie.Machines.ColBuilder.c6059 fr pp pub r)) = 0) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) [Specie.Extracted.AcbBind.ogc4, Specie.Extracted.AcbBind.ogc5] := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  have mp : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pp r c = pp r c := fun _ _ => rfl
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · intro r hr
    have h8 := hp8 r
    have hw := hwin r
    simp only [Specie.Extracted.AcbBind.ogc4, mc, hP, col5978, col5979, col5980, col5981, col5982, col5983, col5984, col5985, col5986, col5987, col5988, col5989, col531, col532, col5941, col5942, col6058, col6059, col6060, col6061, Specie.Block.SecCols.col5864, Specie.Block.SecCols.col5865, Specie.Machines.HbOf.col_unb2963, mp, Specie.Machines.ColBuilder.c5978, Specie.Machines.ColBuilder.c5979, Specie.Machines.ColBuilder.c5980, Specie.Machines.ColBuilder.c5981, Specie.Machines.ColBuilder.c5982, Specie.Machines.ColBuilder.c5983, Specie.Machines.ColBuilder.c5984, Specie.Machines.ColBuilder.c5985, Specie.Machines.ColBuilder.c5986, Specie.Machines.ColBuilder.c5987, Specie.Machines.ColBuilder.c5988, Specie.Machines.ColBuilder.c5989]
    rcases h8 with h8 | h8
    · simp [h8]
    · obtain ⟨hx0, hx1, hxy⟩ := hw h8
      simp only [h8, one_mul]
      generalize hxdef : (Specie.Machines.ColBuilder.c531 fr pp pub r - pub 24 - (Specie.Machines.ColBuilder.c5941 fr pp pub r + fr r 2963 * Specie.Machines.ColBuilder.c5864 fr pp pub r) - (Specie.Machines.ColBuilder.c6060 fr pp pub r + Specie.Machines.ColBuilder.c6058 fr pp pub r)) = X at *
      generalize hydef : (Specie.Machines.ColBuilder.c532 fr pp pub r - pub 25 - (Specie.Machines.ColBuilder.c5942 fr pp pub r + fr r 2963 * Specie.Machines.ColBuilder.c5865 fr pp pub r) - (Specie.Machines.ColBuilder.c6061 fr pp pub r + Specie.Machines.ColBuilder.c6059 fr pp pub r)) = Y at *
      omega
  · intro r hr
    have h8 := hp8 r
    have hw := hwin r
    simp only [Specie.Extracted.AcbBind.ogc5, mc, hP, col5978, col5979, col5980, col5981, col5982, col5983, col5984, col5985, col5986, col5987, col5988, col5989, col531, col532, col5941, col5942, col6058, col6059, col6060, col6061, Specie.Block.SecCols.col5864, Specie.Block.SecCols.col5865, Specie.Machines.HbOf.col_unb2963, mp, Specie.Machines.ColBuilder.c5978, Specie.Machines.ColBuilder.c5979, Specie.Machines.ColBuilder.c5980, Specie.Machines.ColBuilder.c5981, Specie.Machines.ColBuilder.c5982, Specie.Machines.ColBuilder.c5983, Specie.Machines.ColBuilder.c5984, Specie.Machines.ColBuilder.c5985, Specie.Machines.ColBuilder.c5986, Specie.Machines.ColBuilder.c5987, Specie.Machines.ColBuilder.c5988, Specie.Machines.ColBuilder.c5989]
    rcases h8 with h8 | h8
    · simp [h8]
    · obtain ⟨hx0, hx1, hxy⟩ := hw h8
      simp only [h8, one_mul]
      generalize hxdef : (Specie.Machines.ColBuilder.c531 fr pp pub r - pub 24 - (Specie.Machines.ColBuilder.c5941 fr pp pub r + fr r 2963 * Specie.Machines.ColBuilder.c5864 fr pp pub r) - (Specie.Machines.ColBuilder.c6060 fr pp pub r + Specie.Machines.ColBuilder.c6058 fr pp pub r)) = X at *
      generalize hydef : (Specie.Machines.ColBuilder.c532 fr pp pub r - pub 25 - (Specie.Machines.ColBuilder.c5942 fr pp pub r + fr r 2963 * Specie.Machines.ColBuilder.c5865 fr pp pub r) - (Specie.Machines.ColBuilder.c6061 fr pp pub r + Specie.Machines.ColBuilder.c6059 fr pp pub r)) = Y at *
      omega

end Specie.Block.AcbAlg
