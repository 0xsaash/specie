import Specie.Block.TxExact
import Specie.Block.EraBps
import Specie.Block.FeeGlue

/-!
The two conservation gates (`Cons.ogc2 / ogc3`) on the constructed trace.
The gates take the low and high limb of `inputs - outputs - tail - fee - sec`, with a signed
surplus borrow between them held in 16 range bits.
This file is stage one: given the window-row facts (every limb in range and the exact
conservation `X + 65536 * Y = 0`), the gates reduce to arithmetic. The borrow `Q = X / 65536`
equals `-Y`, is small, and its shifted bits reconstruct it. `ConsRows` proves those facts.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.ConsSat

open Specie.Machines.ColBuilder (col)

theorem col544 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 544 fr pp pub r = Specie.Machines.ColBuilder.c544 fr pp pub r := rfl

theorem col545 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 545 fr pp pub r = Specie.Machines.ColBuilder.c545 fr pp pub r := rfl

theorem col546 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 546 fr pp pub r = Specie.Machines.ColBuilder.c546 fr pp pub r := rfl

theorem col547 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 547 fr pp pub r = Specie.Machines.ColBuilder.c547 fr pp pub r := rfl

theorem col548 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 548 fr pp pub r = Specie.Machines.ColBuilder.c548 fr pp pub r := rfl

theorem col549 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 549 fr pp pub r = Specie.Machines.ColBuilder.c549 fr pp pub r := rfl

theorem col550 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 550 fr pp pub r = Specie.Machines.ColBuilder.c550 fr pp pub r := rfl

theorem col551 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 551 fr pp pub r = Specie.Machines.ColBuilder.c551 fr pp pub r := rfl

theorem col552 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 552 fr pp pub r = Specie.Machines.ColBuilder.c552 fr pp pub r := rfl

theorem col553 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 553 fr pp pub r = Specie.Machines.ColBuilder.c553 fr pp pub r := rfl

theorem col554 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 554 fr pp pub r = Specie.Machines.ColBuilder.c554 fr pp pub r := rfl

theorem col555 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 555 fr pp pub r = Specie.Machines.ColBuilder.c555 fr pp pub r := rfl

theorem col556 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 556 fr pp pub r = Specie.Machines.ColBuilder.c556 fr pp pub r := rfl

theorem col557 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 557 fr pp pub r = Specie.Machines.ColBuilder.c557 fr pp pub r := rfl

theorem col558 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 558 fr pp pub r = Specie.Machines.ColBuilder.c558 fr pp pub r := rfl

theorem col559 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 559 fr pp pub r = Specie.Machines.ColBuilder.c559 fr pp pub r := rfl

theorem col540 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 540 fr pp pub r = Specie.Machines.ColBuilder.c540 fr pp pub r := rfl

theorem col541 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 541 fr pp pub r = Specie.Machines.ColBuilder.c541 fr pp pub r := rfl

theorem col4377 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4377 fr pp pub r = Specie.Machines.ColBuilder.c4377 fr pp pub r := rfl

theorem col1759 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1759 fr pp pub r = Specie.Machines.ColBuilder.c1759 fr pp pub r := rfl

theorem col1760 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1760 fr pp pub r = Specie.Machines.ColBuilder.c1760 fr pp pub r := rfl

theorem bits16 (v : Int) (h0 : 0 ≤ v) (h1 : v < 65536) : 0 + v / 1 % 2 * 1 + v / 2 % 2 * 2 + v / 4 % 2 * 4 + v / 8 % 2 * 8 + v / 16 % 2 * 16 + v / 32 % 2 * 32 + v / 64 % 2 * 64 + v / 128 % 2 * 128 + v / 256 % 2 * 256 + v / 512 % 2 * 512 + v / 1024 % 2 * 1024 + v / 2048 % 2 * 2048 + v / 4096 % 2 * 4096 + v / 8192 % 2 * 8192 + v / 16384 % 2 * 16384 + v / 32768 % 2 * 32768 = v := by omega

theorem cons_sat_abs {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hf01 : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1)
    (hwin : ∀ r, fr r 2963 = 1 →
      (0 ≤ Specie.Machines.ColBuilder.c538 fr pp pub r ∧ Specie.Machines.ColBuilder.c538 fr pp pub r ≤ 2097120)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c539 fr pp pub r ∧ Specie.Machines.ColBuilder.c539 fr pp pub r ≤ 2097120)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c540 fr pp pub r ∧ Specie.Machines.ColBuilder.c540 fr pp pub r ≤ 2097120)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c541 fr pp pub r ∧ Specie.Machines.ColBuilder.c541 fr pp pub r ≤ 2097120)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1759 fr pp pub r ∧ Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1759 fr pp pub r ≤ 65535)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1760 fr pp pub r ∧ Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1760 fr pp pub r ≤ 65535)
      ∧ (fr r 4380 = 0 ∨ fr r 4380 = 1)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c2658 fr pp pub r ∧ Specie.Machines.ColBuilder.c2658 fr pp pub r ≤ 65535)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c2659 fr pp pub r ∧ Specie.Machines.ColBuilder.c2659 fr pp pub r ≤ 65535)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c5864 fr pp pub r ∧ Specie.Machines.ColBuilder.c5864 fr pp pub r ≤ 65535)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c5865 fr pp pub r ∧ Specie.Machines.ColBuilder.c5865 fr pp pub r ≤ 65535)
      ∧ (Specie.Machines.ColBuilder.c538 fr pp pub r - Specie.Machines.ColBuilder.c540 fr pp pub r - Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1759 fr pp pub r
          - fr r 4380 * 13392 - Specie.Machines.ColBuilder.c2658 fr pp pub r - Specie.Machines.ColBuilder.c5864 fr pp pub r)
        + 65536 * (Specie.Machines.ColBuilder.c539 fr pp pub r - Specie.Machines.ColBuilder.c541 fr pp pub r - Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1760 fr pp pub r
          - fr r 4380 * 3 - Specie.Machines.ColBuilder.c2659 fr pp pub r - Specie.Machines.ColBuilder.c5865 fr pp pub r) = 0) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) [Specie.Extracted.Cons.ogc2, Specie.Extracted.Cons.ogc3] := by
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.Cons.ogc2, Specie.Machines.ColBuilder.guardedMul_apply, mc, col544, col545, col546, col547, col548, col549, col550, col551, col552, col553, col554, col555, col556, col557, col558, col559, col540, col541, col4377, col1759, col1760, Specie.Block.SecSat.col538, Specie.Block.SecSat.col539, Specie.Block.SecSat.col5864, Specie.Block.SecSat.col5865, Specie.Block.FeeSat.col2658, Specie.Block.FeeSat.col2659, Specie.Block.FeeSat.col_unb4380, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c544, Specie.Machines.ColBuilder.c545, Specie.Machines.ColBuilder.c546, Specie.Machines.ColBuilder.c547, Specie.Machines.ColBuilder.c548, Specie.Machines.ColBuilder.c549, Specie.Machines.ColBuilder.c550, Specie.Machines.ColBuilder.c551, Specie.Machines.ColBuilder.c552, Specie.Machines.ColBuilder.c553, Specie.Machines.ColBuilder.c554, Specie.Machines.ColBuilder.c555, Specie.Machines.ColBuilder.c556, Specie.Machines.ColBuilder.c557, Specie.Machines.ColBuilder.c558, Specie.Machines.ColBuilder.c559]
    generalize Specie.Machines.ColBuilder.c538 fr pp pub r = x at *
    generalize Specie.Machines.ColBuilder.c539 fr pp pub r = y at *
    generalize Specie.Machines.ColBuilder.c540 fr pp pub r = o at *
    generalize Specie.Machines.ColBuilder.c541 fr pp pub r = p at *
    generalize Specie.Machines.ColBuilder.c2658 fr pp pub r = fl at *
    generalize Specie.Machines.ColBuilder.c2659 fr pp pub r = fh at *
    generalize Specie.Machines.ColBuilder.c5864 fr pp pub r = sl at *
    generalize Specie.Machines.ColBuilder.c5865 fr pp pub r = sh at *
    generalize Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1759 fr pp pub r = u0 at *
    generalize Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1760 fr pp pub r = u1 at *
    generalize fr r 4380 = s2 at *
    generalize fr r 2963 = f at *
    rcases hf with rfl | rfl
    · simp
    · obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨ho0, ho1⟩, ⟨hp0, hp1⟩, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩, hs2, ⟨hl0, hl1⟩, ⟨hh0, hh1⟩, ⟨hs0, hs1⟩, ⟨hz0, hz1⟩, hc⟩ := hw rfl
      simp only [one_mul]
      obtain ⟨Q, hQ⟩ : ∃ Q : Int, Q = (x - o - u0 - s2 * 13392 - fl - sl) / 65536 := ⟨_, rfl⟩
      try rw [← hQ]
      have hQ0 : -64 ≤ Q := by rcases hs2 with rfl | rfl <;> omega
      have hQ1 : Q < 65472 := by rcases hs2 with rfl | rfl <;> omega
      have hdiv : x - o - u0 - s2 * 13392 - fl - sl = 65536 * Q := by rcases hs2 with rfl | rfl <;> omega
      have b := bits16 (Q + 64) (by omega) (by omega)
      rcases hs2 with rfl | rfl <;> omega
  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.Cons.ogc3, Specie.Machines.ColBuilder.guardedMul_apply, mc, col544, col545, col546, col547, col548, col549, col550, col551, col552, col553, col554, col555, col556, col557, col558, col559, col540, col541, col4377, col1759, col1760, Specie.Block.SecSat.col538, Specie.Block.SecSat.col539, Specie.Block.SecSat.col5864, Specie.Block.SecSat.col5865, Specie.Block.FeeSat.col2658, Specie.Block.FeeSat.col2659, Specie.Block.FeeSat.col_unb4380, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c544, Specie.Machines.ColBuilder.c545, Specie.Machines.ColBuilder.c546, Specie.Machines.ColBuilder.c547, Specie.Machines.ColBuilder.c548, Specie.Machines.ColBuilder.c549, Specie.Machines.ColBuilder.c550, Specie.Machines.ColBuilder.c551, Specie.Machines.ColBuilder.c552, Specie.Machines.ColBuilder.c553, Specie.Machines.ColBuilder.c554, Specie.Machines.ColBuilder.c555, Specie.Machines.ColBuilder.c556, Specie.Machines.ColBuilder.c557, Specie.Machines.ColBuilder.c558, Specie.Machines.ColBuilder.c559]
    generalize Specie.Machines.ColBuilder.c538 fr pp pub r = x at *
    generalize Specie.Machines.ColBuilder.c539 fr pp pub r = y at *
    generalize Specie.Machines.ColBuilder.c540 fr pp pub r = o at *
    generalize Specie.Machines.ColBuilder.c541 fr pp pub r = p at *
    generalize Specie.Machines.ColBuilder.c2658 fr pp pub r = fl at *
    generalize Specie.Machines.ColBuilder.c2659 fr pp pub r = fh at *
    generalize Specie.Machines.ColBuilder.c5864 fr pp pub r = sl at *
    generalize Specie.Machines.ColBuilder.c5865 fr pp pub r = sh at *
    generalize Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1759 fr pp pub r = u0 at *
    generalize Specie.Machines.ColBuilder.c4377 fr pp pub r * Specie.Machines.ColBuilder.c1760 fr pp pub r = u1 at *
    generalize fr r 4380 = s2 at *
    generalize fr r 2963 = f at *
    rcases hf with rfl | rfl
    · simp
    · obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨ho0, ho1⟩, ⟨hp0, hp1⟩, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩, hs2, ⟨hl0, hl1⟩, ⟨hh0, hh1⟩, ⟨hs0, hs1⟩, ⟨hz0, hz1⟩, hc⟩ := hw rfl
      simp only [one_mul]
      obtain ⟨Q, hQ⟩ : ∃ Q : Int, Q = (x - o - u0 - s2 * 13392 - fl - sl) / 65536 := ⟨_, rfl⟩
      try rw [← hQ]
      have hQ0 : -64 ≤ Q := by rcases hs2 with rfl | rfl <;> omega
      have hQ1 : Q < 65472 := by rcases hs2 with rfl | rfl <;> omega
      have hdiv : x - o - u0 - s2 * 13392 - fl - sl = 65536 * Q := by rcases hs2 with rfl | rfl <;> omega
      have b := bits16 (Q + 64) (by omega) (by omega)
      rcases hs2 with rfl | rfl <;> omega

end Specie.Block.ConsSat
