import Specie.Block.RailGates
import Specie.Machines.GateLedger

/-!
Weld gates of the `slastout` group (`Specie.Extracted.SlastOut.ogc1..24`) hold on the constructed
trace. The AIR defines the last-output accumulator columns `c3431..c3442` as
`A * ((1 - s) * out + s * alt)` with `A = SDIGFOLD - SLF` and `s = SLASTOUT`; the gates assert the
column equals `out` when `s = 0` and `alt` when `s = 1`, both under `A`. Once `A` and `s` are bits
this is an algebraic identity, so the whole group needs only their booleanity, proved here.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.SlastOutSat

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.LiveSlots
open Specie.Machines.ColBuilder (col)

/-- Algebraic identity behind all 24 gates, given A and s are bits and A * L = 0. -/
theorem slast_alg (A s o x c L w : Int) (hA : A * A = A) (hs : s * s = s) (hAL : A * L = 0) (hc : c = A * ((1 - s) * o + s * x) + L * w) :
    A * (1 - s) * (c - o) = 0 ∧ A * s * (c - x) = 0 := by
  subst hc
  constructor
  · linear_combination ((1 - s) * ((1 - s) * o + s * x)) * hA - (A * (x - o)) * hs + ((1 - s) * w) * hAL
  · linear_combination (s * ((1 - s) * o + s * x)) * hA - (A * (o - x)) * hs + (s * w) * hAL

theorem bit_mul_self {x : Int} (h : x = 0 ∨ x = 1) : x * x = x := by rcases h with rfl | rfl <;> norm_num

abbrev Bit (x : Int) : Prop := x = 0 ∨ x = 1

theorem ite_bit (p : Prop) [Decidable p] : Bit (if p then (1 : Int) else 0) := by split_ifs <;> simp [Bit]

theorem bit_mul {x y : Int} (hx : Bit x) (hy : Bit y) : Bit (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Bit]

theorem bit_sub1 {x : Int} (hx : Bit x) : Bit (1 - x) := by rcases hx with rfl | rfl <;> simp [Bit]

theorem bit_add {d w : Int} (hd : Bit d) (hw : Bit w) (h : d * w = 0) : Bit (d + w) := by
  rcases hd with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all [Bit]

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- A coinbase segment's op code is 1. -/
theorem ot_cb (hL : 1 ≤ b.coinbase.length) (r j : Nat) (hj : j < b.coinbase.length) (hr : r / h = j) :
    otOf (segSpecsOf H b) h r = some 1 := by
  have hlen : j < (segSpecsOf H b).length := by
    unfold segSpecsOf; simp only [List.length_append, List.length_map]; omega
  have ha : (segSpecsOf H b)[j]? = some (segSpecsOf H b)[j] := List.getElem?_eq_getElem hlen
  have := seg_cb_op H b j _ ha hj
  simp [otOf, hr, ha, this]

/-- The flag cells and layout selectors the gates read are bits. -/
theorem flag_bits (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    Bit (frOf (witOf s) wired r 2954) ∧ Bit (frOf (witOf s) wired r 2955) ∧ Bit (frOf (witOf s) wired r 4375)
    ∧ Bit (frOf (witOf s) wired r 4608) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [at_2954]; exact ite_bit (s.pDEL r = true)
  · rw [at_2955]; exact ite_bit (s.pINS r = true)
  · rw [at_4375]; exact ite_bit (s.pSRELW r = true)
  · rw [Specie.Machines.CommitAtWitness.frOf_flag08]; exact ite_bit (s.pSCB2 r = true)

theorem del_ins_excl (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    frOf (witOf s) wired r 2954 * frOf (witOf s) wired r 2955 = 0 := by
  obtain ⟨hD, hI, -⟩ := F.hp
  rw [at_2954, at_2955]
  show (if s.pDEL r then (1 : Int) else 0) * (if s.pINS r then (1 : Int) else 0) = 0
  rw [hD, hI]
  by_cases h0 : otOf (segSpecsOf H b) h r = some 0
  · simp [h0]
  · simp [h0]

/-- The expression 1 - pp6 - SCB2 - SREL is a bit, since those row classes are disjoint. -/
theorem g_bit (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    Bit (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 6 - frOf (witOf s) wired r 4608 - frOf (witOf s) wired r 4375) := by
  have hh := F.hh
  have h1 := F.h1
  obtain ⟨-, -, -, -, -, hR, -⟩ := F.hp
  have rel : frOf (witOf s) wired r 4375 = if otOf (segSpecsOf H b) h r = some 4 then 1 else 0 := by
    rw [at_4375]; show (if s.pSRELW r then (1 : Int) else 0) = _; rw [hR]; simp
  have scb : frOf (witOf s) wired r 4608 = if r / h = 1 ∧ 2 ≤ b.coinbase.length then 1 else 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag08]; show (if s.pSCB2 r then (1 : Int) else 0) = _; rw [F.hscb]; simp
  rw [Specie.Machines.EnvOf.pp_6, rel, scb]
  by_cases hr : r < h
  · have hd : r / h = 0 := Nat.div_eq_of_lt hr
    have ho := ot_cb (H := H) (b := b) (h := h) h1 r 0 (by omega) hd
    simp [hr, hd, ho, Bit]
  · by_cases hc : r / h = 1 ∧ 2 ≤ b.coinbase.length
    · have ho := ot_cb (H := H) (b := b) (h := h) h1 r 1 (by omega) hc.1
      simp [hr, hc, ho, Bit]
    · simp only [hr, hc, if_false]
      by_cases h4 : otOf (segSpecsOf H b) h r = some 4 <;> simp [h4, Bit]

/-- Column c2961 (a delete was seen in this transaction's run) is a bit. -/
theorem c2961_bit (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hd : ∀ r, Bit (fr r 2954)) (h3 : ∀ r, Bit (pp r 3)) : ∀ r, Bit (Specie.Machines.ColBuilder.c2961 fr pp pub r) := by
  intro r
  induction r with
  | zero => simp [Specie.Machines.ColBuilder.c2961, Bit]
  | succ r ih =>
    simp only [Specie.Machines.ColBuilder.c2961]
    rcases h3 r with p | p <;> rcases hd r with d | d <;> rcases ih with v | v <;> simp [p, d, v, Bit]

/-- A = SDIGFOLD - SLF and s = SLASTOUT are bits on every row. -/
theorem A_s_bit (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest)
    (hHN : ∀ r, Bit (frOf (witOf s) wired r 2966)) (r : Nat) :
    Bit (col 3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) ∧ Bit (col 3445 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) := by
  obtain ⟨bd, bi, brl, bscb⟩ := flag_bits F r
  have bg := g_bit F r
  have ex := del_ins_excl F r
  have bv := c2961_bit (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (fun r => (flag_bits F r).1) (fun r => by rw [Specie.Machines.EnvOf.pp_3]; exact ite_bit _) r
  have bp1 : Bit (Specie.Machines.LayoutJoint.ppAll segs h n r 1) := by rw [Specie.Machines.EnvOf.pp_1]; exact ite_bit _
  have hA : col 3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      = Specie.Machines.LayoutJoint.ppAll segs h n r 1 * (frOf (witOf s) wired r 2954 + frOf (witOf s) wired r 2955
          * (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 6 - frOf (witOf s) wired r 4608 - frOf (witOf s) wired r 4375)
          * Specie.Machines.ColBuilder.c2961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) := by
    show Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = _
    simp only [Specie.Machines.ColBuilder.c3443, Specie.Machines.ColBuilder.c2959]
    ring
  have hAb : Bit (col 3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) := by
    rw [hA]
    refine bit_mul bp1 (bit_add bd (bit_mul (bit_mul bi bg) bv) ?_)
    have : frOf (witOf s) wired r 2954 * (frOf (witOf s) wired r 2955
        * (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 6 - frOf (witOf s) wired r 4608 - frOf (witOf s) wired r 4375)
        * Specie.Machines.ColBuilder.c2961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) = (frOf (witOf s) wired r 2954 * frOf (witOf s) wired r 2955)
        * (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 6 - frOf (witOf s) wired r 4608 - frOf (witOf s) wired r 4375)
        * Specie.Machines.ColBuilder.c2961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := by ring
    rw [this, ex]; ring
  refine ⟨hAb, ?_⟩
  have hs : col 3445 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (col 3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
      * (frOf (witOf s) wired r 2955 * (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 6 - frOf (witOf s) wired r 4608 - frOf (witOf s) wired r 4375))
      * (1 - frOf (witOf s) wired r 2966) := by
    show Specie.Machines.ColBuilder.c3445 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = _
    simp only [Specie.Machines.ColBuilder.c3445, Specie.Machines.ColBuilder.c2959]
    rfl
  rw [hs]
  exact bit_mul (bit_mul hAb (bit_mul bi bg)) (bit_sub1 (hHN r))

theorem col_unb3407 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    col (3407 + i) fr pp pub r = fr r (3407 + i) := by
  interval_cases i <;> exact Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

theorem col3431 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    col (3431 + i) fr pp pub r = (col 3443 fr pp pub r - col 4379 fr pp pub r)
      * ((1 - col 3445 fr pp pub r) * fr r (263 + i) + col 3445 fr pp pub r * fr r (3407 + i)) + col 4379 fr pp pub r * fr r (3431 + i) := by
  interval_cases i <;> rfl

/-- SLF and A live on different rows, so A * SLF = 0. -/
theorem A_slf (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    (col 3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
      * col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 := by
  have hA : col 3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      = Specie.Machines.LayoutJoint.ppAll segs h n r 1 * (frOf (witOf s) wired r 2954 + frOf (witOf s) wired r 2955
          * (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 6 - frOf (witOf s) wired r 4608 - frOf (witOf s) wired r 4375)
          * Specie.Machines.ColBuilder.c2961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) := by
    show Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = _
    simp only [Specie.Machines.ColBuilder.c3443, Specie.Machines.ColBuilder.c2959]
    ring
  have hslf : col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      = frOf (witOf s) wired r 5422 * (Specie.Machines.LayoutJoint.ppAll segs h n r 40
          + (Specie.Machines.LayoutJoint.ppAll segs h n r 41 + Specie.Machines.LayoutJoint.ppAll segs h n r 42) * (1 - frOf (witOf s) wired r 4380)) := rfl
  have p1 : ∀ k, (k = 40 ∨ k = 41 ∨ k = 42) → Specie.Machines.LayoutJoint.ppAll segs h n r 1 * Specie.Machines.LayoutJoint.ppAll segs h n r k = 0 := by
    intro k hk
    rcases hk with rfl | rfl | rfl <;> simp only [Specie.Machines.EnvOf.pp_1, Specie.Machines.EnvOf.pp_40, Specie.Machines.EnvOf.pp_41, Specie.Machines.EnvOf.pp_42] <;>
      split_ifs <;> first | (exfalso; omega) | simp
  rw [hA, hslf]
  have e40 := p1 40 (Or.inl rfl)
  have e41 := p1 41 (Or.inr (Or.inl rfl))
  have e42 := p1 42 (Or.inr (Or.inr rfl))
  have key : ∀ G f g : Int, Specie.Machines.LayoutJoint.ppAll segs h n r 1 * G * (f * (Specie.Machines.LayoutJoint.ppAll segs h n r 40
      + (Specie.Machines.LayoutJoint.ppAll segs h n r 41 + Specie.Machines.LayoutJoint.ppAll segs h n r 42) * (1 - g))) = 0 := fun G f g => by
    linear_combination (G * f) * (e40 + (1 - g) * e41 + (1 - g) * e42)
  exact key _ _ _

/-- All 24 slastout weld gates are satisfied on the constructed trace. -/
theorem slastout_sat (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest)
    (hHN : ∀ r, Bit (frOf (witOf s) wired r 2966)) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.GateLedger.residual_slastout := by
  have key : ∀ i, i < 12 → ∀ r,
      (((Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 3443 - (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4379) * (1 - (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 3445) * ((Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (3431 + i) - (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (263 + i))) % 2130706433 = 0
      ∧ (((Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 3443 - (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4379) * (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 3445 * ((Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (3431 + i) - (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (3407 + i))) % 2130706433 = 0 := by
    intro i hi r
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    simp only [mc]
    obtain ⟨hA, hs⟩ := A_s_bit F hHN r
    have h263 : col (263 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = frOf (witOf s) wired r (263 + i) := Specie.Machines.DigestMR.col_unb _ _ _ _ _ (Or.inl ⟨by omega, by omega⟩)
    rw [col3431 _ _ _ _ _ hi, h263, col_unb3407 _ _ _ _ _ hi]
    have := slast_alg (col 3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r - col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) (col 3445 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) (frOf (witOf s) wired r (263 + i))
      (frOf (witOf s) wired r (3407 + i)) _ (col 4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) (frOf (witOf s) wired r (3431 + i)) (bit_mul_self hA) (bit_mul_self hs) (A_slf F r) rfl
    rw [this.1, this.2]; simp
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_slastout, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun r hr => (key 0 (by omega) r).1
  · exact fun r hr => (key 1 (by omega) r).1
  · exact fun r hr => (key 2 (by omega) r).1
  · exact fun r hr => (key 3 (by omega) r).1
  · exact fun r hr => (key 4 (by omega) r).1
  · exact fun r hr => (key 5 (by omega) r).1
  · exact fun r hr => (key 6 (by omega) r).1
  · exact fun r hr => (key 7 (by omega) r).1
  · exact fun r hr => (key 8 (by omega) r).1
  · exact fun r hr => (key 9 (by omega) r).1
  · exact fun r hr => (key 10 (by omega) r).1
  · exact fun r hr => (key 11 (by omega) r).1
  · exact fun r hr => (key 0 (by omega) r).2
  · exact fun r hr => (key 1 (by omega) r).2
  · exact fun r hr => (key 2 (by omega) r).2
  · exact fun r hr => (key 3 (by omega) r).2
  · exact fun r hr => (key 4 (by omega) r).2
  · exact fun r hr => (key 5 (by omega) r).2
  · exact fun r hr => (key 6 (by omega) r).2
  · exact fun r hr => (key 7 (by omega) r).2
  · exact fun r hr => (key 8 (by omega) r).2
  · exact fun r hr => (key 9 (by omega) r).2
  · exact fun r hr => (key 10 (by omega) r).2
  · exact fun r hr => (key 11 (by omega) r).2

end Specie.Block.SlastOutSat
