import Aeneas
import FullV2W.Funs
import FullV2W.LeBridge

/-!
Cursor refinement and the byte and word readers built on it.
A cursor `i` bytes into a slice and the list after dropping `i` bytes are the same thing; every
step of the map from the model's `decodeBody` onto the Rust prefix is an instance of these lemmas.
All are stated as `spec` triples, the form `step*` consumes.
`step*` uses one `@[step]` spec per function; if two specs for one function are tagged it picks
one, and proofs written against the other silently lose the hypotheses they destructure. Exactly
one spec per reader is tagged (`cur_take_both'`, `cur_u8_both_value`, `cur_u64_both_value`,
`cur_u32_both_value`, `cur_word_all`, plus `cur_take_spec`); the rest are standalone facts.
-/

namespace Specie.AeneasWire
open Aeneas Aeneas.Std Result
open specie_prover

/-- `Cur::take` returns the model's `take` and advances the cursor to where `drop` continues. -/
@[step]
theorem cur_take_spec (b : Slice Std.U8) (i n : Std.Usize)
    (hsum : i.val + n.val ≤ Std.Usize.max)
    (hfit : i.val + n.val ≤ b.length) :
    tx_wire.Cur.take { b := b, i := i } n
      ⦃ (res : (core.result.Result (Slice Std.U8) tx_wire.TxError) × tx_wire.Cur) =>
        ∃ s, res.1 = .Ok s
           ∧ s.val = (b.val.drop i.val).take n.val
           ∧ res.2.i.val = i.val + n.val
           ∧ res.2.b = b ⦄ := by
  unfold tx_wire.Cur.take
  step*
  refine ⟨s, rfl, ?_, i_post⟩
  simp [s_post, List.slice, i_post]

/-- `Cur::u8` reads one byte and advances by one. -/
theorem cur_u8_spec (b : Slice Std.U8) (i : Std.Usize)
    (hsum : i.val + 1 ≤ Std.Usize.max)
    (hfit : i.val + 1 ≤ b.length) :
    tx_wire.Cur.u8 { b := b, i := i }
      ⦃ (res : (core.result.Result Std.U8 tx_wire.TxError) × tx_wire.Cur) =>
        ∃ x, res.1 = .Ok x
           ∧ res.2.i.val = i.val + 1
           ∧ res.2.b = b ⦄ := by
  unfold tx_wire.Cur.u8
  step*; simp_all

/-- `Cur::u64` reads eight bytes and advances by eight, without stating the value. -/
theorem cur_u64_spec (b : Slice Std.U8) (i : Std.Usize)
    (hsum : i.val + 8 ≤ Std.Usize.max)
    (hfit : i.val + 8 ≤ b.length) :
    tx_wire.Cur.u64 { b := b, i := i }
      ⦃ (res : (core.result.Result Std.U64 tx_wire.TxError) × tx_wire.Cur) =>
        ∃ x, res.1 = .Ok x
           ∧ res.2.i.val = i.val + 8
           ∧ res.2.b = b ⦄ := by
  unfold tx_wire.Cur.u64
  step*
  case h =>
    rcases r1 with v | e
    · exact ⟨v, rfl⟩
    ·
      simp_all
      try omega
  all_goals simp_all

/-- `Cur::take`, both outcomes: `Ok` or `Short`. -/
@[step]
theorem cur_take_both (b : Slice Std.U8) (i n : Std.Usize)
    (hsum : i.val + n.val ≤ Std.Usize.max) :
    tx_wire.Cur.take { b := b, i := i } n
      ⦃ (res : (core.result.Result (Slice Std.U8) tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = b ∧
        ( (∃ s, res.1 = .Ok s ∧ s.val = (b.val.drop i.val).take n.val
              ∧ res.2.i.val = i.val + n.val ∧ i.val + n.val ≤ b.length)
        ∨ (res.1 = .Err .Short ∧ res.2.i = i ∧ b.length < i.val + n.val) ) ⦄ := by
  unfold tx_wire.Cur.take
  step*
  all_goals simp_all [List.slice]
  all_goals omega

/-- `Cur::u64` on a short input returns `Short` and leaves the cursor alone. -/
theorem cur_u64_short (b : Slice Std.U8) (i : Std.Usize)
    (hsum : i.val + 8 ≤ Std.Usize.max)
    (hshort : b.length < i.val + 8) :
    tx_wire.Cur.u64 { b := b, i := i }
      ⦃ (res : (core.result.Result Std.U64 tx_wire.TxError) × tx_wire.Cur) =>
        res.1 = .Err .Short ∧ res.2.i = i ∧ res.2.b = b ⦄ := by
  unfold tx_wire.Cur.u64
  step*
  all_goals (obtain ⟨hb, hcase⟩ := r_post
             rcases hcase with ⟨s2, hs2, _, hcur, hfit⟩ | ⟨herr, hi, hlt⟩)
  all_goals first
    | omega
    | (subst herr; simp_all [core.convert.FromSame, core.convert.FromSame.from])
    | simp_all


/-- `Cur::u64`, both outcomes. -/
theorem cur_u64_both (b : Slice Std.U8) (i : Std.Usize)
    (hsum : i.val + 8 ≤ Std.Usize.max) :
    tx_wire.Cur.u64 { b := b, i := i }
      ⦃ (res : (core.result.Result Std.U64 tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = b ∧
        ( (∃ x, res.1 = .Ok x ∧ res.2.i.val = i.val + 8 ∧ i.val + 8 ≤ b.length)
        ∨ (res.1 = .Err .Short ∧ res.2.i = i ∧ b.length < i.val + 8) ) ⦄ := by
  by_cases hs : b.length < i.val + 8
  · exact Std.WP.spec_mono (cur_u64_short b i hsum hs)
      (fun res h => ⟨h.2.2, Or.inr ⟨h.1, h.2.1, hs⟩⟩)
  · exact Std.WP.spec_mono (cur_u64_spec b i hsum (by omega))
      (fun res h => by
        obtain ⟨x, hx, hi, hb⟩ := h
        exact ⟨hb, Or.inl ⟨x, hx, hi, by omega⟩⟩)


/-- `Cur::u64`, both outcomes, over an arbitrary cursor. -/
theorem cur_u64_both' (c : tx_wire.Cur) (hsum : c.i.val + 8 ≤ Std.Usize.max) :
    tx_wire.Cur.u64 c
      ⦃ (res : (core.result.Result Std.U64 tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = c.b ∧
        ( (∃ x, res.1 = .Ok x ∧ res.2.i.val = c.i.val + 8 ∧ c.i.val + 8 ≤ c.b.length)
        ∨ (res.1 = .Err .Short ∧ res.2.i = c.i ∧ c.b.length < c.i.val + 8) ) ⦄ :=
  cur_u64_both c.b c.i hsum

/-- `Cur::take`, both outcomes, over an arbitrary cursor. -/
@[step]
theorem cur_take_both' (c : tx_wire.Cur) (n : Std.Usize)
    (hsum : c.i.val + n.val ≤ Std.Usize.max) :
    tx_wire.Cur.take c n
      ⦃ (res : (core.result.Result (Slice Std.U8) tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = c.b ∧
        ( (∃ s, res.1 = .Ok s ∧ s.val = (c.b.val.drop c.i.val).take n.val
              ∧ res.2.i.val = c.i.val + n.val ∧ c.i.val + n.val ≤ c.b.length)
        ∨ (res.1 = .Err .Short ∧ res.2.i = c.i ∧ c.b.length < c.i.val + n.val) ) ⦄ :=
  cur_take_both c.b c.i n hsum


/-- `Cur::word` reads 48 bytes and advances by 48, given that the word decoder returns. -/
theorem cur_word_spec (c : tx_wire.Cur)
    (wordOf : Std.Array Std.U8 48#usize → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (hword : ∀ a, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some (wordOf a)))
    (hsum : c.i.val + 48 ≤ Std.Usize.max)
    (hfit : c.i.val + 48 ≤ c.b.length) :
    tx_wire.Cur.word c
      ⦃ (res : (core.result.Result (Std.Array (p3_monty_31.monty_31.MontyField31
          p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize) tx_wire.TxError) × tx_wire.Cur) =>
        (∃ w, res.1 = .Ok w) ∧ res.2.i.val = c.i.val + 48 ∧ res.2.b = c.b
        ∧ c.i.val + 48 ≤ c.b.length ⦄ := by
  unfold tx_wire.Cur.word
  simp only [tx_wire.WORD_BYTES, poseidon2_w24.N2]
  step* by omega
  case _ =>
    rcases r_post1 with ⟨s2, hs2, hcur, hfit2⟩ | ⟨herr, _, hlt⟩
    · obtain ⟨hadv, hfit3⟩ := hfit2
      simp_all [List.length_take, List.length_drop]
      omega
    · omega
  all_goals simp_all [hword, core.option.Option.ok_or, core.result.Result.ok,
                      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                      core.result.Result.Insts.CoreOpsTry.branch]
  all_goals (try (rcases r_post1 with ⟨s2, hs2, hcur, hfit2⟩ | ⟨herr, hieq, hlt⟩))
  all_goals (first | omega | simp_all)


/-- `Cur::word` on a short input returns `Short` and leaves the cursor alone. -/
theorem cur_word_short (c : tx_wire.Cur)
    (wordOf : Std.Array Std.U8 48#usize → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (hword : ∀ a, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some (wordOf a)))
    (hsum : c.i.val + 48 ≤ Std.Usize.max)
    (hshort : c.b.length < c.i.val + 48) :
    tx_wire.Cur.word c
      ⦃ (res : (core.result.Result (Std.Array (p3_monty_31.monty_31.MontyField31
          p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize) tx_wire.TxError) × tx_wire.Cur) =>
        res.1 = .Err .Short ∧ res.2.i = c.i ∧ res.2.b = c.b ⦄ := by
  unfold tx_wire.Cur.word
  simp only [tx_wire.WORD_BYTES, poseidon2_w24.N2]
  step* by omega
  all_goals (first
    | omega
    | (rcases r_post1 with ⟨s2, hs2, hcur, hfit2⟩ | ⟨herr, hieq, hlt⟩
       · omega
       · simp_all)
    | simp_all [hword, core.option.Option.ok_or, core.result.Result.ok,
                core.option.Option.Insts.CoreOpsTry_traitTry.branch])
  all_goals (first | omega | simp_all)

/-- `Cur::word`, both outcomes, for a given word decoder `wordOf`. -/
theorem cur_word_both (c : tx_wire.Cur)
    (wordOf : Std.Array Std.U8 48#usize → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (hword : ∀ a, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some (wordOf a)))
    (hsum : c.i.val + 48 ≤ Std.Usize.max) :
    tx_wire.Cur.word c
      ⦃ (res : (core.result.Result (Std.Array (p3_monty_31.monty_31.MontyField31
          p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize) tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = c.b ∧
        ( (∃ w, res.1 = .Ok w ∧ res.2.i.val = c.i.val + 48 ∧ c.i.val + 48 ≤ c.b.length)
        ∨ (res.1 = .Err .Short ∧ res.2.i = c.i) ) ⦄ := by
  by_cases hs : c.b.length < c.i.val + 48
  · exact Std.WP.spec_mono (cur_word_short c wordOf hword hsum hs)
      (fun res h => ⟨h.2.2, Or.inr ⟨h.1, h.2.1⟩⟩)
  · exact Std.WP.spec_mono (cur_word_spec c wordOf hword hsum (by omega))
      (fun res h => ⟨h.2.2.1, Or.inl (by obtain ⟨⟨w, hw⟩, hi, _, hf⟩ := h; exact ⟨w, hw, hi, hf⟩)⟩)


/-- `Cur::word`, both outcomes, from an existential premise on the word decoder. -/
theorem cur_word_both_ex (c : tx_wire.Cur)
    (hword : ∀ a, ∃ w, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some w))
    (hsum : c.i.val + 48 ≤ Std.Usize.max) :
    tx_wire.Cur.word c
      ⦃ (res : (core.result.Result (Std.Array (p3_monty_31.monty_31.MontyField31
          p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize) tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = c.b ∧
        ( (∃ w, res.1 = .Ok w ∧ res.2.i.val = c.i.val + 48 ∧ c.i.val + 48 ≤ c.b.length)
        ∨ (res.1 = .Err .Short ∧ res.2.i = c.i) ) ⦄ :=
  cur_word_both c (fun a => (hword a).choose) (fun a => (hword a).choose_spec) hsum


/-- `Cur::u64` reads the little-endian sum of the eight bytes at the cursor. -/
theorem cur_u64_value (c : tx_wire.Cur)
    (hsum : c.i.val + 8 ≤ Std.Usize.max)
    (hfit : c.i.val + 8 ≤ c.b.length) :
    tx_wire.Cur.u64 c
      ⦃ (res : (core.result.Result Std.U64 tx_wire.TxError) × tx_wire.Cur) =>
        ∃ v, res.1 = .Ok v
           ∧ v.val = leNatU8 ((c.b.val.drop c.i.val).take 8)
           ∧ res.2.i.val = c.i.val + 8
           ∧ res.2.b = c.b ⦄ := by
  unfold tx_wire.Cur.u64
  have hblen : c.b.val.length = c.b.length := rfl
  have hlen : ((c.b.val.drop c.i.val).take 8).length = 8 := by
    simp only [List.length_take, List.length_drop, hblen]
    omega
  step* 1 by (first | omega | scalar_tac)
  rcases r_post1 with ⟨s, hs, hsval, hsadv, hsfit⟩ | ⟨herr, hieq, hlt⟩
  · rw [hs]
    simp only [core.result.Result.ok, core.result.Result.Insts.CoreOpsTry.branch]
    step* by (first | omega | scalar_tac)
    ·
      cases hr1 : r1 with
      | Ok a => exact ⟨a, rfl⟩
      | Err e =>
        rw [hr1] at r1_post
        simp only [] at r1_post
        exact absurd (by simp only [Aeneas.Std.Slice.length, hsval]; exact hlen) r1_post
    ·
      exact ⟨_, rfl, by
        clear hblen
        have halen : a.val.length = 8 := by simp
        rw [← Std.U64.bv_toNat, i_post, BitVec.toNat_cast,
            fromLEBytes_toNat_of_length_8 _ halen]
        simp_all, hsadv, r_post⟩
  · exact absurd hfit (by omega)


/-- `Cur::u64`: both outcomes and the value, in one tagged spec. -/
@[step]
theorem cur_u64_both_value (c : tx_wire.Cur) (hsum : c.i.val + 8 ≤ Std.Usize.max) :
    tx_wire.Cur.u64 c
      ⦃ (res : (core.result.Result Std.U64 tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = c.b ∧
        ( (∃ v, res.1 = .Ok v ∧ res.2.i.val = c.i.val + 8 ∧ c.i.val + 8 ≤ c.b.length
                ∧ v.val = leNatU8 ((c.b.val.drop c.i.val).take 8))
        ∨ (res.1 = .Err .Short ∧ res.2.i = c.i ∧ c.b.length < c.i.val + 8) ) ⦄ := by
  by_cases hs : c.b.length < c.i.val + 8
  · apply Std.WP.spec_mono (cur_u64_both' c hsum)
    intro res h
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨x, hx, hi, hf⟩ | hshort
    · omega
    · exact Or.inr hshort
  · apply Std.WP.spec_mono (cur_u64_value c hsum (by omega))
    intro res h
    obtain ⟨v, hv, hval, hi, hb⟩ := h
    exact ⟨hb, Or.inl ⟨v, hv, hi, by omega, hval⟩⟩


/-- `Cur::u8`: both outcomes and the value, in one tagged spec. -/
@[step]
theorem cur_u8_both_value (c : tx_wire.Cur) (hsum : c.i.val + 1 ≤ Std.Usize.max) :
    tx_wire.Cur.u8 c
      ⦃ (res : (core.result.Result Std.U8 tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = c.b ∧
        ( (∃ v, res.1 = .Ok v ∧ res.2.i.val = c.i.val + 1 ∧ c.i.val + 1 ≤ c.b.length
                ∧ c.b.val[c.i.val]? = some v)
        ∨ (res.1 = .Err .Short ∧ res.2.i = c.i ∧ c.b.length < c.i.val + 1) ) ⦄ := by
  unfold tx_wire.Cur.u8
  step* 1 by (first | omega | scalar_tac)
  rcases r_post1 with ⟨s, hs, hsval, hsadv, hsfit⟩ | ⟨herr, hieq, hlt⟩
  · rw [hs]
    simp only [core.result.Result.ok, core.result.Result.Insts.CoreOpsTry.branch]
    step* by (first | omega | scalar_tac | simp_all)
    all_goals (first
      | omega
      | simp_all [hsval, List.getElem?_eq_getElem, List.getElem_take, List.getElem_drop])
  · simp only [herr, core.result.Result.ok,
               core.result.Result.Insts.CoreOpsTry.branch,
               core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    step*



theorem cur_u32_short (b : Slice Std.U8) (i : Std.Usize)
    (hsum : i.val + 4 ≤ Std.Usize.max)
    (hshort : b.length < i.val + 4) :
    tx_wire.Cur.u32 { b := b, i := i }
      ⦃ (res : (core.result.Result Std.U32 tx_wire.TxError) × tx_wire.Cur) =>
        res.1 = .Err .Short ∧ res.2.i = i ∧ res.2.b = b ⦄ := by
  unfold tx_wire.Cur.u32
  step*
  all_goals (obtain ⟨hb, hcase⟩ := r_post
             rcases hcase with ⟨s2, hs2, _, hcur, hfit⟩ | ⟨herr, hi, hlt⟩)
  all_goals first
    | omega
    | (subst herr; simp_all [core.convert.FromSame, core.convert.FromSame.from])
    | simp_all

theorem cur_u32_value (c : tx_wire.Cur)
    (hsum : c.i.val + 4 ≤ Std.Usize.max)
    (hfit : c.i.val + 4 ≤ c.b.length) :
    tx_wire.Cur.u32 c
      ⦃ (res : (core.result.Result Std.U32 tx_wire.TxError) × tx_wire.Cur) =>
        ∃ v, res.1 = .Ok v
           ∧ v.val = leNatU8 ((c.b.val.drop c.i.val).take 4)
           ∧ res.2.i.val = c.i.val + 4
           ∧ res.2.b = c.b ⦄ := by
  unfold tx_wire.Cur.u32
  have hblen : c.b.val.length = c.b.length := rfl
  have hlen : ((c.b.val.drop c.i.val).take 4).length = 4 := by
    simp only [List.length_take, List.length_drop, hblen]
    omega
  step* 1 by (first | omega | scalar_tac)
  rcases r_post1 with ⟨s, hs, hsval, hsadv, hsfit⟩ | ⟨herr, hieq, hlt⟩
  · rw [hs]
    simp only [core.result.Result.ok, core.result.Result.Insts.CoreOpsTry.branch]
    step* by (first | omega | scalar_tac)
    · cases hr1 : r1 with
      | Ok a => exact ⟨a, rfl⟩
      | Err e =>
        rw [hr1] at r1_post
        simp only [] at r1_post
        exact absurd (by simp only [Aeneas.Std.Slice.length, hsval]; exact hlen) r1_post
    · exact ⟨_, rfl, by
        clear hblen
        have halen : a.val.length = 4 := by simp
        rw [← Std.U32.bv_toNat, i_post, BitVec.toNat_cast,
            fromLEBytes_toNat_of_length_4 _ halen]
        simp_all, hsadv, r_post⟩
  · exact absurd hfit (by omega)

/-- `Cur::u32`: both outcomes and the value, in one tagged spec. -/
@[step]
theorem cur_u32_both_value (c : tx_wire.Cur) (hsum : c.i.val + 4 ≤ Std.Usize.max) :
    tx_wire.Cur.u32 c
      ⦃ (res : (core.result.Result Std.U32 tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = c.b ∧
        ( (∃ v, res.1 = .Ok v ∧ res.2.i.val = c.i.val + 4 ∧ c.i.val + 4 ≤ c.b.length
                ∧ v.val = leNatU8 ((c.b.val.drop c.i.val).take 4))
        ∨ (res.1 = .Err .Short ∧ res.2.i = c.i ∧ c.b.length < c.i.val + 4) ) ⦄ := by
  by_cases hs : c.b.length < c.i.val + 4
  · apply Std.WP.spec_mono (cur_u32_short c.b c.i hsum hs)
    intro res h
    exact ⟨h.2.2, Or.inr ⟨h.1, h.2.1, hs⟩⟩
  · apply Std.WP.spec_mono (cur_u32_value c hsum (by omega))
    intro res h
    obtain ⟨v, hv, hval, hi, hb⟩ := h
    exact ⟨hb, Or.inl ⟨v, hv, hi, by omega, hval⟩⟩



/-- `Cur::word` with the array it read. -/
theorem cur_word_value (c : tx_wire.Cur)
    (wordOf : Std.Array Std.U8 48#usize → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (hword : ∀ a, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some (wordOf a)))
    (hsum : c.i.val + 48 ≤ Std.Usize.max)
    (hfit : c.i.val + 48 ≤ c.b.length) :
    tx_wire.Cur.word c
      ⦃ (res : (core.result.Result (Std.Array (p3_monty_31.monty_31.MontyField31
          p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize) tx_wire.TxError) × tx_wire.Cur) =>
        ∃ a : Std.Array Std.U8 48#usize,
          a.val = (c.b.val.drop c.i.val).take 48
          ∧ res.1 = .Ok (wordOf a)
          ∧ res.2.i.val = c.i.val + 48
          ∧ res.2.b = c.b ⦄ := by
  unfold tx_wire.Cur.word
  simp only [tx_wire.WORD_BYTES, poseidon2_w24.N2]
  step* by omega
  all_goals simp_all [hword, core.option.Option.ok_or, core.result.Result.ok,
                      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                      core.result.Result.Insts.CoreOpsTry.branch]
  all_goals (try (rcases r_post1 with ⟨s2, hs2, hcur, hfit2⟩ | ⟨herr, hieq, hlt⟩))
  all_goals (try omega)
  all_goals (try (simp_all [List.length_take, List.length_drop]))
  all_goals (try omega)
  have h2 : s2.val.length = (48#usize : Std.Usize).val := by
    simp_all [List.length_take, List.length_drop]
    omega
  exact ⟨(Std.Array.repeat 48#usize 0#u8).from_slice s2,
         by rw [Std.Array.from_slice_val _ _ h2]; simp_all, rfl⟩


/-- `Cur::word`: both outcomes, value and array, assuming every 48-byte array decodes. -/
theorem cur_word_both_value (c : tx_wire.Cur)
    (hwordex : ∀ a, ∃ w, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some w))
    (hsum : c.i.val + 48 ≤ Std.Usize.max) :
    tx_wire.Cur.word c
      ⦃ (res : (core.result.Result (Std.Array (p3_monty_31.monty_31.MontyField31
          p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize) tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = c.b ∧
        ( (∃ (a : Std.Array Std.U8 48#usize)
             (w : Std.Array (p3_monty_31.monty_31.MontyField31
               p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize),
             a.val = (c.b.val.drop c.i.val).take 48
              ∧ res.1 = .Ok w ∧ res.2.i.val = c.i.val + 48 ∧ c.i.val + 48 ≤ c.b.length
              ∧ tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some w))
        ∨ (res.1 = .Err .Short ∧ res.2.i = c.i) ) ⦄ := by
  by_cases hs : c.b.length < c.i.val + 48
  · exact Std.WP.spec_mono (cur_word_short c (fun a => (hwordex a).choose)
      (fun a => (hwordex a).choose_spec) hsum hs)
      (fun res h => ⟨h.2.2, Or.inr ⟨h.1, h.2.1⟩⟩)
  · apply Std.WP.spec_mono (cur_word_value c (fun a => (hwordex a).choose)
      (fun a => (hwordex a).choose_spec) hsum (by omega))
    intro res h
    obtain ⟨a, haval, hok, hadv, hb⟩ := h
    exact ⟨hb, Or.inl ⟨a, _, haval, hok, hadv, by omega, (hwordex a).choose_spec⟩⟩

/-- `Cur::word`: all three outcomes, assuming only that the word reader returns. -/
@[step]
theorem cur_word_all (c : tx_wire.Cur)
    (hwordok : ∀ a, ∃ o, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok o)
    (hsum : c.i.val + 48 ≤ Std.Usize.max) :
    tx_wire.Cur.word c
      ⦃ (res : (core.result.Result (Std.Array (p3_monty_31.monty_31.MontyField31
          p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize) tx_wire.TxError) × tx_wire.Cur) =>
        res.2.b = c.b ∧
        ( (∃ (a : Std.Array Std.U8 48#usize)
             (w : Std.Array (p3_monty_31.monty_31.MontyField31
               p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize),
             a.val = (c.b.val.drop c.i.val).take 48
              ∧ res.1 = .Ok w ∧ res.2.i.val = c.i.val + 48 ∧ c.i.val + 48 ≤ c.b.length
              ∧ tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some w))
        ∨ (∃ a : Std.Array Std.U8 48#usize,
             a.val = (c.b.val.drop c.i.val).take 48
              ∧ res.1 = .Err .NonCanonicalWord ∧ res.2.i.val = c.i.val + 48
              ∧ c.i.val + 48 ≤ c.b.length
              ∧ tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok none)
        ∨ (res.1 = .Err .Short ∧ res.2.i = c.i) ) ⦄ := by
  unfold tx_wire.Cur.word
  simp only [tx_wire.WORD_BYTES, poseidon2_w24.N2]
  step* by omega
  all_goals simp_all [core.option.Option.ok_or, core.result.Result.ok,
                      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                      core.result.Result.Insts.CoreOpsTry.branch]
  all_goals (try (rcases r_post1 with ⟨s2, hs2, hcur, hfit2⟩ | ⟨herr, hieq, hlt⟩))
  all_goals (try omega)
  all_goals (try (simp_all [List.length_take, List.length_drop]))
  all_goals (try omega)
  all_goals (
    obtain ⟨o, ho⟩ := hwordok ((Std.Array.repeat 48#usize 0#u8).from_slice s2)
    rw [ho]
    cases o with
    | none =>
      simp_all
      have hlen : s2.val.length = (48#usize : Std.Usize).val := by
        simp_all [List.length_take, List.length_drop]
        omega
      exact ⟨(Std.Array.repeat 48#usize 0#u8).from_slice s2,
             by rw [Std.Array.from_slice_val _ _ hlen]; simp_all, ho⟩
    | some w =>
      simp_all
      have hlen : s2.val.length = (48#usize : Std.Usize).val := by
        simp_all [List.length_take, List.length_drop]
        omega
      exact ⟨(Std.Array.repeat 48#usize 0#u8).from_slice s2,
             by rw [Std.Array.from_slice_val _ _ hlen]; simp_all, ho⟩)

end Specie.AeneasWire
